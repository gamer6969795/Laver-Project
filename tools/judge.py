#!/usr/bin/env python3
"""The automatic judge.

  judge.py read EVENT.json OUTDIR     read a [proof] issue into OUTDIR (runs no Lean)
  judge.py check OUTDIR               compile and check it (runs Lean, needs no secrets)
  judge.py finish OUTDIR              commit an accepted result and answer the issue (runs no Lean)
  judge.py local KIND TARGET FILE     check a file on your own machine
                                      KIND is prove, refute, same or split

What each kind must contain (T is the target's name on the board):
  prove    theorem Laver.Solved.T  : <the frozen statement>
  refute   theorem Laver.Refuted.T : ¬ <the frozen statement>
  same     theorem Laver.Solved.SameAsQ5_a_t : Laver.Targets.SameAsQ5 a t     (target "SameAsQ5_a_t")
  split    theorem Laver.Split.T   : Laver.Premise.X → Laver.Premise.Y → <the frozen statement>
           with 1 to 4 premises, each a `def Laver.Premise.X : Prop` in the same file
"""
import datetime, json, os, pathlib, re, shutil, subprocess, sys, time, urllib.request
ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN, DATA = ROOT / "lean", ROOT / "data/tasks.json"
MAX = 1_000_000
SAME = re.compile(r"SameAsQ5_([1-9]\d?)_([0-6])")
KINDS = {"prove": "prove", "refute": "refute", "disprove": "refute", "same": "same", "split": "split"}
SAME_POINTS, SPLIT_POINTS = 20, 20

# Nothing that can run code while compiling, or add an axiom, may appear in a submission.
BANNED = ["#", "eval", "axiom", "sorry", "admit", "native_decide", "ofReduceBool", "ofReduceNat", "trustCompiler", "macro", "macro_rules",
          "syntax", "elab", "elab_rules", "notation", "infix", "infixl", "infixr", "prefix", "postfix", "declare_syntax_cat",
          "initialize", "builtin_initialize", "unsafe", "partial", "extern", "implemented_by", "export", "run_cmd", "run_tac",
          "run_elab", "run_meta", "by_elab", "simproc", "dsimproc", "init", "csimp", "opaque", "debug", "skipKernelTC", "set_option"]
SET_OPTION_OK = re.compile(r"\bset_option\s+(maxHeartbeats|maxRecDepth|linter\.[\w.]+|autoImplicit|relaxedAutoImplicit)\s+(\d+|true|false)\b")

def board(): return json.loads(DATA.read_text())
def task(b, name): return next((t for t in b["tasks"] if t["target"] == name), None)

def strip(src):
    """Remove comments (nested) and string contents. Unclosed ones count as code."""
    out, i, d = [], 0, 0
    while i < len(src):
        two = src[i:i+2]
        if two == "/-": d += 1; i += 2
        elif d and two == "-/": d -= 1; i += 2; out.append(" ")
        elif d: i += 1
        elif two == "--":
            j = src.find("\n", i); i = len(src) if j < 0 else j
        else: out.append(src[i]); i += 1
    return "".join(out)

def screen(src):
    why = []
    if '"' in src or "«" in src or "'\\" in src: why.append('string literals, escaped characters and «» names are not allowed, even in comments')
    code = strip(src)
    for m in re.findall(r"\bimport\b[ \t]*([^\n]*)", code):
        if not re.fullmatch(r"Laver(\.(Table|Targets|Lemmas|Action|Compute|Steps|Row13|Climb|A17|(Proofs|Splits)\.\w+))?\s*", m):
            why.append(f"import {m.strip()}: only Laver, Laver.Table, Laver.Targets, Laver.Lemmas, Laver.Action, Laver.Compute, Laver.Steps, Laver.Row13, Laver.Climb, Laver.A17, Laver.Proofs.X and Laver.Splits.X may be imported")
    code = SET_OPTION_OK.sub(" ", code)
    for w in BANNED:
        if (w == "#" and "#" in code) or (w != "#" and re.search(r"(?<![\w.])" + re.escape(w) + r"(?![\w])", code)):
            why.append(f"`{w}` is not allowed in a submission")
    return why

def file_for(kind, target, issue=0):
    if kind == "split": return f"lean/Laver/Splits/{target}_{issue}.lean"
    return f"lean/Laver/Proofs/{'Not_' if kind == 'refute' else ''}{target}.lean"

def problem_with(b, kind, target, path):
    if kind not in KINDS.values(): return "The Kind field must be prove, refute, same or split."
    if kind == "same":
        m = SAME.fullmatch(target)
        if not m or not 2 <= int(m[1]) <= 64: return "For a same-as-q(5) record the target is `SameAsQ5_a_t` with row a from 2 to 64 and column 2^t, t from 0 to 6."
        if any(r["target"] == target for r in b["records"]): return f"`{target}` is already recorded."
        return None
    t = task(b, target)
    if not t: return f"`{target}` is not on the board. Use the name shown on the task."
    if t["status"] != "open": return f"`{target}` is already settled. Pick an open task."
    if kind != "split" and (ROOT / path).exists(): return f"`{path}` already exists."
    return None

def read(event, out):
    issue = json.loads(pathlib.Path(event).read_text())["issue"]
    out.mkdir(parents=True, exist_ok=True)
    meta = {"ok": False, "issue": issue["number"], "login": issue["user"]["login"], "message": ""}
    sec, cur = {}, None
    for line in (issue.get("body") or "").replace("\r\n", "\n").split("\n"):
        h = re.fullmatch(r"###\s+(Kind|Target|Proof|Tools)\s*", line, re.I)
        if h: cur = h[1].lower(); sec[cur] = []
        elif cur: sec[cur].append(line)
    get = lambda k: "\n".join(sec.get(k, [])).strip()
    words = get("kind").strip("`").lower().split()
    kind = KINDS.get(words[0] if words else "prove", "?")
    target = re.sub(r"^Laver\.(Targets|Solved|Refuted|Split|Premise)\.", "", get("target").strip("`").strip())
    proof = get("proof")
    f = re.search(r"^```[^\n]*\n(.*)\n```\s*$", proof, re.S | re.M)
    if f: proof = f[1].strip()
    if not re.fullmatch(r"[A-Za-z]\w{0,60}", target): meta["message"] = "I could not read the target name."
    else:
        path = file_for(kind, target, issue["number"])
        meta.update(kind=kind, target=target, path=path, tools=re.sub(r"[^\w .:/+-]", "", (get("tools").splitlines() or [""])[0])[:80].replace("No response", "").strip("_ "))
        meta["message"] = problem_with(board(), kind, target, path) or ""
        url = re.fullmatch(r"https://(raw\.githubusercontent\.com|gist\.githubusercontent\.com)/[\w./%-]+", proof)
        if not meta["message"] and url:
            try:
                with urllib.request.urlopen(proof, timeout=30) as r: proof = r.read(MAX + 1).decode()
            except Exception as e: meta["message"] = f"I could not download the linked file ({type(e).__name__})."
        if not meta["message"]:
            if not proof or proof == "_No response_": meta["message"] = "The Proof field is empty."
            elif len(proof) > MAX: meta["message"] = "The file is over 1 MB."
            else:
                why = screen(proof)
                if why: meta["message"] = "The file was not run:\n" + "\n".join("- " + w for w in why[:10])
        if not meta["message"]:
            (out / "proof.lean").write_text(proof.rstrip() + "\n"); meta["ok"] = True
    (out / "meta.json").write_text(json.dumps(meta))
    return meta

CHECK = r"""import Lean
import %(module)s
import Laver.Targets
open Lean Meta
def frozen : Expr := %(frozen)s
def judge : MetaM Unit := do
  let env ← getEnv
  let name := `%(thm)s
  let some (.thmInfo v) := env.find? name | throwError "there is no theorem {name}"
  unless v.levelParams.isEmpty do throwError "{name} must not have universe parameters"
  let mut ty := v.type
  if %(split)s then
    let mut n : Nat := 0
    while ty.isArrow do
      let p := ty.bindingDomain!
      let .const c [] := p | throwError "premise {n+1} must be a definition named Laver.Premise.X"
      unless (`Laver.Premise).isPrefixOf c && c.getNumParts == 3 do throwError "premise {c} must be named Laver.Premise.X"
      let some (.defnInfo d) := env.find? c | throwError "{c} must be a def"
      unless d.type == .sort .zero && d.levelParams.isEmpty do throwError "{c} must be a closed Prop"
      if env.getModuleIdxFor? c != env.getModuleIdxFor? name then throwError "{c} must be defined in this file"
      if (d.value.find? fun e => e == frozen).isSome then throwError "{c} mentions the task itself, so the split makes no progress"
      IO.println s!"JUDGE_PREMISE {c}"
      n := n + 1
      ty := ty.bindingBody!
    if n = 0 ∨ n > 4 then throwError "a split needs 1 to 4 premises, found {n}"
  unless ty == frozen do throwError "{name} does not state exactly the frozen statement"
  for a in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{name} uses the axiom {a}"
  IO.println "JUDGE_OK"
#eval judge
"""
def run(cmd, secs):
    try:
        r = subprocess.run(cmd, cwd=LEAN, capture_output=True, text=True, timeout=secs)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired: return 124, f"error: stopped after {secs // 60} minutes"

def check(out):
    meta = json.loads((out / "meta.json").read_text())
    kind, target, path = meta["kind"], meta["target"], ROOT / meta["path"]
    if screen((out / "proof.lean").read_text()): raise SystemExit("screen failed")
    v = {"accepted": False, "premises": [], "log": ""}
    path.parent.mkdir(parents=True, exist_ok=True); shutil.copy(out / "proof.lean", path)
    module = ".".join(path.relative_to(LEAN).with_suffix("").parts)
    if kind == "same":
        a, t = SAME.fullmatch(target).groups()
        frozen = f"mkApp2 (.const `Laver.Targets.SameAsQ5 []) (toExpr ({a} : Nat)) (toExpr ({t} : Nat))"
    else:
        prop = task(board(), target)["prop"]; frozen = f"(.const `{prop} [])"
        if kind == "refute": frozen = f"mkApp (.const ``Not []) {frozen}"
    thm = {"prove": "Solved", "same": "Solved", "refute": "Refuted", "split": "Split"}[kind]
    code, log = run(["lake", "build", module, "Laver"], 3600)
    if code == 0:
        # the proof's own terms go through the kernel a second time, in a fresh process
        code, log = run(["lake", "env", "leanchecker", module], 3600)
    if code == 0:
        f = LEAN / ".lake/Judge.lean"
        f.write_text(CHECK % dict(module=module, frozen=frozen, thm=f"Laver.{thm}.{target}", split=str(kind == "split").lower()))
        code, log = run(["lake", "env", "lean", str(f)], 1200)
        v["accepted"] = code == 0 and "JUDGE_OK" in log.split("\n")
        v["premises"] = re.findall(r"^JUDGE_PREMISE Laver\.Premise\.(\w+)$", log, re.M)
    if not v["accepted"]:
        i = log.find("error"); v["log"] = log[max(i, 0):][:3000].replace(str(ROOT), ".")
    (out / "verdict.json").write_text(json.dumps(v))
    return v

def record(b, meta, v, today):
    """Add an accepted result to the board. Returns the message for the issue."""
    who = {"by": meta["login"], "issue": meta["issue"], "date": today, "file": meta["path"], "tools": meta.get("tools", "")}
    k, target = meta["kind"], meta["target"]
    if k == "same":
        b["records"].append({"target": target, "points": SAME_POINTS, **who})
        return f"Lean accepted `{target}`. It is on the records list, worth {SAME_POINTS} points."
    t = task(b, target)
    if k == "split":
        b["splits"].append({"target": target, "points": SPLIT_POINTS, "premises": v["premises"], **who})
        module = ".".join(pathlib.PurePosixPath(meta["path"]).with_suffix("").parts[1:])
        src = (ROOT / meta["path"]).read_text()
        for i, p in enumerate(v["premises"], 1):
            name = f"{p}_{meta['issue']}"
            m = re.search(r"def\s+(?:Laver\.Premise\.|Premise\.)?" + p + r"\b.*?(?=\n\s*\n|\n(?:/--|def |theorem |lemma |end |namespace )|\Z)", src, re.S)
            b["tasks"].append({"id": f"{t['id']}.{meta['issue']}.{i}", "route": t["route"], "target": name, "prop": f"Laver.Premise.{p}", "module": module,
                "level": "Hard", "points": 100, "title": f"{p}: step {i} towards {t['id']}", "say": f"One premise of {meta['login']}'s split of “{t['title']}”.",
                "needs": [], "lean": m[0] if m else p, "status": "open", "from": target})
        return f"The split of `{target}` is on the board, and its premises are open tasks."
    t["status"] = "proved" if k == "prove" else "disproved"
    t["verdict"] = who
    return f"Lean accepted this. **{t['id']} is {t['status']}**, and {meta['login']} is credited with {t['points']} points. Thank you!"

def sh(*a, check=True):
    r = subprocess.run(a, cwd=ROOT, capture_output=True, text=True)
    if check and r.returncode: raise SystemExit(f"{' '.join(a[:3])} failed: {r.stderr[-600:]}")
    return r

def finish(out, approved=False):
    meta = json.loads((out / "meta.json").read_text()); n = str(meta["issue"])
    vf = out / "verdict.json"
    v = json.loads(vf.read_text()) if vf.exists() else {"accepted": False, "log": "The check did not finish. Edit the issue to run it again."}
    def say(text, close=False, label=None):
        c = pathlib.Path(out / "comment.md"); c.write_text(text)
        if label:
            sh("gh", "label", "create", label, "--color", "1C5545", check=False)
            sh("gh", "issue", "edit", n, "--add-label", label, check=False)
        sh("gh", "issue", "comment", n, "--body-file", str(c))
        if close: sh("gh", "issue", "close", n)
    if not meta["ok"]: return say(meta["message"] + "\n\nEdit this issue to try again.")
    if not v["accepted"]:
        return say(f"Lean did not accept this yet.\n\n```\n{v['log'].replace('```', '')}\n```\n\nEdit this issue to try again.")
    if meta["kind"] == "split" and not approved:
        return say("Lean checked this split: the premises " + ", ".join(f"`{p}`" for p in v["premises"]) + f" together give `{meta['target']}`.\n\n"
                   "It joins the board when the maintainer adds the label `approved`, which is a judgement about whether the premises are real progress. "
                   "The proof itself needs no review.", label="split-verified")
    if screen((out / "proof.lean").read_text()): raise SystemExit("screen failed")
    sh("git", "config", "user.name", "laver-judge"); sh("git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    today = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
    for i in range(10):
        sh("git", "fetch", "-q", "origin", "main"); sh("git", "reset", "-q", "--hard", "origin/main"); sh("git", "clean", "-fdq", "lean", "data")
        b = board()
        why = problem_with(b, meta["kind"], meta["target"], meta["path"])
        if why or any(s["issue"] == meta["issue"] for s in b["splits"]): return say(why or "This split is already on the board.", close=True)
        p = ROOT / meta["path"]; p.parent.mkdir(parents=True, exist_ok=True); shutil.copy(out / "proof.lean", p)
        msg = record(b, meta, v, today)
        DATA.write_text(json.dumps(b, ensure_ascii=False, indent=1) + "\n")
        sh("git", "add", meta["path"], "data/tasks.json")
        sh("git", "commit", "-q", "-m", f"Accept {meta['kind']} {meta['target']} (#{n})", "-m", f"Submitted-by: {meta['login']}")
        if sh("git", "push", "-q", "origin", "HEAD:main", check=False).returncode == 0: return say(msg, close=True, label="accepted")
        time.sleep(3 * (i + 1))
    raise SystemExit("could not push after 10 tries")

if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["read"]: print(read(a[1], pathlib.Path(a[2]).resolve()))
    elif a[:1] == ["check"]: print(json.dumps(check(pathlib.Path(a[1]).resolve()), indent=1))
    elif a[:1] == ["finish"]: finish(pathlib.Path(a[1]).resolve(), "--approved" in a)
    elif a[:1] == ["local"] and len(a) == 4:
        out = ROOT / "work"; shutil.rmtree(out, ignore_errors=True); out.mkdir()
        kind, target, src = a[1], a[2], pathlib.Path(a[3]).read_text()
        path = file_for(kind, target, 0); why = problem_with(board(), kind, target, path); bad = screen(src)
        if why or bad: raise SystemExit(why or "\n".join(bad))
        (out / "proof.lean").write_text(src); (out / "meta.json").write_text(json.dumps({"kind": kind, "target": target, "path": path}))
        try: v = check(out)
        finally: (ROOT / path).unlink(missing_ok=True)
        print("ACCEPTED" if v["accepted"] else "REJECTED\n" + v["log"]); sys.exit(not v["accepted"])
    else: print(__doc__)
