#!/usr/bin/env python3
"""Rebuild data/tasks.json from the list below, keeping every recorded result and approved split.
Run it after adding a statement to lean/Laver/Targets.lean and a line here."""
import json, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parent.parent
PTS = {"Starter": 10, "Standard": 30, "Hard": 100, "Open problem": 500}
S, M, H, O = PTS
T = [
 ("F1","basics","RowsIncrease",S,"Entries are larger than their row number","If a is below N = 2^m then every entry a*b is larger than a.",[]),
 ("F2","basics","EntriesBounded",S,"Entries stay inside the table","Every entry a*b lies between 1 and 2^m.",[]),
 ("F3","basics","Recursion",S,"The defining rule holds","a*(b+1) = (a*b)*(a+1) for the Lean definition. Most later proofs start here.",["F1"]),
 ("F4","basics","SelfDistributive",H,"The tables are self-distributive","Laver's theorem: a*(b*c) = (a*b)*(a*c) in every table.",["F2","F3"]),
 ("F5","basics","Projection",M,"Each table sits inside the next","Reducing the table on 2^(m+1) elements modulo 2^m gives the table on 2^m.",["F3"]),
 ("F6","basics","NonzeroPersists",S,"Nonzero entries stay nonzero","Once a*b is nonzero, it is nonzero in every larger table.",["F5"]),
 ("F7","basics","Q4",M,"q(4) = 9","Row 1 has period 8 in A₈ and period 16 in A₉. Plain evaluation is too slow here, so prove a faster method correct or argue by hand.",[]),
 ("L1","ladder","Row11BeforeQ5",H,"q(5) forces the row 11 event","If row 1 reaches period 32, so does row 11. Already checked in Lean elsewhere; wanted here from this definition.",["F4"]),
 ("L2","ladder","Row13BeforeRow11",H,"The row 11 event forces the row 13 event","If row 11 reaches period 32 then row 13 reaches period 2¹⁷. Known elsewhere, as for L1.",["F4"]),
 ("L3","ladder","D64BeforeRow13",H,"The row 13 event forces the d₆₄ event","If row 13 reaches period 2¹⁷ then (((13*14)*12)*7)*64 is nonzero in some table. Known elsewhere, as for L1.",["F4"]),
 ("L4","ladder","Q5GivesQ6",H,"Period 32 forces period 64","If q(5) exists then so does q(6). Known elsewhere: q(6) = 2q(5) − 1.",["F4"]),
 ("L5","ladder","Q6GivesQ7",H,"Period 64 forces period 128","If q(6) exists then so does q(7).",["L4"]),
 ("L6","ladder","Q7GivesQ8",H,"Period 128 forces period 256","If q(7) exists then so does q(8).",["L5"]),
 ("U1","climb","Row11GivesQ5",O,"Does the row 11 event force q(5)?","Suppose 11*16 is nonzero in some table. Must 1*16 be nonzero in some larger one?",["L1"]),
 ("U2","climb","Row13GivesRow11",O,"Does the row 13 event force the row 11 event?","Suppose row 13 reaches period 2¹⁷. Must row 11 reach period 32?",["L2"]),
 ("U3","climb","D64GivesRow13",O,"Does the d₆₄ event force the row 13 event?","Suppose (((13*14)*12)*7)*64 is nonzero in some table. Must row 13 reach period 2¹⁷?",["L3"]),
 ("Q1","question","D64Happens",O,"Does the d₆₄ event ever happen?","The earliest event on the ladder. A disproof would also show that q(5) does not exist.",["L3"]),
 ("Q2","question","Q5Exists",O,"Does q(5) exist?","Is 1*16 nonzero in some table? If it is, every proof is known to be extremely long in ZFC and in much stronger theories, so a direct one is out of reach. Useful progress comes through splits.",[]),
 ("Q3","question","EveryPeriodAppears",O,"Does row 1 reach every period?","Laver proved this from a very strong large cardinal axiom. Whether ZFC proves it is open.",["Q2"]),
]
src = (ROOT / "lean/Laver/Targets.lean").read_text()
def statement(name):
    m = re.search(r"^def " + name + r"\b.*?(?=\n(?:/--|/-!|def |end )|\n\n)", src, re.S | re.M)
    if not m: raise SystemExit(f"{name} is not defined in Targets.lean")
    return m.group(0).strip()
p = ROOT / "data/tasks.json"
old = json.loads(p.read_text()) if p.exists() else {"tasks": [], "records": [], "splits": []}
kept = {t["id"]: t for t in old["tasks"]}
tasks = []
for i, r, name, lv, title, say, needs in T:
    t = {"id": i, "route": r, "target": name, "prop": "Laver.Targets." + name, "module": "Laver.Targets", "level": lv,
         "points": PTS[lv], "title": title, "say": say, "needs": needs, "lean": statement(name), "status": "open"}
    for k in ("status", "verdict"):
        if k in kept.get(i, {}): t[k] = kept[i][k]
    tasks.append(t)
tasks += [t for t in old["tasks"] if t.get("from")]
p.parent.mkdir(exist_ok=True)
p.write_text(json.dumps({"tasks": tasks, "records": old["records"], "splits": old["splits"]}, ensure_ascii=False, indent=1) + "\n")
print(len(tasks), "tasks")
