#!/usr/bin/env python3
"""Rebuild data/tasks.json from the list below, keeping every recorded result and approved split.
Run it after adding a statement to lean/Laver/Targets.lean and a line here."""
import json, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parent.parent
PTS = {"Starter": 10, "Standard": 30, "Hard": 100, "Open problem": 500}
S, M, H, O = PTS
T = [
 ("F1","basics","ProjectionStep",M,"Each table sits inside the next: one step","If a*2^m = 2^m for every a in A_m, then reducing the table on 2^(m+1) elements modulo 2^m gives A_m. Hint: go down through the rows from a = 2^(m+1), and along each row use op_succ. The only special case is when b passes a multiple of 2^m.",[]),
 ("F2","basics","LastColumnStep",M,"The last column is constant: one step","If A_m has a constant last column and A_(m+1) reduces to A_m, then A_(m+1) has a constant last column too. Hint: by the projection, a*2^m and a*2^(m+1) can each only be 2^m or 2^(m+1). Entries climb until they hit 2^(m+1), and then the row starts over.",[]),
 ("F3","basics","SelfDistributiveStep",M,"The tables are self-distributive","Laver's theorem a*(b*c) = (a*b)*(a*c), given the last column. Hint: go down in a, then down in b, then up in c, using op_succ each time.",[]),
 ("F4","basics","ZeroColumnsStep",M,"Every period is a power of two","Given the last column, the zeros of a row sit exactly at the multiples of some 2^p. Hint: a row starts over after each zero, so the first zero q divides 2^m.",[]),
 ("F5","basics","NonzeroPersistsStep",S,"Nonzero entries stay nonzero","Given the projection, once a*b is nonzero it is nonzero in every larger table. A short first task.",[]),
 ("F6","basics","Q4",M,"q(4) = 9","Row 1 has period 8 in A₈ and period 16 in A₉. Plain evaluation is too slow. Hint: write the rows down and use eq_op_of_rule from Laver.Compute, as that file does for A₅.",[]),
 ("L1","ladder","Row11BeforeQ5",H,"q(5) forces the row 11 event","If row 1 reaches period 32, so does row 11. Already checked in Lean elsewhere; wanted here from this definition. Start from the action law in Laver.Action.",["F1","F2","F3","F4"]),
 ("L2","ladder","Row13BeforeRow11",H,"The row 11 event forces the row 13 event","If row 11 reaches period 32 then row 13 reaches period 2¹⁷. Known elsewhere, as for L1.",["F1","F2","F3","F4"]),
 ("L3","ladder","D64BeforeRow13",H,"The row 13 event forces the d₆₄ event","If row 13 reaches period 2¹⁷ then (((13*14)*12)*7)*64 is nonzero in some table. Known elsewhere, as for L1.",["F1","F2","F3","F4"]),
 ("L4","ladder","Q5GivesQ6",H,"Period 32 forces period 64","If q(5) exists then so does q(6). Known elsewhere: q(6) = 2q(5) − 1.",["F1","F2","F3","F4"]),
 ("L5","ladder","Q6GivesQ7",H,"Period 64 forces period 128","If q(6) exists then so does q(7).",["L4"]),
 ("L6","ladder","Q7GivesQ8",H,"Period 128 forces period 256","If q(7) exists then so does q(8).",["L5"]),
 ("U1","climb","Row11GivesQ5",O,"Does the row 11 event force q(5)?","Suppose 11*16 is nonzero in some table. Must 1*16 be nonzero in some larger one?",["L1"]),
 ("U2","climb","Row13GivesRow11",O,"Does the row 13 event force the row 11 event?","Suppose row 13 reaches period 2¹⁷. Must row 11 reach period 32?",["L2"]),
 ("U3","climb","D64GivesRow13",O,"Does the d₆₄ event force the row 13 event?","Suppose (((13*14)*12)*7)*64 is nonzero in some table. Must row 13 reach period 2¹⁷?",["L3"]),
 ("Q1","question","D64Happens",O,"Does the d₆₄ event ever happen?","The earliest event on the ladder. A disproof would also show that q(5) does not exist.",["L3"]),
 ("Q2","question","Q5Exists",O,"Does q(5) exist?","Is 1*16 nonzero in some table? If it is, every proof is known to be extremely long in ZFC and in much stronger theories, so a direct one is out of reach. Useful progress comes through splits.",[]),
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
