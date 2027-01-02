#!/usr/bin/env python3
"""Rebuild data/tasks.json from the list below, keeping every recorded result and approved split.
Run it after adding a statement to lean/Laver/Targets.lean and a line here."""
import json, pathlib, re
ROOT = pathlib.Path(__file__).resolve().parent.parent
PTS = {"Starter": 10, "Standard": 30, "Hard": 100, "Open step": 200, "Open problem": 500}
S, M, H, E, O = PTS
T = [
 ("F1","basics","ProjectionStep",M,"Each table sits inside the next: one step","If a*2^m = 2^m for every a in A_m, then reducing the table on 2^(m+1) elements modulo 2^m gives A_m. Hint: go down through the rows from a = 2^(m+1), and along each row use op_succ. The only special case is when b passes a multiple of 2^m.",[]),
 ("F2","basics","LastColumnStep",M,"The last column is constant: one step","If A_m has a constant last column and A_(m+1) reduces to A_m, then A_(m+1) has a constant last column too. Hint: by the projection, a*2^m and a*2^(m+1) can each only be 2^m or 2^(m+1). Entries climb until they hit 2^(m+1), and then the row starts over.",[]),
 ("F3","basics","SelfDistributiveStep",M,"The tables are self-distributive","Laver's theorem a*(b*c) = (a*b)*(a*c), given the last column. Hint: go down in a, then down in b, then up in c, using op_succ each time.",[]),
 ("F4","basics","ZeroColumnsStep",M,"Every period is a power of two","Given the last column, the zeros of a row sit exactly at the multiples of some 2^p. Hint: a row starts over after each zero, so the first zero q divides 2^m.",[]),
 ("F5","basics","NonzeroPersistsStep",S,"Nonzero entries stay nonzero","Given the projection, once a*b is nonzero it is nonzero in every larger table. A short first task.",[]),
 ("F6","basics","Q4",M,"q(4) = 9","Row 1 has period 8 in A₈ and period 16 in A₉. Plain evaluation is too slow. Hint: write the rows down and use eq_op_of_rule from Laver.Compute, as that file does for A₅.",[]),
 ("F7","basics","LastRowButOne",S,"The second-to-last row is all zeros","Row 2^m - 1 of A_m is zero in every column. A short first task: use op_succ and op_zero_row.",[]),
 ("F8","basics","RowOneEven",S,"Row 1 is always even","Every entry of row 1 is an even number. Hint: use the projection down to A₁ (project in Laver.Action).",["F1","F2"]),
 ("F9","basics","MiddleRow",S,"The middle row just adds","In the table on 2^(m+1) elements, 2^m * b = 2^m + b for b up to 2^m. Hint: what happens when you reduce modulo 2^m?",["F1","F2"]),
 ("F10","basics","BottomHalf",M,"The bottom half is the smaller table again","Row 2^m + a of A_(m+1) is row a of A_m with 2^m added to every entry.",["F1","F2","F9"]),
 ("F11","basics","CompositionLaw",M,"Two rows can be combined into one","Doing row b and then row a is the same as doing one row, a*(b+1) - 1. Hint: go up in c and use the self-distributive law.",["F3"]),
 ("F12","basics","PeriodStaysOrDoubles",M,"A period stays the same or doubles","Going from A_m to A_(m+1), the period of a row never does anything else.",["F1","F2","F4"]),
 ("F13","basics","FourLookups",M,"q(5) in four lookups","Start at 1 and look up row 1 four times. q(5) exists exactly when some table does not land on the zero element. Hint: follow the exponents 0, 1, 2, 4 with tz_op.",["F1","F2","F4"]),
 ("L0a","ladder","FourteenEight",H,"A smaller entry of A₁₇","14*8 = 61440 in the table with 131,072 rows. This is all that is missing from L0, L2 and L3: Laver.A17 proves L0 from it, and Laver.Row13 proves L2 and L3 from L0. It is already known modulo 65536 once you know A₁₆, so the question is only whether 65536 gets added. It is enough to follow row 14 for 8 columns: 15, 240, 255, 3840, 3855, 4080, 4095, 61440. Clue 1: you may assume 11*4 = 0 in the table you are working in, because the exponent of 13*4 is strictly smaller than that of 11*4 (Laver.Row13.strict and base). With that, a program using only the table rules deduced 13*4 = 0 in A₁₀ to A₁₆, and a contradiction from 13*4 = 0 in A₁₇. Its version used about 456,000 facts, so it needs shortening. Clue 2: in A₁₆ and base 16, row 14 reads f, f0, ff, f00, f0f, ff0, fff, f000, and so on: each binary digit 1 of the column becomes an f. Explaining that pattern may give the short proof.",[]),
 ("L0","ladder","ThirteenFour",H,"One entry of A₁₇","13*4 = 65536 in the table with 131,072 rows. Another project proves it by checking the whole table, which is too long to submit here. Laver.A17 proves it from the smaller entry in L0a, and Laver.Row13 proves L2 and L3 from it.",["L0a"]),
 ("L1","ladder","Row11BeforeQ5",H,"q(5) forces the row 11 event","If row 1 reaches period 32, so does row 11. Already checked in Lean elsewhere; wanted here from this definition. Start from the action law in Laver.Action.",["F1","F2","F3","F4"]),
 ("L2","ladder","Row13BeforeRow11",H,"The row 11 event forces the row 13 event","If row 11 reaches period 32 then row 13 reaches period 2¹⁷. Laver.Row13 already proves this from task L0, so a proof of L0 finishes it.",["L0"]),
 ("L3","ladder","D64BeforeRow13",H,"The row 13 event forces the d₆₄ event","If row 13 reaches period 2¹⁷ then (((13*14)*12)*7)*64 is nonzero in some table. Laver.Row13 already proves this from task L0, so a proof of L0 finishes it.",["L0"]),
 ("U1a","climb","Step1_R11C16_R11C32",E,"Step 1: does 11∗16 force 11∗32?","Suppose 11*16 is nonzero in some table. Must 11*32 be nonzero in some table? Both are in the same row. For row 1, steps of this kind are already proved elsewhere, so that proof is a good model. One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1b","climb","Step2_R11C32_R11C64",E,"Step 2: does 11∗32 force 11∗64?","Suppose 11*32 is nonzero in some table. Must 11*64 be nonzero in some table? Both are in the same row. For row 1, steps of this kind are already proved elsewhere, so that proof is a good model. One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1c","climb","Step3_R11C64_R10C16",E,"Step 3: does 11∗64 force 10∗16?","Suppose 11*64 is nonzero in some table. Must 10*16 be nonzero in some table? One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1d","climb","Step4_R10C16_R10C32",E,"Step 4: does 10∗16 force 10∗32?","Suppose 10*16 is nonzero in some table. Must 10*32 be nonzero in some table? Both are in the same row. For row 1, steps of this kind are already proved elsewhere, so that proof is a good model. One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1e","climb","Step5_R10C32_R10C64",E,"Step 5: does 10∗32 force 10∗64?","Suppose 10*32 is nonzero in some table. Must 10*64 be nonzero in some table? Both are in the same row. For row 1, steps of this kind are already proved elsewhere, so that proof is a good model. One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1f","climb","Step6_R10C64_R9C16",E,"Step 6: does 10∗64 force 9∗16?","Suppose 10*64 is nonzero in some table. Must 9*16 be nonzero in some table? One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1g","climb","Step7_R9C16_R7C16",E,"Step 7: does 9∗16 force 7∗16?","Suppose 9*16 is nonzero in some table. Must 7*16 be nonzero in some table? One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1h","climb","Step8_R7C16_R5C4",E,"Step 8: does 7∗16 force 5∗4?","Suppose 7*16 is nonzero in some table. Must 5*4 be nonzero in some table? One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U1i","climb","Step9_R5C4_R1C16",E,"Step 9: does 5∗4 force q(5)?","Suppose 5*4 is nonzero in some table. Must 1*16 be nonzero in some table? This is the last step: 1*16 is q(5). One of nine steps that together replace U1. If this one is false, so is U1.",[]),
 ("U2a","climb","RowC4GivesRowC8",E,"Row 13 to row 11, step 1","Let C = 12*11. If C*4 is nonzero in some table, must C*8 be nonzero in some table? C*4 is the row 13 event. One of two steps that together replace U2.",["L0"]),
 ("U2b","climb","RowC8GivesRowC16",E,"Row 13 to row 11, step 2","Let C = 12*11. If C*8 is nonzero in some table, must C*16 be nonzero in some table? C*16 is the row 11 event. One of two steps that together replace U2.",["L0"]),
 ("U3a","climb","RowB64GivesRowB128",E,"d₆₄ to row 13, first step","Let B = ((13*14)*12)*7. If B*64 is nonzero in some table, must B*128 be nonzero in some table? B*64 is the d₆₄ event.",["L0"]),
 ("U3b","climb","RowBKeepsGoing",O,"d₆₄ to row 13, every later step","Let B = ((13*14)*12)*7. If B*2^t is nonzero in some table, must B*2^(t+1) be nonzero in some table, for every t from 7 on for which 11*4 is still zero? This is one claim about very many columns, so look for a reason that works for all t. With U3a it replaces U3.",["U3a"]),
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
