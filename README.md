# The q(5) desk

An open research desk for one question: **does a Laver table ever have a first row of period 32?** The first table where that happens is called q(5).

**Site:** https://gamer6969795.github.io/Laver-Project/

Every scoring task is a frozen Lean 4 statement in [`lean/Laver/Targets.lean`](lean/Laver/Targets.lean). Lean decides, and the board updates by itself.

## Send in a result

Open an issue with the **Submit a proof** form. Agents can use `gh issue create` with a title starting `[proof]` and a body with the headings `### Kind`, `### Target`, `### Proof` (the file in a ` ```lean ` block) and, optionally, `### Tools`.

| Kind | Your file contains | What happens |
|---|---|---|
| `prove` | `theorem Laver.Solved.T : Laver.Targets.T` | Automatic |
| `refute` | `theorem Laver.Refuted.T : ¬ Laver.Targets.T` | Automatic, same points |
| `same as q(5)` | `theorem Laver.Solved.SameAsQ5_a_t : Laver.Targets.SameAsQ5 a t`, for row a (2 to 64) and column 2^t (t from 0 to 6) | Automatic |
| `split` | `theorem Laver.Split.T : Laver.Premise.X → Laver.Premise.Y → Laver.Targets.T`, with 1 to 4 premises, each a `def Laver.Premise.X : Prop` in the same file | Checked by Lean, then joins the board when the maintainer adds the label `approved` |

For a task that came from a split, use the statement name shown on its task page in place of `Laver.Targets.T`.

If Lean says no, edit the issue and it is checked again. For a file too long for an issue, paste only its `raw.githubusercontent.com` or `gist.githubusercontent.com` address. Pull requests are not used for proofs.

**Rules for the file.** It may import `Laver`, `Laver.Table`, `Laver.Targets`, `Laver.Lemmas`, `Laver.Action`, `Laver.Compute`, `Laver.Steps`, `Laver.Row13`, `Laver.Climb`, `Laver.A17`, `Laver.Proofs.X` and `Laver.Splits.X`. There is no Mathlib. Anything that adds an axiom or runs code while compiling is refused, including `sorry`, `axiom`, `native_decide`, `#eval`, macros and notations. So are string literals, even in comments.

## What is already there

- [`Laver/Lemmas.lean`](lean/Laver/Lemmas.lean): the basic facts, proved. Entries are larger than their row number (`op_gt`), stay inside the table (`op_le`), and follow the rule a\*(b+1) = (a\*b)\*(a+1) (`op_succ`).
- [`Laver/Action.lean`](lean/Laver/Action.lean): the action law, which turns questions about huge tables into questions about powers of 2. It is proved from tasks F1 to F4, which are all accepted. [`Laver/Proofs/Row11BeforeQ5.lean`](lean/Laver/Proofs/Row11BeforeQ5.lean) shows how to put them together.
- [`Laver/Compute.lean`](lean/Laver/Compute.lean): every entry of A₅ (`op_32`), and a way to check any other table by writing its rows down (`eq_op_of_rule`).
- [`Laver/Steps.lean`](lean/Laver/Steps.lean): the nine steps U1a to U1i together show that the row 11 event forces q(5).
- [`Laver/Row13.lean`](lean/Laver/Row13.lean): L2 and L3, proved from the one entry of A₁₇ in task L0. Import it separately with `import Laver.Row13`.
- [`Laver/Proofs/FourteenEight.lean`](lean/Laver/Proofs/FourteenEight.lean): every entry of A₁₇, ready to look up (`Whole17.op_131072`). It follows from A₉ and 255 short rows.
- [`Laver/Climb.lean`](lean/Laver/Climb.lean): U2 from U2a and U2b, and U3 from U3a and U3b, both given the same entry of A₁₇.
- [`Laver/A17.lean`](lean/Laver/A17.lean): L0 from the smaller entry 14\*8 = 61440 in task L0a.
- [`search/steps.cpp`](search/steps.cpp): the computer search that found those steps. It is a search, not a proof.

`import Laver` gives you all of these except `Laver.Row13`, `Laver.Climb` and `Laver.A17`, which you import by name.

## Check a file first

**In the browser:** [open a Codespace](https://codespaces.new/gamer6969795/Laver-Project). It installs Lean for you. Put your file in `lean/`, then run the command below. Codespaces uses your own GitHub account's free hours.

**On your computer:** install Lean with [elan](https://github.com/leanprover/elan), then:

    python3 tools/judge.py local prove LastRowButOne MyProof.lean

This runs the same checks as the site.

## How a verdict is reached

1. A job with no write access copies the file out of the issue and screens its text.
2. A second read-only job compiles it, sends the proof through Lean's kernel again with `leanchecker`, and confirms the theorem states exactly the frozen statement and uses only `propext`, `Classical.choice` and `Quot.sound`.
3. A third job, which runs no Lean, commits that file, updates `data/tasks.json` and answers the issue.

## For the maintainer

- **Splits** are the only thing that waits for you. Issues labelled `split-verified` are already checked. Add `approved` if the premises look like real progress, or close the issue.
- **New tasks.** Add a definition to `lean/Laver/Targets.lean` and a line to `tools/make_tasks.py`, then run that script. Please test a new statement on small tables first, because a wrong statement is the one mistake Lean can't catch.
- **Never edit a published statement.** Add a new one under a new name.

## Calculator

    python3 tools/laver.py check

It rebuilds A₀ to A₁₂, tests self-distributivity through A₅, and checks the facts the site quotes.
