import Laver.Table
/-!
# The fixed statements

A proof of target `T` is a theorem `Laver.Solved.T : Laver.Targets.T`.
A disproof is a theorem `Laver.Refuted.T : ¬ Laver.Targets.T`.
Both are accepted automatically. Nobody may change this file in a submission.
-/
namespace Laver.Targets
open Laver

/-! ## The events -/

/-- q(5) exists: row 1 reaches period 32. -/
def Q5 : Prop := Appears 1 16
/-- Row 11 reaches period 32. -/
def Row11 : Prop := Appears 11 16
/-- Row 13 reaches period 2^17. -/
def Row13 : Prop := Appears 13 (2 ^ 16)
/-- The word B = ((13*14)*12)*7 in the table A_m. -/
def B (m : Nat) : Nat := op (2 ^ m) (op (2 ^ m) (op (2 ^ m) 13 14) 12) 7
/-- B*64 becomes nonzero, at a size where 64 is not itself the zero element. -/
def D64 : Prop := ∃ m, 7 ≤ m ∧ ¬ Zero m (B m) 64

/-! ## Basic facts about the tables -/

def RowsIncrease : Prop := ∀ m a b, a < 2 ^ m → 1 ≤ b → a < op (2 ^ m) a b
def EntriesBounded : Prop := ∀ m a b, 1 ≤ a → a ≤ 2 ^ m → 1 ≤ b → b ≤ 2 ^ m → op (2 ^ m) a b ≤ 2 ^ m
def Recursion : Prop := ∀ m a b, a < 2 ^ m → 1 ≤ b →
  op (2 ^ m) a (b + 1) = op (2 ^ m) (op (2 ^ m) a b) (a + 1)

/-! The next statements are linked. `Laver.Action` joins them up: the two steps give
`LastColumn` and `Projection` for every m by induction. -/

/-- In A_m, a*0 = 0: the last column is constant. -/
def LastColumnAt (m : Nat) : Prop := ∀ a, 1 ≤ a → a ≤ 2 ^ m → op (2 ^ m) a (2 ^ m) = 2 ^ m
/-- Reducing A_(m+1) modulo 2^m gives A_m. `red m a` is a brought back into 1, …, 2^m. -/
def ProjectionAt (m : Nat) : Prop := ∀ a b, 1 ≤ a → a ≤ 2 ^ (m + 1) → 1 ≤ b → b ≤ 2 ^ (m + 1) →
  op (2 ^ (m + 1)) a b % 2 ^ m = op (2 ^ m) (red m a) (red m b) % 2 ^ m
def LastColumn : Prop := ∀ m, LastColumnAt m
def Projection : Prop := ∀ m, ProjectionAt m
/-- Laver's theorem: a*(b*c) = (a*b)*(a*c). -/
def SelfDistributive : Prop := ∀ m a b c, 1 ≤ a → a ≤ 2 ^ m → 1 ≤ b → b ≤ 2 ^ m → 1 ≤ c → c ≤ 2 ^ m →
  op (2 ^ m) a (op (2 ^ m) b c) = op (2 ^ m) (op (2 ^ m) a b) (op (2 ^ m) a c)
/-- The zeros of a row sit exactly at the multiples of a power of two, the period of the row. -/
def ZeroColumns : Prop := ∀ m a, 1 ≤ a → a ≤ 2 ^ m →
  ∃ p, p ≤ m ∧ ∀ b, 1 ≤ b → b ≤ 2 ^ m → (Zero m a b ↔ 2 ^ p ∣ b)
/-- Once nonzero, an entry stays nonzero in every larger table. -/
def NonzeroPersists : Prop := ∀ m a b, 1 ≤ a → a ≤ 2 ^ m → 1 ≤ b → b ≤ 2 ^ m →
  ¬ Zero m a b → ¬ Zero (m + 1) a b

def ProjectionStep : Prop := ∀ m, LastColumnAt m → ProjectionAt m
def LastColumnStep : Prop := ∀ m, LastColumnAt m → ProjectionAt m → LastColumnAt (m + 1)
def SelfDistributiveStep : Prop := LastColumn → SelfDistributive
def ZeroColumnsStep : Prop := LastColumn → ZeroColumns
def NonzeroPersistsStep : Prop := Projection → NonzeroPersists

/-- q(4) = 9: row 1 has period 8 in A_8 and period 16 in A_9. -/
def Q4 : Prop := Zero 8 1 8 ∧ ¬ Zero 9 1 8

/-! ## Same fact, another row -/

/-- Entry a*2^t is zero in exactly the same tables as 1*16, from A_7 on (for a, 2^t ≤ 64).
Row a then says the same as q(5): the two entries first turn nonzero in the same table. -/
def SameAsQ5 (a t : Nat) : Prop := ∀ m, 7 ≤ m → (Zero m a (2 ^ t) ↔ Zero m 1 16)

/-! ## The ladder: known, wanted here -/

def Row11BeforeQ5 : Prop := Q5 → Row11
def Row13BeforeRow11 : Prop := Row11 → Row13
def D64BeforeRow13 : Prop := Row13 → D64

/-! ## The ladder: open, going up -/

def D64GivesRow13 : Prop := D64 → Row13
def Row13GivesRow11 : Prop := Row13 → Row11
/-- Not a task by itself: the nine steps below give it (see `Laver.Steps`). -/
def Row11GivesQ5 : Prop := Row11 → Q5

/-! Row 11 to q(5) in nine steps. `Appears a b` says a*b is nonzero in some table.
Each reverse implication comes out of a computer search (search/steps.cpp). -/

def Step1_R11C16_R11C32 : Prop := Appears 11 16 → Appears 11 32
def Step2_R11C32_R11C64 : Prop := Appears 11 32 → Appears 11 64
def Step3_R11C64_R10C16 : Prop := Appears 11 64 → Appears 10 16
def Step4_R10C16_R10C32 : Prop := Appears 10 16 → Appears 10 32
def Step5_R10C32_R10C64 : Prop := Appears 10 32 → Appears 10 64
def Step6_R10C64_R9C16 : Prop := Appears 10 64 → Appears 9 16
def Step7_R9C16_R7C16 : Prop := Appears 9 16 → Appears 7 16
def Step8_R7C16_R5C4 : Prop := Appears 7 16 → Appears 5 4
def Step9_R5C4_R1C16 : Prop := Appears 5 4 → Appears 1 16

/-! ## The big questions. A disproof is as good as a proof. -/

def D64Happens : Prop := D64
def Q5Exists : Prop := Q5
/-- Background only, not a task: row 1 reaches every period 2^k. By a preprint not yet reviewed
(see the site), ZFC cannot prove this if ZFC is consistent, so no Lean proof should be expected. -/
def EveryPeriodAppears : Prop := ∀ k, Appears 1 (2 ^ k)

end Laver.Targets
