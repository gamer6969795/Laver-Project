import Laver
import Laver.Proofs.ProjectionStep
import Laver.Proofs.LastColumnStep
import Laver.Proofs.ZeroColumnsStep
namespace Laver
open Targets

/-- The word x(x(x(xx))) at x = 1 in A_m. -/
def W (m : Nat) : Nat :=
  op (2 ^ m) 1 (op (2 ^ m) 1 (op (2 ^ m) 1 (op (2 ^ m) 1 1)))

theorem J1_1 (hP : Projection) (m : Nat) (h : 5 ≤ m) : J m 1 1 = 2 := by
  have h32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  have e := project hP (s := 5) (m := m) (a := 1) (b := 2) h (by omega) (by omega) (by omega) (by omega)
  have v : op (2 ^ 5) (red 5 1) (red 5 2) % 2 ^ 5 = 12 := by
    rw [show (2:Nat)^5 = 32 from rfl, op_32 _ _ (by decide) (by decide) (by decide) (by decide)]; decide
  rw [v] at e
  have a1 := (le_tz (m := m) (n := op (2 ^ m) 1 2) (s := 2) (by omega)).2 (by omega)
  have a2 := (not_congr (le_tz (m := m) (n := op (2 ^ m) 1 2) (s := 3) (by omega))).2 (by omega)
  show tz m (op (2 ^ m) 1 2) = 2
  omega
theorem J1_2 (hP : Projection) (m : Nat) (h : 5 ≤ m) : J m 1 2 = 4 := by
  have h32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  have e := project hP (s := 5) (m := m) (a := 1) (b := 4) h (by omega) (by omega) (by omega) (by omega)
  have v : op (2 ^ 5) (red 5 1) (red 5 4) % 2 ^ 5 = 16 := by
    rw [show (2:Nat)^5 = 32 from rfl, op_32 _ _ (by decide) (by decide) (by decide) (by decide)]; decide
  rw [v] at e
  have a1 := (le_tz (m := m) (n := op (2 ^ m) 1 4) (s := 4) (by omega)).2 (by omega)
  have a2 := (not_congr (le_tz (m := m) (n := op (2 ^ m) 1 4) (s := 5) h)).2 (by omega)
  show tz m (op (2 ^ m) 1 4) = 4
  omega

def f16 (a b : Nat) : Nat := red 4 (look5 a b)
theorem op_16 : ∀ a b, 1 ≤ a → a ≤ 16 → 1 ≤ b → b ≤ 16 → op 16 a b = f16 a b := by
  have h : ∀ a ∈ List.range 16, ∀ b ∈ List.range 16, (a = 15 → f16 16 (b + 1) = b + 1) ∧
      (a < 15 → f16 (a + 1) 1 = a + 2) ∧
      (a < 15 → b < 15 → f16 (a + 1) (b + 2) = f16 (f16 (a + 1) (b + 1)) (a + 2)) := by decide +kernel
  refine eq_op_of_rule (fun b h1 h2 => ?_) (fun a h1 h2 => ?_) (fun a b h1 h2 h3 h4 => ?_)
  · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    exact (h 15 (by simp) b (by simp; omega)).1 rfl
  · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    exact (h a (by simp; omega) 0 (by simp)).2.1 (by omega)
  · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    exact (h a (by simp; omega) b (by simp; omega)).2.2 (by omega) (by omega)

theorem small : ∀ m, m ≤ 4 → op (2 ^ m) (W m) 1 = 1 := by
  intro m h
  match m, h with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ =>
    have e : ∀ b, 1 ≤ b → b ≤ 16 → op 16 1 b = f16 1 b := fun b => op_16 1 b (by decide) (by decide)
    show op 16 (op 16 1 (op 16 1 (op 16 1 (op 16 1 1)))) 1 = 1
    rw [e 1 (by decide) (by decide), show f16 1 1 = 2 by decide, e 2 (by decide) (by decide), show f16 1 2 = 12 by decide,
      e 12 (by decide) (by decide), show f16 1 12 = 16 by decide, e 16 (by decide) (by decide), show f16 1 16 = 16 by decide, op_zero_row]

/-- In every table, x(x(x(xx))) is a left identity on x exactly when 1*16 is zero. -/
theorem word_iff (h1 : ProjectionStep) (h2 : LastColumnStep) (h4 : ZeroColumnsStep) (m : Nat) (h : 5 ≤ m) :
    op (2 ^ m) (W m) 1 = 1 ↔ Zero m 1 16 := by
  have hP := projection_of h1 h2
  have hZ := h4 (lastColumn_of h1 h2)
  have h32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  have r : ∀ x, 1 ≤ x → x ≤ 2 ^ m → 1 ≤ op (2 ^ m) 1 x ∧ op (2 ^ m) 1 x ≤ 2 ^ m ∧
      tz m (op (2 ^ m) 1 x) = J m 1 (tz m x) := fun x h1 h2 =>
    ⟨op_pos h1, op_le _ _ _ rfl (by omega) h1 h2, tz_op hP hZ (by omega) (by omega) h1 h2⟩
  have e1 : op (2 ^ m) 1 1 = 2 ^ 1 := op_one _ _ (by omega)
  have s1 := r (2 ^ 1) (by omega) (by omega)
  rw [tz_pow (by omega), J1_1 hP m h] at s1
  have s2 := r _ s1.1 s1.2.1
  rw [s1.2.2, J1_2 hP m h] at s2
  have s3 := r _ s2.1 s2.2.1
  rw [s2.2.2] at s3
  rw [show (16:Nat) = 2 ^ 4 from rfl, zero_iff_J (by omega) (by omega), ← s3.2.2, W, e1]
  generalize op (2 ^ m) 1 (op (2 ^ m) 1 (op (2 ^ m) 1 (2 ^ 1))) = w at s3
  constructor
  · intro hw
    have : w = 2 ^ m := by
      apply Classical.byContradiction; intro hn
      rw [op_one _ _ (by omega)] at hw; omega
    rw [this, tz_pow (Nat.le_refl _)]
  · intro hw
    have hd := (le_tz (Nat.le_refl m)).1 (Nat.le_of_eq hw.symm)
    have : w = 2 ^ m := Nat.le_antisymm s3.2.1 (Nat.le_of_dvd s3.1 hd)
    rw [this, op_zero_row]

/-- q(5) exists exactly when some Laver table has (x(x(x(xx))))x ≠ x. -/
theorem q5_iff (h1 : ProjectionStep) (h2 : LastColumnStep) (h4 : ZeroColumnsStep) :
    Q5 ↔ ∃ m, op (2 ^ m) (W m) 1 ≠ 1 := by
  constructor
  · rintro ⟨m, hb, hz⟩
    have hm : 4 ≤ m := (Nat.pow_le_pow_iff_right (a := 2) (by omega)).1 hb
    by_cases h : 5 ≤ m
    · exact ⟨m, fun hw => hz ((word_iff h1 h2 h4 m h).1 hw)⟩
    · obtain rfl : m = 4 := by omega
      exact absurd (show Zero 4 1 16 from (op_16 1 16 (by decide) (by decide) (by decide) (by decide)).trans (by decide)) hz
  · rintro ⟨m, hw⟩
    have h : 5 ≤ m := by
      apply Classical.byContradiction; intro hn; exact hw (small m (by omega))
    have h32 : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
    exact ⟨m, by omega, fun hz => hw ((word_iff h1 h2 h4 m h).2 hz)⟩
end Laver

theorem Laver.Solved.FourLookups : Laver.Targets.FourLookups :=
  Laver.q5_iff Laver.Solved.ProjectionStep Laver.Solved.LastColumnStep Laver.Solved.ZeroColumnsStep
