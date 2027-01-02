import Laver.Row13
namespace Laver
open LadderOne

theorem Solved.PeriodStaysOrDoubles : Targets.PeriodStaysOrDoubles := by
  intro m a p ha ha' hz hp
  have hM : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨q, hq, h⟩ := hZ (m + 1) a ha (by omega)
  have q1 := Nat.two_pow_pos q
  have q2 : 2 ^ q ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) hq
  -- a zero of the larger table is a zero of the smaller one
  have low : p ≤ q := by
    have z := (h (2 ^ q) q1 q2).2 (Nat.dvd_refl _)
    have e := hP m a (2 ^ q) ha (by omega) q1 q2
    unfold Zero at z
    rw [z, red_self ha ha', hM, Nat.mul_mod_left] at e
    have v1 : 1 ≤ op (2 ^ m) a (red m (2 ^ q)) := op_pos (red_pos _ _)
    have v2 := op_le _ a (red m (2 ^ q)) rfl ha' (red_pos _ _) (red_le _ _)
    have z2 : Zero m a (red m (2 ^ q)) :=
      Nat.le_antisymm v2 (Nat.le_of_dvd v1 (Nat.dvd_of_mod_eq_zero e.symm))
    have d := (dvd_red hp q1).1 ((hz _ (red_pos _ _) (red_le _ _)).1 z2)
    exact (Nat.pow_dvd_pow_iff_le_right (by omega)).1 d
  have high : q ≤ p + 1 := by
    apply Classical.byContradiction; intro hn
    have p1 := Nat.two_pow_pos p
    have p2 : 2 ^ p ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hp
    have nz : J (m + 1) a (p + 1) < m + 1 := by
      have l : J (m + 1) a (p + 1) ≤ m + 1 := tz_le _ _
      have n : J (m + 1) a (p + 1) ≠ m + 1 := fun e => by
        have z := (zero_iff_J (by omega) (by omega)).2 e
        have := (h _ (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by omega) (by omega))).1 z
        have := (Nat.pow_dvd_pow_iff_le_right (by omega)).1 this
        omega
      omega
    have s := Row13.strict (m := m + 1) (s := p) (t := p + 1) ha (by omega) (by omega) (by omega) nz
    have e := hP m a (2 ^ p) ha (by omega) p1 (by omega)
    have z := (hz (2 ^ p) p1 p2).2 (Nat.dvd_refl _)
    unfold Zero at z
    rw [red_self ha ha', red_self p1 p2, z, Nat.mod_self] at e
    have := (le_tz (m := m + 1) (n := op (2 ^ (m + 1)) a (2 ^ p)) (s := m) (by omega)).2 (Nat.dvd_of_mod_eq_zero e)
    unfold J at s nz; omega
  have : q = p ∨ q = p + 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

end Laver
