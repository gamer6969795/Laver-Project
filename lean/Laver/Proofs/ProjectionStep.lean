import Laver
namespace Laver

theorem red_eq_of_mod {m x y : Nat} (hx : 1 ≤ x) (h1 : 1 ≤ y) (h2 : y ≤ 2 ^ m) (h : x % 2 ^ m = y % 2 ^ m) :
    red m x = y := by
  have hN := Nat.two_pow_pos m
  have e : ∀ z, 1 ≤ z → red m z = if z % 2 ^ m = 0 then 2 ^ m else z % 2 ^ m := by
    intro z hz
    have hd := Nat.div_add_mod (z - 1) (2 ^ m)
    have hl := Nat.mod_lt (z - 1) hN
    have hz' : z = 2 ^ m * ((z - 1) / 2 ^ m) + ((z - 1) % 2 ^ m + 1) := by omega
    have hm : z % 2 ^ m = ((z - 1) % 2 ^ m + 1) % 2 ^ m := by
      conv => lhs; rw [hz', Nat.mul_add_mod]
    rw [hm]
    unfold red
    by_cases hc : (z - 1) % 2 ^ m + 1 = 2 ^ m
    · rw [hc]; simp
    · have hx2 : (z - 1) % 2 ^ m + 1 < 2 ^ m := by omega
      rw [Nat.mod_eq_of_lt hx2, ite_eq_right (by omega)]
  rw [e x hx, h, ← e y h1, red_self h1 h2]

theorem red_mod {m x : Nat} (hx : 1 ≤ x) : red m x % 2 ^ m = x % 2 ^ m := by
  have hd := Nat.div_add_mod (x - 1) (2 ^ m)
  have hz : x = 2 ^ m * ((x - 1) / 2 ^ m) + red m x := by unfold red; omega
  conv => rhs; rw [hz, Nat.mul_add_mod]

theorem red_succ_lt {m a : Nat} (ha : 1 ≤ a) (h : red m a < 2 ^ m) : red m (a + 1) = red m a + 1 := by
  refine red_eq_of_mod (by omega) (by omega) h ?_
  rw [Nat.add_mod, ← red_mod ha, ← Nat.add_mod]

theorem red_succ_top {m a : Nat} (ha : 1 ≤ a) (h : red m a = 2 ^ m) : red m (a + 1) = 1 := by
  refine red_eq_of_mod (by omega) (by omega) (Nat.two_pow_pos m) ?_
  rw [Nat.add_mod, ← red_mod ha, h]; simp

theorem Solved.ProjectionStep : Targets.ProjectionStep := by
  intro m hL
  suffices H : ∀ d a, 2 ^ (m + 1) - a = d → 1 ≤ a → a ≤ 2 ^ (m + 1) → ∀ b, 1 ≤ b → b ≤ 2 ^ (m + 1) →
      op (2 ^ (m + 1)) a b % 2 ^ m = op (2 ^ m) (red m a) (red m b) % 2 ^ m from
    fun a b ha ha' hb hb' => H _ a rfl ha ha' b hb hb'
  have hN := Nat.two_pow_pos m
  have hM : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a hd ha ha' b hb
    by_cases h : a = 2 ^ (m + 1)
    · intro _
      have hr : red m a = 2 ^ m := red_eq_of_mod ha hN (Nat.le_refl _) (by rw [h, hM]; simp)
      rw [hr, op_zero_row, h, op_zero_row, red_mod hb]
    have h : a < 2 ^ (m + 1) := by omega
    have hA1 := red_pos m a
    have hA2 := red_le m a
    induction b with
    | zero => omega
    | succ b ihb =>
      intro hb'
      by_cases hb0 : b = 0
      · subst hb0
        have r1 : red m (0 + 1) = 1 := red_self (by omega) (by omega)
        rw [r1, op_one _ _ h]
        by_cases hA : red m a < 2 ^ m
        · rw [op_one _ _ hA, ← red_succ_lt ha hA, red_mod (by omega)]
        · have hA : red m a = 2 ^ m := by omega
          rw [hA, op_zero_row, ← red_mod (m := m) (x := a + 1) (by omega), red_succ_top ha hA]
      have hb1 : 1 ≤ b := by omega
      have e := ihb hb1 (by omega)
      have g := op_gt h hb1
      have l := op_le _ a b rfl ha' hb1 (by omega)
      have hB1 := red_pos m b
      have hB2 := red_le m b
      have hC1 : 1 ≤ op (2 ^ m) (red m a) (red m b) := op_pos hB1
      have hC2 := op_le _ (red m a) (red m b) rfl hA2 hB1 hB2
      rw [op_succ h hb1, ih _ (by omega) _ rfl (by omega) l _ (by omega) (by omega),
        red_eq_of_mod (by omega) hC1 hC2 e]
      by_cases hA : red m a < 2 ^ m
      · rw [red_succ_lt ha hA]
        by_cases hB : red m b < 2 ^ m
        · rw [red_succ_lt hb1 hB, op_succ hA hB1]
        · have hB : red m b = 2 ^ m := by omega
          rw [red_succ_top hb1 hB, hB, hL _ hA1 hA2, op_zero_row, op_one _ _ hA]
      · have hA : red m a = 2 ^ m := by omega
        rw [red_succ_top ha hA, hA, op_zero_row, op_zero_row]
        by_cases hB : red m b < 2 ^ m
        · rw [red_succ_lt hb1 hB, op_one _ _ hB]
        · have hB : red m b = 2 ^ m := by omega
          rw [red_succ_top hb1 hB, hB, op_zero_row]

end Laver
