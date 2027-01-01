import Laver
namespace Laver

/-- Equal entries in a row are followed by equal entries. -/
theorem row_shift {N a p q : Nat} (h : a < N) (hp : 1 ≤ p) (hq : 1 ≤ q) (e : op N a p = op N a q) :
    ∀ k, op N a (p + k) = op N a (q + k) := by
  intro k
  induction k with
  | zero => exact e
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, op_succ h (by omega), op_succ h (by omega), ih]

/-- After a zero the row starts again. -/
theorem row_restart {N a z : Nat} (h : a < N) (hz : 1 ≤ z) (e : op N a z = N) :
    ∀ k, 1 ≤ k → op N a (z + k) = op N a k := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ c, k = 1 + c := ⟨k - 1, by omega⟩
  have e1 : op N a (z + 1) = op N a 1 := by rw [op_succ h hz, e, op_zero_row, op_one _ _ h]
  have := row_shift h (by omega) (by omega) e1 k
  rw [← Nat.add_assoc]; exact this

theorem Solved.LastColumnStep : Targets.LastColumnStep := by
  intro m hL hP a ha ha'
  have hN := Nat.two_pow_pos m
  have hM : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  by_cases h : a = 2 ^ (m + 1)
  · rw [h, op_zero_row]
  have h : a < 2 ^ (m + 1) := by omega
  -- at columns N and 2N the entry is a multiple of N
  have key : ∀ b, 1 ≤ b → b ≤ 2 ^ (m + 1) → red m b = 2 ^ m →
      op (2 ^ (m + 1)) a b = 2 ^ m ∨ op (2 ^ (m + 1)) a b = 2 ^ (m + 1) := by
    intro b hb hb' hr
    have e := hP a b ha ha' hb hb'
    rw [hr, hL _ (red_pos _ _) (red_le _ _), Nat.mod_self] at e
    have h1 : 1 ≤ op (2 ^ (m + 1)) a b := op_pos hb
    have h2 := op_le _ a b rfl ha' hb hb'
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero e
    rw [hc, hM] at h2
    rw [hc] at h1 ⊢
    match c with
    | 0 => simp at h1
    | 1 => left; simp
    | 2 => right; rw [hM, Nat.mul_comm]
    | c + 3 =>
      have : 2 ^ m * 3 ≤ 2 ^ m * (c + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
  have rN : red m (2 ^ m) = 2 ^ m := red_self hN (Nat.le_refl _)
  have rM : red m (2 ^ (m + 1)) = 2 ^ m := by
    unfold red
    have : 2 ^ (m + 1) - 1 = 2 ^ m * 1 + (2 ^ m - 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have two : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
  rcases key _ hN (by omega) rN with hx | hx
  · rcases key _ (by omega) (Nat.le_refl _) rM with hy | hy
    · exfalso
      by_cases hi : ∃ i, 1 ≤ i ∧ i < 2 ^ m ∧ op (2 ^ (m + 1)) a (2 ^ m + i) = 2 ^ (m + 1)
      · obtain ⟨i, h1, h2, h3⟩ := hi
        have r := row_restart h (by omega) h3 (2 ^ m - i) (by omega)
        rw [show 2 ^ m + i + (2 ^ m - i) = 2 ^ (m + 1) by omega, hy] at r
        have s := row_shift h (by omega) hN (r.symm.trans hx.symm) i
        rw [show 2 ^ m - i + i = 2 ^ m by omega, hx, h3] at s
        omega
      · have climb : ∀ i, i ≤ 2 ^ m → 1 ≤ i → 2 ^ m < op (2 ^ (m + 1)) a (2 ^ m + i) := by
          intro i
          induction i with
          | zero => intro _ h0; omega
          | succ i ih =>
            intro h1 _
            have hlow : 2 ^ m ≤ op (2 ^ (m + 1)) a (2 ^ m + i) ∧ op (2 ^ (m + 1)) a (2 ^ m + i) < 2 ^ (m + 1) := by
              by_cases h0 : i = 0
              · have z : 2 ^ m + i = 2 ^ m := by omega
                rw [z, hx]; omega
              · have g := ih (by omega) (by omega)
                have l := op_le _ a (2 ^ m + i) rfl ha' (by omega) (by omega)
                have n : op (2 ^ (m + 1)) a (2 ^ m + i) ≠ 2 ^ (m + 1) := fun e => hi ⟨i, by omega, by omega, e⟩
                omega
            rw [← Nat.add_assoc, op_succ h (by omega)]
            exact Nat.lt_of_le_of_lt hlow.1 (op_gt hlow.2 (by omega))
        have c := climb (2 ^ m) (Nat.le_refl _) hN
        rw [← two, hy] at c; omega
    · exact hy
  · have r := row_restart h hN hx (2 ^ m) hN
    rw [← two] at r; rw [r, hx]

end Laver
