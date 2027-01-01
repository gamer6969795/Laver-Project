import Laver.Targets
/-! Proved facts to start from. `import Laver` gives you all of them. -/
namespace Laver

theorem row_of_le (N k a b : Nat) (h : N ≤ a) : row N k a b = b := by cases k <;> simp [row, h]

theorem op_zero_row (N b : Nat) : op N N b = b := row_of_le _ _ _ _ (Nat.le_refl _)

/-- Entries are larger than their row number. -/
theorem row_gt (N : Nat) : ∀ k a b, N - a ≤ k → a < N → 1 ≤ b → a < row N k a b := by
  intro k
  induction k with
  | zero => intro a b h1 h2; omega
  | succ k ih =>
    intro a b h1 h2 _
    have key : ∀ n, a < Nat.repeat (fun x => row N k x (a + 1)) n (a + 1) := by
      intro n
      induction n with
      | zero => simp [Nat.repeat]
      | succ n hn =>
        simp only [Nat.repeat]
        generalize Nat.repeat (fun x => row N k x (a + 1)) n (a + 1) = x at hn
        by_cases hx : x < N
        · exact Nat.lt_trans hn (ih x (a + 1) (by omega) hx (by omega))
        · rw [row_of_le _ _ _ _ (Nat.le_of_not_lt hx)]; omega
    simp only [row, Nat.not_le.mpr h2, ite_false]
    exact key _

theorem op_gt {N a b : Nat} (h : a < N) (hb : 1 ≤ b) : a < op N a b :=
  row_gt _ _ _ _ (Nat.le_refl _) h hb

/-- Extra depth does not change a row. -/
theorem row_depth (N : Nat) : ∀ k a b, N - a ≤ k → row N k a b = row N (k + 1) a b := by
  intro k
  induction k with
  | zero => intro a b h; rw [row_of_le, row_of_le] <;> omega
  | succ k ih =>
    intro a b h
    by_cases h2 : N ≤ a
    · rw [row_of_le _ _ _ _ h2, row_of_le _ _ _ _ h2]
    have key : ∀ n, Nat.repeat (fun x => row N k x (a + 1)) n (a + 1)
        = Nat.repeat (fun x => row N (k + 1) x (a + 1)) n (a + 1)
        ∧ a < Nat.repeat (fun x => row N k x (a + 1)) n (a + 1) := by
      intro n
      induction n with
      | zero => simp [Nat.repeat]
      | succ n hn =>
        simp only [Nat.repeat]
        rw [← hn.1]
        have h3 := hn.2
        generalize Nat.repeat (fun x => row N k x (a + 1)) n (a + 1) = x at h3
        refine ⟨ih x _ (by omega), ?_⟩
        by_cases hx : x < N
        · exact Nat.lt_trans h3 (row_gt N k x (a + 1) (by omega) hx (by omega))
        · rw [row_of_le _ _ _ _ (Nat.le_of_not_lt hx)]; omega
    simp only [row, h2, ite_false]
    exact (key _).1

theorem row_eq_op (N : Nat) {k a : Nat} (b : Nat) (h : N - a ≤ k) : row N k a b = op N a b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, ← row_depth _ _ _ _ (by omega)]; exact ih

theorem op_one (N a : Nat) (h : a < N) : op N a 1 = a + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, N - a = k + 1 := ⟨N - a - 1, by omega⟩
  simp [op, hk, row, Nat.not_le.mpr h, Nat.repeat]

/-- The defining rule: a*(b+1) = (a*b)*(a+1). -/
theorem op_succ {N a b : Nat} (h : a < N) (hb : 1 ≤ b) : op N a (b + 1) = op N (op N a b) (a + 1) := by
  have hg := op_gt h hb
  obtain ⟨k, hk⟩ : ∃ k, N - a = k + 1 := ⟨N - a - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [← row_eq_op N (k := k) (a := op N a (c + 1)) (a + 1) (by omega)]
  simp [op, hk, row, Nat.not_le.mpr h, Nat.repeat]

theorem op_le {N : Nat} : ∀ d a b, N - a = d → a ≤ N → 1 ≤ b → b ≤ N → op N a b ≤ N := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a b hd ha h1 h2
    by_cases h : a = N
    · subst h; rw [op_zero_row]; exact h2
    have h : a < N := by omega
    clear h2
    induction b with
    | zero => omega
    | succ b hb =>
      by_cases h0 : b = 0
      · subst h0; rw [op_one _ _ h]; omega
      have hb := hb (by omega)
      have hg : a < op N a b := op_gt h (by omega)
      rw [op_succ h (by omega)]
      exact ih (N - op N a b) (by omega) _ _ rfl hb (by omega) (by omega)

/-! The same facts in the form used on the board. -/

theorem rowsIncrease : Targets.RowsIncrease := fun _ _ _ h hb => op_gt h hb
theorem entriesBounded : Targets.EntriesBounded := fun _ _ _ _ h h1 h2 => op_le _ _ _ rfl h h1 h2
theorem recursion : Targets.Recursion := fun _ _ _ h hb => op_succ h hb

theorem op_pos {N a b : Nat} (hb : 1 ≤ b) : 1 ≤ op N a b := by
  by_cases h : a < N
  · have := op_gt (b := b) h hb; omega
  · rw [op, row_of_le _ _ _ _ (Nat.le_of_not_lt h)]; exact hb

end Laver
