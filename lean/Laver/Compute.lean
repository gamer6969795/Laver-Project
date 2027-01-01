import Laver.Lemmas
/-!
# Looking entries up

Evaluating `op` directly repeats the same work many times and is already too slow for A_5. Instead, write
the answers down as a function f and check that f obeys the rule. Then f is the table.
-/
namespace Laver

/-- A function that obeys the defining rule is the table. -/
theorem eq_op_of_rule {N : Nat} {f : Nat → Nat → Nat} (h0 : ∀ b, 1 ≤ b → b ≤ N → f N b = b)
    (h1 : ∀ a, 1 ≤ a → a < N → f a 1 = a + 1)
    (h2 : ∀ a b, 1 ≤ a → a < N → 1 ≤ b → b < N → f a (b + 1) = f (f a b) (a + 1)) :
    ∀ a b, 1 ≤ a → a ≤ N → 1 ≤ b → b ≤ N → op N a b = f a b := by
  suffices H : ∀ d a, N - a = d → 1 ≤ a → a ≤ N → ∀ b, 1 ≤ b → b ≤ N → op N a b = f a b from
    fun a b ha ha' hb hb' => H _ a rfl ha ha' b hb hb'
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a hd ha ha' b hb
    by_cases h : a = N
    · subst h; intro hb'; rw [op_zero_row, h0 b hb hb']
    have h : a < N := by omega
    induction b with
    | zero => omega
    | succ b ihb =>
      intro hb'
      by_cases hb0 : b = 0
      · subst hb0; rw [op_one _ _ h, h1 a ha h]
      have hb1 : 1 ≤ b := by omega
      have e := ihb hb1 (by omega)
      have g := op_gt h hb1
      have l := op_le _ a b rfl ha' hb1 (by omega)
      rw [op_succ h hb1, h2 a b ha h hb1 (by omega), ← e]
      exact ih _ (by omega) _ rfl (by omega) l _ (by omega) (by omega)

/-- The rows of A_5, one period each. -/
def rows5 : List (List Nat) := [
  [2, 12, 14, 16, 18, 28, 30, 32],
  [3, 12, 15, 16, 19, 28, 31, 32],
  [4, 8, 12, 16, 20, 24, 28, 32],
  [5, 6, 7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32],
  [6, 24, 30, 32],
  [7, 24, 31, 32],
  [8, 16, 24, 32],
  [9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32],
  [10, 28, 30, 32],
  [11, 28, 31, 32],
  [12, 16, 28, 32],
  [13, 14, 15, 16, 29, 30, 31, 32],
  [14, 16, 30, 32],
  [15, 16, 31, 32],
  [16, 32],
  [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32],
  [18, 28, 30, 32],
  [19, 28, 31, 32],
  [20, 24, 28, 32],
  [21, 22, 23, 24, 29, 30, 31, 32],
  [22, 24, 30, 32],
  [23, 24, 31, 32],
  [24, 32],
  [25, 26, 27, 28, 29, 30, 31, 32],
  [26, 28, 30, 32],
  [27, 28, 31, 32],
  [28, 32],
  [29, 30, 31, 32],
  [30, 32],
  [31, 32],
  [32],
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]

/-- a*b in A_5, read off the list. -/
def look5 (a b : Nat) : Nat := let r := rows5.getD (a - 1) []; r.getD ((b - 1) % r.length) 0

/-- Every entry of A_5, ready to use. -/
theorem op_32 : ∀ a b, 1 ≤ a → a ≤ 32 → 1 ≤ b → b ≤ 32 → op 32 a b = look5 a b := by
  have h : ∀ a ∈ List.range 32, ∀ b ∈ List.range 32, (a = 31 → look5 32 (b + 1) = b + 1) ∧
      (a < 31 → look5 (a + 1) 1 = a + 2) ∧
      (a < 31 → b < 31 → look5 (a + 1) (b + 2) = look5 (look5 (a + 1) (b + 1)) (a + 2)) := by decide +kernel
  refine eq_op_of_rule (fun b h1 h2 => ?_) (fun a h1 h2 => ?_) (fun a b h1 h2 h3 h4 => ?_)
  · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    exact (h 31 (by simp) b (by simp; omega)).1 rfl
  · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    exact (h a (by simp; omega) 0 (by simp)).2.1 (by omega)
  · obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    exact (h a (by simp; omega) b (by simp; omega)).2.2 (by omega) (by omega)

end Laver
