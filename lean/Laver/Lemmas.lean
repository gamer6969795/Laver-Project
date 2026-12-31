import Laver.Table
/-! Small proved facts to start from. Import this file in a proof. -/
namespace Laver

theorem op_zero_row (N b : Nat) : op N N b = b := by simp [op, row]

theorem op_one (N a : Nat) (h : a < N) : op N a 1 = a + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, N - a = k + 1 := ⟨N - a - 1, by omega⟩
  simp [op, hk, row, Nat.not_le.mpr h, Nat.repeat]

example : (List.range 4).map (fun i => op 4 1 (i + 1)) = [2, 4, 2, 4] := by decide

end Laver
