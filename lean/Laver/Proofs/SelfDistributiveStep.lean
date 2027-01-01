import Laver.Action
namespace Laver
theorem Solved.SelfDistributiveStep : Targets.SelfDistributiveStep := by
  intro hL m
  suffices H : ∀ d a, 2 ^ m - a = d → 1 ≤ a → a ≤ 2 ^ m → ∀ e b, 2 ^ m - b = e → 1 ≤ b → b ≤ 2 ^ m →
      ∀ c, 1 ≤ c → c ≤ 2 ^ m → op (2 ^ m) a (op (2 ^ m) b c) = op (2 ^ m) (op (2 ^ m) a b) (op (2 ^ m) a c) from
    fun a b c ha ha' hb hb' hc hc' => H _ a rfl ha ha' _ b rfl hb hb' c hc hc'
  intro d
  induction d using Nat.strongRecOn with | ind d iha =>
  intro a hd ha ha' e
  by_cases haN : a = 2 ^ m
  · subst haN; intro b _ hb hb' c hc hc'; simp [op_zero_row]
  have haN : a < 2 ^ m := by omega
  induction e using Nat.strongRecOn with | ind e ihb =>
  intro b he hb hb'
  by_cases hbN : b = 2 ^ m
  · subst hbN; intro c hc hc'; rw [hL m a ha ha', op_zero_row, op_zero_row]
  have hbN : b < 2 ^ m := by omega
  intro c hc
  induction c with
  | zero => omega
  | succ c ihc =>
    intro hc'
    have le {a b : Nat} := @op_le (2 ^ m) _ a b rfl
    by_cases h0 : c = 0
    · subst h0; rw [op_one _ _ hbN, op_one _ _ haN, op_succ haN hb]
    have hc1 : 1 ≤ c := by omega
    have g1 := op_gt hbN hc1
    have g2 := op_gt haN hb
    have l1 := le hb' hc1 (by omega)
    have l2 := le ha' hb hb'
    rw [op_succ hbN hc1, ihb _ (by omega) _ rfl (by omega) l1 _ (by omega) (by omega), ihc hc1 (by omega),
      op_succ haN hb, op_succ haN hc1,
      ← iha _ (by omega) _ rfl (by omega) l2 _ _ rfl (op_pos hc1) (le ha' hc1 (by omega)) _ (by omega) (by omega)]
end Laver
