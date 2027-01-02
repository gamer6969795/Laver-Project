import Laver.Row13
namespace Laver

theorem Solved.BottomHalf : Targets.BottomHalf := by
  intro m a b ha ha' hb hb'
  have hM : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have p := LadderOne.hP m (2 ^ m + a) b (by omega) (by omega) hb (by omega)
  have r : red m (2 ^ m + a) = a := red_eq_of_mod (by omega) ha (by omega) (by simp)
  rw [r, red_self hb hb'] at p
  have g := op_gt (N := 2 ^ (m + 1)) (a := 2 ^ m + a) (by omega) hb
  have l := op_le (N := 2 ^ (m + 1)) _ (2 ^ m + a) b rfl (by omega) hb (by omega)
  have v1 : 1 ≤ op (2 ^ m) a b := op_pos hb
  have v2 := op_le (N := 2 ^ m) _ a b rfl (by omega) hb hb'
  generalize op (2 ^ (m + 1)) (2 ^ m + a) b = x at *
  generalize op (2 ^ m) a b = v at *
  -- x and 2^m + v lie in (2^m, 2^(m+1)] and agree modulo 2^m
  have e : red m x = red m (2 ^ m + v) :=
    red_eq_of_mod (by omega) (red_pos _ _) (red_le _ _) (by rw [red_mod (by omega)]; simp [p])
  have e2 : red m (2 ^ m + v) = v := red_eq_of_mod (by omega) v1 v2 (by simp)
  have d := Nat.div_add_mod (x - 1) (2 ^ m)
  have q : (x - 1) / 2 ^ m = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [q] at d
  rw [e2] at e
  unfold red at e
  omega

end Laver
