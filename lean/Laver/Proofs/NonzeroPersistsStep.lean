import Laver
namespace Laver

theorem Solved.NonzeroPersistsStep : Targets.NonzeroPersistsStep := by
  intro hP m a b ha ha' hb hb' hz h
  have hN : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have e := hP m a b ha (by omega) hb (by omega)
  unfold Zero at h
  rw [h, red_self ha ha', red_self hb hb', hN, Nat.mul_mod_left] at e
  have h1 : 1 ≤ op (2 ^ m) a b := op_pos hb
  have h2 := op_le _ a b rfl ha' hb hb'
  exact hz (Nat.le_antisymm h2 (Nat.le_of_dvd h1 (Nat.dvd_of_mod_eq_zero e.symm)))

end Laver
