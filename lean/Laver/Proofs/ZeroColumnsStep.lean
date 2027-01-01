import Laver
namespace Laver

theorem row_restart' {N a z : Nat} (h : a < N) (hz : 1 ≤ z) (e : op N a z = N) :
    ∀ k, op N a (z + (k + 1)) = op N a (k + 1) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_add, op_succ h hz, e, op_zero_row, op_one _ _ h]
  | succ k ih => rw [← Nat.add_assoc z, op_succ h (by omega : 1 ≤ z + (k + 1)), ih, op_succ h (by omega : 1 ≤ k + 1)]

theorem two_pow_of_dvd : ∀ m q, q ∣ 2 ^ m → ∃ p, p ≤ m ∧ q = 2 ^ p := by
  intro m
  induction m with
  | zero => intro q h; exact ⟨0, Nat.le_refl _, Nat.dvd_one.1 h⟩
  | succ m ih =>
    intro q h
    by_cases h2 : q % 2 = 0
    · obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h2
      rw [Nat.pow_succ, Nat.mul_comm 2 c] at h
      obtain ⟨p, hp, rfl⟩ := ih c (Nat.dvd_of_mul_dvd_mul_right (k := 2) (by omega) h)
      exact ⟨p + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hc : Nat.Coprime q 2 := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
        rw [show q % 2 = 1 by omega]; decide
      obtain ⟨p, hp, e⟩ := ih q (hc.dvd_of_dvd_mul_right (by rwa [Nat.pow_succ] at h))
      exact ⟨p, by omega, e⟩

theorem least {P : Nat → Prop} : ∀ n, P n → ∃ k, k ≤ n ∧ P k ∧ ∀ j, j < k → ¬ P j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases hj : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := hj
      obtain ⟨k, hk, r⟩ := ih j hj hp
      exact ⟨k, by omega, r⟩
    · exact ⟨n, Nat.le_refl _, h, fun j h1 h2 => hj ⟨j, h1, h2⟩⟩

theorem Solved.ZeroColumnsStep : Targets.ZeroColumnsStep := by
  intro hL m a ha ha'
  have hN := Nat.two_pow_pos m
  by_cases h : a = 2 ^ m
  · subst h
    refine ⟨m, Nat.le_refl _, fun b hb hb' => ?_⟩
    rw [Zero, op_zero_row]
    exact ⟨fun e => by rw [e]; exact Nat.dvd_refl _, fun d => Nat.le_antisymm hb' (Nat.le_of_dvd hb d)⟩
  have h : a < 2 ^ m := by omega
  obtain ⟨q, _, ⟨hq, hz⟩, hmin⟩ := least (P := fun q => 1 ≤ q ∧ op (2 ^ m) a q = 2 ^ m) (2 ^ m) ⟨hN, hL m a ha ha'⟩
  have iff : ∀ b, 1 ≤ b → (op (2 ^ m) a b = 2 ^ m ↔ q ∣ b) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases h1 : b < q
      · exact ⟨fun e => absurd ⟨hb, e⟩ (hmin b h1), fun d => absurd (Nat.le_of_dvd hb d) (by omega)⟩
      by_cases h2 : b = q
      · subst h2; exact ⟨fun _ => Nat.dvd_refl _, fun _ => hz⟩
      obtain ⟨k, rfl⟩ : ∃ k, b = q + (k + 1) := ⟨b - q - 1, by omega⟩
      rw [row_restart' h hq hz k, ih (k + 1) (by omega) (by omega)]
      exact (Nat.dvd_add_right (Nat.dvd_refl q)).symm
  obtain ⟨p, hp, rfl⟩ := two_pow_of_dvd m q ((iff _ hN).1 (hL m a ha ha'))
  exact ⟨p, hp, fun b hb _ => iff b hb⟩

end Laver
