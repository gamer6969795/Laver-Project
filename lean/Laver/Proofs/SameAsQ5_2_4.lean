import Laver
import Laver.Proofs.ProjectionStep
import Laver.Proofs.LastColumnStep
import Laver.Proofs.SelfDistributiveStep
import Laver.Proofs.ZeroColumnsStep
import Laver.Proofs.Q4
namespace Laver
namespace Rec24

theorem hL : Targets.LastColumn := lastColumn_of Solved.ProjectionStep Solved.LastColumnStep
theorem hP : Targets.Projection := projection_of Solved.ProjectionStep Solved.LastColumnStep
theorem hZ : Targets.ZeroColumns := Solved.ZeroColumnsStep hL

/-- Row a+1 is row a times 1, so J (a+1) (J a s) = J a (J 1 s). -/
theorem next {m a s x y : Nat} (hm : 9 ≤ m) (ha : 1 ≤ a) (ha' : a < 512) (hs : s ≤ m)
    (h1 : J m a s = x) (h2 : J m 1 s = y) : J m (a + 1) x = J m a y := by
  have h : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have l := action_law hP hZ (Solved.SelfDistributiveStep hL) (m := m) (a := a) (b := 1) (t := s)
    ha (by omega) (by omega) (by omega) hs
  rw [op_one _ _ (by omega), h1, h2] at l; exact l

/-- Exponents below 9 can be read off A_9. -/
theorem known {m a s k : Nat} (hm : 9 ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 512) (hs : s ≤ 9)
    (hk : k < 9) (e1 : lk rows9 512 a (2 ^ s) % 2 ^ k = 0) (e2 : lk rows9 512 a (2 ^ s) % 2 ^ (k + 1) ≠ 0) :
    J m a s = k := by
  have h : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hp := Nat.two_pow_pos s
  have h9 : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hs
  have p := project hP (s := 9) (m := m) (a := a) (b := 2 ^ s) hm ha (by omega) hp (by omega)
  rw [red_self ha ha', red_self hp h9, show (2:Nat) ^ 9 = 512 from rfl,
    op_of_allOK ok9 _ _ ha ha' hp h9] at p
  have q : ∀ j, j ≤ 9 → op (2 ^ m) a (2 ^ s) % 2 ^ j = lk rows9 512 a (2 ^ s) % 2 ^ j := by
    intro j hj
    have d : 2 ^ j ∣ 512 := Nat.pow_dvd_pow 2 (show j ≤ 9 from hj)
    have := congrArg (· % 2 ^ j) p
    simpa only [Nat.mod_mod_of_dvd _ d] using this
  have a1 := (le_tz (m := m) (n := op (2 ^ m) a (2 ^ s)) (s := k) (by omega)).2
    (Nat.dvd_of_mod_eq_zero ((q k (by omega)).trans e1))
  have a2 := (not_congr (le_tz (m := m) (n := op (2 ^ m) a (2 ^ s)) (s := k + 1) (by omega))).2
    (fun d => e2 ((q (k + 1) (by omega)).symm.trans (Nat.mod_eq_zero_of_dvd d)))
  unfold J; omega

/-- An entry that is zero in A_9 has exponent at least 9. -/
theorem big {m a s : Nat} (hm : 9 ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 512) (hs : s ≤ 9)
    (e : lk rows9 512 a (2 ^ s) = 512) : 9 ≤ J m a s := by
  have h : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hp := Nat.two_pow_pos s
  have h9 : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) hs
  have p := project hP (s := 9) (m := m) (a := a) (b := 2 ^ s) hm ha (by omega) hp (by omega)
  rw [red_self ha ha', red_self hp h9, show (2:Nat) ^ 9 = 512 from rfl,
    op_of_allOK ok9 _ _ ha ha' hp h9, e, Nat.mod_self] at p
  exact (le_tz (m := m) (n := op (2 ^ m) a (2 ^ s)) (s := 9) hm).2 (Nat.dvd_of_mod_eq_zero p)

/-- Exponents never go down along a row. -/
theorem mono {m a s t : Nat} (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) (hst : s ≤ t) (ht : t ≤ m) : J m a s ≤ J m a t := by
  have hs1 := Nat.two_pow_pos s
  have ht1 := Nat.two_pow_pos t
  have hs2 : 2 ^ s ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_trans hst ht)
  have ht2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht
  have hu : J m a s ≤ m := tz_le _ _
  generalize hj : J m a s = u at hu
  have d : 2 ^ u ∣ op (2 ^ m) a (2 ^ s) := (le_tz hu).1 (Nat.le_of_eq hj.symm)
  obtain ⟨p, hp, h⟩ := hZ u (red u a) (red_pos _ _) (red_le _ _)
  have conv : ∀ y, 1 ≤ y → y ≤ 2 ^ m → (2 ^ u ∣ op (2 ^ m) a y ↔ 2 ^ p ∣ y) := by
    intro y h1 h2
    rw [← dvd_red hp h1, ← h _ (red_pos _ _) (red_le _ _), Nat.dvd_iff_mod_eq_zero,
      project hP hu ha ha' h1 h2, ← Nat.dvd_iff_mod_eq_zero, Zero]
    constructor
    · intro hd
      exact Nat.le_antisymm (op_le _ _ _ rfl (red_le _ _) (red_pos _ _) (red_le _ _))
        (Nat.le_of_dvd (op_pos (red_pos _ _)) hd)
    · intro he; rw [he]; exact Nat.dvd_refl _
  exact (le_tz hu).2 ((conv _ ht1 ht2).2 (Nat.dvd_trans ((conv _ hs1 hs2).1 d) (Nat.pow_dvd_pow 2 hst)))

/-- The first rows say the same as row 1. -/
theorem r2 {m : Nat} (hm : 9 ≤ m) : J m 2 4 = J m 1 4 :=
  next hm (by decide) (by decide) (by omega) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 2 = 4) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 2 = 4)
theorem r3 {m : Nat} (hm : 9 ≤ m) : J m 3 4 = J m 1 4 :=
  (next hm (by decide) (by decide) (by omega) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 2 2 = 4) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 2 = 4)).trans (r2 hm)
theorem r4 {m : Nat} (hm : 9 ≤ m) : J m 4 4 = J m 1 4 :=
  (next hm (by decide) (by decide) (by omega) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 3 2 = 4) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 2 = 4)).trans (r3 hm)
theorem r5 {m : Nat} (hm : 9 ≤ m) : J m 5 3 = J m 1 4 :=
  (next hm (by decide) (by decide) (by omega) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 4 2 = 3) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 2 = 4)).trans (r4 hm)

/-- Small tables: both entries are zero. -/
theorem small : ∀ m, m ≤ 8 → 7 ≤ m → op (2 ^ m) 2 (2 ^ 4) = 2 ^ m ∧ op (2 ^ m) 1 16 = 2 ^ m := by
  intro m h1 h2
  have h : 2 ^ 7 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h2
  have z : ∀ a b, 1 ≤ a → a ≤ 128 → 1 ≤ b → b ≤ 128 → lk rows8 256 a b = 256 → op (2 ^ m) a b = 2 ^ m := by
    intro a b ha ha' hb hb' e
    have h8 : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) h1
    have p := project hP (s := m) (m := 8) (a := a) (b := b) h1 ha (by omega) hb (by omega)
    rw [red_self ha (by omega), red_self hb (by omega), show (2:Nat) ^ 8 = 256 from rfl,
      op_of_allOK ok8 _ _ ha (by omega) hb (by omega), e,
      Nat.mod_eq_zero_of_dvd (show 2 ^ m ∣ 256 from Nat.pow_dvd_pow 2 h1)] at p
    exact Nat.le_antisymm (op_le _ _ _ rfl (by omega) hb (by omega))
      (Nat.le_of_dvd (op_pos hb) (Nat.dvd_of_mod_eq_zero p.symm))
  exact ⟨z _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel),
    z _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel)⟩

end Rec24

theorem Solved.SameAsQ5_2_4 : Targets.SameAsQ5 2 4 := by
  intro m h
  by_cases hm : 9 ≤ m
  · have h9 : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    rw [show (16:Nat) = 2 ^ 4 from rfl, zero_iff_J (by omega) (by omega), zero_iff_J (by omega) (by omega), Rec24.r2 hm]
  · obtain ⟨h1, h2⟩ := Rec24.small m (by omega) h
    exact ⟨fun _ => h2, fun _ => h1⟩

end Laver
