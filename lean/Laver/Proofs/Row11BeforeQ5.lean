import Laver
import Laver.Proofs.ProjectionStep
import Laver.Proofs.LastColumnStep
import Laver.Proofs.SelfDistributiveStep
import Laver.Proofs.ZeroColumnsStep
import Laver.Proofs.Q4
import Laver.Proofs.NonzeroPersistsStep
namespace Laver
namespace LadderOne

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

/-- As `known`, for a row given as a product. -/
theorem J621aux {m : Nat} (hm : 9 ≤ m) : J m (op (2 ^ m) 6 2) 1 = 1 := by
  have h : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have b : 1 ≤ op (2 ^ m) 6 2 ∧ op (2 ^ m) 6 2 ≤ 2 ^ m :=
    ⟨op_pos (by omega), op_le _ _ _ rfl (by omega) (by omega) (by omega)⟩
  have p := project hP (s := 9) (m := m) (a := 6) (b := 2) hm (by omega) (by omega) (by omega) (by omega)
  rw [red_self (by decide) (by decide), red_self (by decide) (by decide), show (2:Nat) ^ 9 = 512 from rfl,
    op_of_allOK ok9 _ _ (by decide) (by decide) (by decide) (by decide)] at p
  have r : red 9 (op (2 ^ m) 6 2) = lk rows9 512 6 2 :=
    red_eq_of_mod b.1 (by decide +kernel) (by decide +kernel) p
  have q := project hP (s := 9) (m := m) (a := op (2 ^ m) 6 2) (b := 2) hm b.1 b.2 (by omega) (by omega)
  rw [r, red_self (by decide) (by decide), show (2:Nat) ^ 9 = 512 from rfl,
    op_of_allOK ok9 _ _ (by decide +kernel) (by decide +kernel) (by decide) (by decide),
    show lk rows9 512 (lk rows9 512 6 2) 2 % 512 = 506 by decide +kernel] at q
  have a1 := (le_tz (m := m) (n := op (2 ^ m) (op (2 ^ m) 6 2) 2) (s := 1) (by omega)).2 (by omega)
  have a2 := (not_congr (le_tz (m := m) (n := op (2 ^ m) (op (2 ^ m) 6 2) 2) (s := 2) (by omega))).2 (by omega)
  show tz m (op (2 ^ m) (op (2 ^ m) 6 2) 2) = 1
  omega

/-- If 1*16 is nonzero in A_m then so is 11*16. -/
theorem down {m : Nat} (hm : 9 ≤ m) (h : J m 1 4 < m) : J m 11 4 < m := by
  have h9 : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have J10 : J m 1 0 = 1 := (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 0 = 1)
  have J11 : J m 1 1 = 2 := (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 1 = 2)
  have J12 : J m 1 2 = 4 := (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 2 = 4)
  have J13 : J m 1 3 = 8 := (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 1 3 = 8)
  have D := Solved.SelfDistributiveStep hL
  have a53 : J m 5 3 < m := by rw [r5 hm]; exact h
  have a52 : J m 5 2 < m := Nat.lt_of_le_of_lt (mono (by omega) (by omega) (by omega) (by omega)) a53
  have a63 : J m 6 3 < m := by
    rw [next hm (by decide) (by decide) (by omega) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 5 1 = 3) J11]; exact a52
  -- row 7, through 6*2 = 7*7 and 6*3 = (6*2)*7
  have o1 : op (2 ^ m) 6 1 = 7 := op_one _ _ (by omega)
  have o2 : op (2 ^ m) 6 2 = op (2 ^ m) 7 7 := by rw [op_succ (by omega) (by omega), o1]
  have o3 : op (2 ^ m) 6 3 = op (2 ^ m) (op (2 ^ m) 6 2) 7 := op_succ (by omega) (by omega)
  have b2 : 1 ≤ op (2 ^ m) 7 7 ∧ op (2 ^ m) 7 7 ≤ 2 ^ m := ⟨op_pos (by omega), op_le _ _ _ rfl (by omega) (by omega) (by omega)⟩
  have b3 : 1 ≤ op (2 ^ m) 6 3 ∧ op (2 ^ m) 6 3 ≤ 2 ^ m := ⟨op_pos (by omega), op_le _ _ _ rfl (by omega) (by omega) (by omega)⟩
  have J71 : J m 7 1 = 4 := (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 7 1 = 4)
  have l1 := action_law hP hZ D (m := m) (a := 7) (b := 7) (t := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [J71] at l1
  have l2 := action_law hP hZ D (m := m) (a := 6) (b := 3) (t := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [(known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 6 1 = 3), (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 3 1 = 3)] at l2
  have l3 := action_law hP hZ D (m := m) (a := op (2 ^ m) 7 7) (b := 7) (t := 1) b2.1 b2.2 (by omega) (by omega) (by omega)
  rw [J71, ← o2, ← o3] at l3
  have c : J m (op (2 ^ m) 6 2) 1 = 1 := J621aux hm
  rw [c] at l3
  have a74 : J m 7 4 < m := by
    rw [← l1, ← o2, ← l3]
    exact Nat.lt_of_le_of_lt (mono (t := 3) b3.1 b3.2 (by omega) (by omega)) (by rw [l2]; exact a63)
  have B7 : 9 ≤ J m 7 2 := big hm (by decide) (by decide) (by decide) (by decide +kernel)
  have a8 : J m 8 8 < m := by
    have e := next hm (by decide) (by decide) (by omega) (rfl : J m 7 2 = _) J12
    exact Nat.lt_of_le_of_lt (mono (t := J m 7 2) (by omega) (by omega) (by omega) (tz_le _ _)) (by rw [e]; exact a74)
  have a94 : J m 9 4 < m := by
    rw [next hm (by decide) (by decide) (by omega) (known hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) : J m 8 3 = 4) J13]; exact a8
  have B9 : 9 ≤ J m 9 2 := big hm (by decide) (by decide) (by decide) (by decide +kernel)
  have a104 : J m 10 4 < m := by
    have e := next hm (by decide) (by decide) (by omega) (rfl : J m 9 2 = _) J12
    exact Nat.lt_of_le_of_lt (mono (t := J m 9 2) (by omega) (by omega) (by omega) (tz_le _ _)) (by rw [e]; exact a94)
  have B10 : 9 ≤ J m 10 2 := big hm (by decide) (by decide) (by decide) (by decide +kernel)
  have e := next hm (by decide) (by decide) (by omega) (rfl : J m 10 2 = _) J12
  exact Nat.lt_of_le_of_lt (mono (t := J m 10 2) (by omega) (by omega) (by omega) (tz_le _ _)) (by rw [e]; exact a104)

end LadderOne

theorem Solved.Row11BeforeQ5 : Targets.Row11BeforeQ5 := by
  rintro ⟨m, hb, hz⟩
  have up : ∀ k, ¬ Zero (m + k) 1 16 := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih =>
      have : 2 ^ m ≤ 2 ^ (m + k) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Solved.NonzeroPersistsStep LadderOne.hP (m + k) 1 16 (by omega) (by omega) (by omega) (by omega) ih
  have h9 : 2 ^ 9 ≤ 2 ^ (m + 9) := Nat.pow_le_pow_right (by omega) (by omega)
  have h := up 9
  rw [show (16:Nat) = 2 ^ 4 from rfl, zero_iff_J (by omega) (by omega)] at h
  have l := tz_le (m + 9) (op (2 ^ (m + 9)) 1 (2 ^ 4))
  have d := LadderOne.down (m := m + 9) (by omega) (by unfold J at h ⊢; omega)
  refine ⟨m + 9, by omega, ?_⟩
  rw [show (16:Nat) = 2 ^ 4 from rfl, zero_iff_J (by omega) (by omega)]
  omega

end Laver
