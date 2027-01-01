import Laver.Row13
/-!
# Climbing from d₆₄ to row 11 in smaller steps

Given the entry of A_17 (`ThirteenFour`), two steps in row C = 12*11 give U2, and the steps in
row B = ((13*14)*12)*7 give U3.
-/
namespace Laver
namespace Climb
open LadderOne Row13

/-- Going down to a smaller table and back, for one row. -/
theorem red_op {k m a b : Nat} (h : k ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) (hb : 1 ≤ b) (hb' : b ≤ 2 ^ m) :
    red k (op (2 ^ m) a b) = op (2 ^ k) (red k a) (red k b) :=
  red_eq_of_mod (op_pos hb) (op_pos (red_pos _ _)) (op_le _ _ _ rfl (red_le _ _) (red_pos _ _) (red_le _ _))
    (project hP h ha ha' hb hb')

/-- A nonzero entry keeps its exponent in every larger table. -/
theorem stable {k m x s : Nat} (h : k ≤ m) (hx : 1 ≤ x) (hx' : x ≤ 2 ^ m) (hs : s ≤ k)
    (hj : J k (red k x) s < k) : J m x s = J k (red k x) s := by
  have s1 := Nat.two_pow_pos s
  have s2 : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hs
  have s3 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  have e := project hP h hx hx' s1 (by omega)
  rw [red_self s1 s2] at e
  have q : ∀ j, j ≤ k → (2 ^ j ∣ op (2 ^ m) x (2 ^ s) ↔ 2 ^ j ∣ op (2 ^ k) (red k x) (2 ^ s)) := by
    intro j hj
    have := congrArg (· % 2 ^ j) e
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj)] at this
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, this]
  generalize hv : J k (red k x) s = v at hj
  have a1 := (le_tz (m := m) (by omega)).2 ((q v (by omega)).2 ((le_tz (by omega)).1 (Nat.le_of_eq hv.symm)))
  have a2 : ¬ v + 1 ≤ J m x s := fun h => by
    have := (le_tz (m := k) (by omega)).2 ((q (v + 1) (by omega)).1 ((le_tz (by omega)).1 h))
    unfold J at hv; omega
  unfold J at a2 ⊢; omega

theorem live {m x s : Nat} (hx' : x ≤ 2 ^ m) (hs : s ≤ m) (h : ¬ Zero m x (2 ^ s)) : J m x s < m := by
  rw [zero_iff_J hx' hs] at h
  have : J m x s ≤ m := tz_le _ _
  omega

theorem small {k m a : Nat} (h : k ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 2 ^ k) : red k a = a ∧ a ≤ 2 ^ m :=
  ⟨red_self ha ha', Nat.le_trans ha' (Nat.pow_le_pow_right (by omega) h)⟩

theorem redC {k m : Nat} (h : k ≤ m) (h4 : 5 ≤ k) : red k (op (2 ^ m) 12 11) = op (2 ^ k) 12 11 := by
  have p : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h4
  have a := small (a := 12) h (by omega) (by omega)
  have b := small (a := 11) h (by omega) (by omega)
  rw [red_op h (by omega) a.2 (by omega) b.2, a.1, b.1]

theorem redB {k m : Nat} (h : k ≤ m) (h4 : 5 ≤ k) : red k (Targets.B m) = Targets.B k := by
  have p : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h4
  have a := small (a := 13) h (by omega) (by omega)
  have b := small (a := 14) h (by omega) (by omega)
  have c := small (a := 12) h (by omega) (by omega)
  have d := small (a := 7) h (by omega) (by omega)
  have q1 := op_le _ 13 14 rfl a.2 (by omega) b.2
  have q2 := op_le _ (op (2 ^ m) 13 14) 12 rfl q1 (by omega) c.2
  unfold Targets.B
  rw [red_op h (op_pos (by omega)) q2 (by omega) d.2, red_op h (op_pos (by omega)) q1 (by omega) c.2,
    red_op h (by omega) a.2 (by omega) b.2, a.1, b.1, c.1, d.1]

theorem boundB {m : Nat} (h : 5 ≤ m) : 1 ≤ Targets.B m ∧ Targets.B m ≤ 2 ^ m := by
  have p : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  have q1 : op (2 ^ m) 13 14 ≤ 2 ^ m := op_le _ _ _ rfl (by omega) (by omega) (by omega)
  have q2 : op (2 ^ m) (op (2 ^ m) 13 14) 12 ≤ 2 ^ m := op_le _ _ _ rfl q1 (by omega) (by omega)
  exact ⟨op_pos (by omega), op_le _ _ _ rfl q2 (by omega) (by omega)⟩

theorem boundC {m : Nat} (h : 5 ≤ m) : 1 ≤ op (2 ^ m) 12 11 ∧ op (2 ^ m) 12 11 ≤ 2 ^ m := by
  have p : 2 ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  exact ⟨op_pos (by omega), op_le _ _ _ rfl (by omega) (by omega) (by omega)⟩

/-- Column 4 of row C is the row 13 event. -/
theorem rowC4_of_row13 (h : Targets.ThirteenFour) : Targets.Row13 → Targets.RowC 2 := by
  rintro ⟨m, hb, hz⟩
  have l := lift (t := 16) (by omega) (by omega) (by omega) hb hz
  generalize hM : m + 17 = M at l
  have hM17 : 17 ≤ M := by omega
  have b := boundC (m := M) (by omega)
  have jc : J M (op (2 ^ M) 12 11) 2 < M := by
    obtain ⟨C', p1, p2, cong, l1, q⟩ := rowC (m := M) (by omega)
    rw [thirteen h hM17] at q
    have top : J M 11 4 ≤ M := tz_le _ _
    by_cases c : J M 11 4 < M
    · have := mono (s := 2) (t := 4) b.1 b.2 (by omega) (by omega)
      omega
    · have c : J M 11 4 = M := by omega
      rw [c] at cong
      have := J_congr (Nat.le_refl M) p1 p2 b.1 b.2 cong.symm (s := 2) (by omega) (by omega)
      omega
  exact ⟨M, by omega, by omega, fun z => by rw [zero_iff_J b.2 (by omega)] at z; omega⟩

/-- Column 16 of row C is the row 11 event. -/
theorem row11_of_rowC16 : Targets.RowC 4 → Targets.Row11 := by
  rintro ⟨m, h5, ht, hz⟩
  have b := boundC (m := m + 9) (by omega)
  have j := live (boundC h5).2 (by omega) hz
  have e := stable (k := m) (m := m + 9) (s := 4) (by omega) b.1 b.2 (by omega)
    (by rw [redC (by omega) h5]; exact j)
  rw [redC (by omega) h5] at e
  obtain ⟨_, _, _, _, l1, _⟩ := rowC (m := m + 9) (by omega)
  have p : 2 ^ 5 ≤ 2 ^ (m + 9) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨m + 9, by omega, fun z => ?_⟩
  rw [show (16:Nat) = 2 ^ 4 from rfl, zero_iff_J (by omega) (by omega)] at z
  omega

/-- U2 from its two steps. -/
theorem row13GivesRow11_of (h : Targets.ThirteenFour) (h1 : Targets.RowC4GivesRowC8) (h2 : Targets.RowC8GivesRowC16) :
    Targets.Row13GivesRow11 := fun r => row11_of_rowC16 (h2 (h1 (rowC4_of_row13 h r)))

/-- U3 from its steps. -/
theorem d64GivesRow13_of (h : Targets.ThirteenFour) (h1 : Targets.RowB64GivesRowB128) (h2 : Targets.RowBKeepsGoing) :
    Targets.D64GivesRow13 := by
  rintro ⟨m, h7, hz⟩
  have b6 : Targets.RowB 6 := ⟨m, by omega, by omega, hz⟩
  -- in A_M the entry 11*4 is nonzero, and its exponent n no longer changes
  have b := boundB (m := m + 9) (by omega)
  have j := live (s := 6) (boundB (m := m) (by omega)).2 (by omega) hz
  have e := stable (k := m) (m := m + 9) (s := 6) (by omega) b.1 b.2 (by omega)
    (by rw [redB (by omega) (by omega)]; exact j)
  rw [redB (by omega) (by omega)] at e
  obtain ⟨_, n0, _, _⟩ := rowB (m := m + 9) (by omega)
  have nn := mono (s := 0) (t := 6) b.1 b.2 (by omega) (by omega)
  have n9 := (base (m := m + 9) (by omega)).1
  generalize hM : m + 9 = M at *
  generalize hn : J M 11 2 = n at n0 n9
  have hnM : n < M := by omega
  have pM : 2 ^ 9 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  -- 11*4 is zero in every A_k with k ≤ n
  have zero : ∀ k, 5 ≤ k → k ≤ n → Zero k 11 4 := by
    intro k k5 hk
    have pk : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) k5
    apply Classical.byContradiction; intro c
    have j := live (m := k) (x := 11) (s := 2) (by omega) (by omega) c
    have s := stable (k := k) (m := M) (x := 11) (s := 2) (by omega) (by omega) (by omega) (by omega)
      (by rw [red_self (by omega) (by omega)]; exact j)
    rw [red_self (by omega) (by omega)] at s
    omega
  have all : ∀ t, 7 ≤ t → t ≤ n → Targets.RowB t := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro ht htn
      by_cases h0 : t = 6
      · subst h0; exact h1 b6
      · exact h2 t (by omega) (zero _ (by omega) htn) (ih (by omega) (by omega))
  obtain ⟨k, k5, hk, kz⟩ := all n (by omega) (Nat.le_refl _)
  have jk := live (boundB k5).2 (by omega) kz
  -- go to one large table
  have B := boundB (m := k + M + 17) (by omega)
  have eB := stable (k := k) (m := k + M + 17) (s := n) (by omega) B.1 B.2 (by omega)
    (by rw [redB (by omega) k5]; exact jk)
  rw [redB (by omega) k5] at eB
  have pL : 2 ^ M ≤ 2 ^ (k + M + 17) := Nat.pow_le_pow_right (by omega) (by omega)
  have en := stable (k := M) (m := k + M + 17) (x := 11) (s := 2) (by omega) (by omega) (by omega) (by omega)
    (by rw [red_self (by omega) (by omega)]; omega)
  rw [red_self (by omega) (by omega), hn] at en
  obtain ⟨r, _, _, _⟩ := rowB (m := k + M + 17) (by omega)
  rw [en, thirteen h (by omega), eB] at r
  refine ⟨k + M + 17, Nat.pow_le_pow_right (by omega) (by omega), fun z => ?_⟩
  rw [zero_iff_J (by omega) (by omega)] at z
  omega

end Climb
end Laver
