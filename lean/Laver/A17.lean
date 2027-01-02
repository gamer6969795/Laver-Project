import Laver.Row13
import Laver.Proofs.BottomHalf
/-!
# The A_17 entry from a smaller one

13*4 = 2^16 in A_17 follows from 14*8 = 61440 in A_17. The reason: 13*4, 14*16 and 61440*4096 have the
same power of 2, and the row of 61440 = 2^16 - 2^12 just adds.
-/
namespace Laver
namespace A17
open LadderOne Row13

/-- Before its first zero a row climbs by at least 1 per column. -/
theorem grow {N a : Nat} (h : a < N) : ∀ c, 1 ≤ c → (∀ j, 1 ≤ j → j < c → op N a j < N) → a + c ≤ op N a c := by
  intro c
  induction c with
  | zero => intro h1; omega
  | succ c ih =>
    intro _ hz
    by_cases h0 : c = 0
    · subst h0; rw [op_one _ _ h]; omega
    · have i := ih (by omega) fun j h1 h2 => hz j h1 (by omega)
      rw [op_succ h (by omega)]
      have := op_gt (N := N) (a := op N a c) (b := a + 1) (hz c (by omega) (by omega)) (by omega)
      omega

/-- In A_k every row but the last repeats after at most 2^(k-1) columns. -/
theorem half {k b : Nat} (hb : 1 ≤ b) (hb' : b < 2 ^ (k + 1)) : op (2 ^ (k + 1)) b (2 ^ k) = 2 ^ (k + 1) := by
  obtain ⟨p, hp, h⟩ := hZ (k + 1) b hb (by omega)
  have k1 := Nat.two_pow_pos k
  have kk : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hk : p ≤ k
  · exact (h _ k1 kk).2 (Nat.pow_dvd_pow 2 hk)
  · obtain rfl : p = k + 1 := by omega
    have g := grow hb' (2 ^ (k + 1)) (by omega) fun j h1 h2 => by
      have l := op_le (N := 2 ^ (k + 1)) _ b j rfl (by omega) h1 (by omega)
      have n : op (2 ^ (k + 1)) b j ≠ 2 ^ (k + 1) := fun e => by
        have := Nat.le_of_dvd h1 ((h j h1 (by omega)).1 e)
        omega
      omega
    have l := op_le _ b (2 ^ (k + 1)) rfl (by omega) (by omega) (Nat.le_refl _)
    omega

/-- Rows just below 2^16 repeat in A_17 after 2^12 columns. -/
theorem block {b : Nat} (hb : 1 ≤ b) (hb' : b < 4096) : op (2 ^ 17) (61440 + b) (2 ^ 12) = 2 ^ 17 := by
  have e12 : op (2 ^ 12) b (2 ^ 11) = 2 ^ 12 := half (k := 11) hb hb'
  have e13 := Solved.BottomHalf 12 b (2 ^ 11) hb hb' (by decide) (by decide)
  have e14 := Solved.BottomHalf 13 (2 ^ 12 + b) (2 ^ 11) (by omega) (by omega) (by decide) (by decide)
  have e15 := Solved.BottomHalf 14 (2 ^ 13 + (2 ^ 12 + b)) (2 ^ 11) (by omega) (by omega) (by decide) (by decide)
  have e16 := Solved.BottomHalf 15 (2 ^ 14 + (2 ^ 13 + (2 ^ 12 + b))) (2 ^ 11) (by omega) (by omega) (by decide) (by decide)
  rw [e15, e14, e13, e12] at e16
  have ea : 2 ^ 15 + (2 ^ 14 + (2 ^ 13 + (2 ^ 12 + b))) = 61440 + b := by omega
  rw [ea] at e16
  have p := project hP (s := 16) (m := 17) (a := 61440 + b) (b := 2 ^ 11) (by decide) (by omega) (by omega) (by decide) (by decide)
  rw [red_self (by omega) (by omega), red_self (by decide) (by decide), e16] at p
  have j : 16 ≤ J 17 (61440 + b) 11 :=
    (le_tz (m := 17) (by decide)).2 (Nat.dvd_of_mod_eq_zero (p.trans (by decide)))
  have l : J 17 (61440 + b) 12 ≤ 17 := tz_le _ _
  have t : J 17 (61440 + b) 12 = 17 := by
    apply Classical.byContradiction; intro hn
    have := strict (m := 17) (a := 61440 + b) (s := 11) (t := 12) (by omega) (by omega) (by decide) (by decide) (by omega)
    omega
  exact (zero_iff_J (by omega) (by decide)).2 t

/-- Row 61440 of A_17 adds, up to column 2^12. -/
theorem adds : ∀ b, 1 ≤ b → b ≤ 4096 → op (2 ^ 17) 61440 b = 61440 + b := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro _ hb
    by_cases h0 : b = 0
    · subst h0; exact op_one _ _ (by decide)
    · rw [op_succ (by decide) (by omega), ih (by omega) (by omega), show 61440 + 1 = 2 ^ 12 * 15 + 1 from rfl,
        repeats (by omega) (by decide) (block (by omega) (by omega)) 1 (by omega) 15, op_one _ _ (by omega)]
      omega

theorem thirteenFour_of (h : Targets.FourteenEight) : Targets.ThirteenFour := by
  have k : ∀ {a s k : Nat}, 1 ≤ a → a ≤ 512 → s ≤ 9 → k < 9 → lk rows9 512 a (2 ^ s) % 2 ^ k = 0 →
      lk rows9 512 a (2 ^ s) % 2 ^ (k + 1) ≠ 0 → J 17 a s = k := fun a b c d e f => known (by decide) a b c d e f
  have j14 : J 17 14 3 = 12 := by
    unfold Targets.FourteenEight at h
    have a1 := (le_tz (m := 17) (n := op (2 ^ 17) 14 8) (s := 12) (by decide)).2 (by rw [h]; decide)
    have a2 := (not_congr (le_tz (m := 17) (n := op (2 ^ 17) 14 8) (s := 13) (by decide))).2 (by rw [h]; decide)
    show tz 17 (op (2 ^ 17) 14 8) = 12
    omega
  have l := action_law hP hZ D (m := 17) (a := 14) (b := 8) (t := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [j14, show op (2 ^ 17) 14 8 = 61440 from h, k (a := 8) (s := 3) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at l
  have t : J 17 61440 12 = 16 := by
    show tz 17 (op (2 ^ 17) 61440 4096) = 16
    rw [adds 4096 (by decide) (Nat.le_refl _)]; exact tz_pow (u := 16) (by decide)
  have e14 := (base (m := 17) (by decide)).2.2.2.2.2
  have j13 : J 17 13 2 = 16 := by omega
  -- a multiple of 2^16 that is not zero in A_17
  have v1 : 1 ≤ op (2 ^ 17) 13 4 := op_pos (by decide)
  have v2 := op_le (N := 2 ^ 17) _ 13 4 rfl (by decide) (by decide) (by decide)
  obtain ⟨c, hc⟩ := (le_tz (m := 17) (n := op (2 ^ 17) 13 4) (s := 16) (by decide)).1 (Nat.le_of_eq j13.symm)
  have n : op (2 ^ 17) 13 4 ≠ 2 ^ 17 := fun e => by
    have : J 17 13 2 = 17 := by show tz 17 (op (2 ^ 17) 13 4) = 17; rw [e]; exact tz_pow (Nat.le_refl _)
    omega
  show op (2 ^ 17) 13 4 = 2 ^ 16
  omega

end A17
end Laver
