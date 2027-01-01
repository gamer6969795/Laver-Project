import Laver
import Laver.Proofs.Row11BeforeQ5
/-!
# Row 13, from one entry of A_17

If `ThirteenFour` holds (13*4 = 2^16 in A_17), then the row 11 event forces the row 13 event, and the
row 13 event forces the d₆₄ event. So a proof of task L0 finishes L2 and L3.

The composition identity `op_comp` follows the proof in hzyhhzy/laver-table-results, credited there to
Dougherty and Jech. The order of the steps in `row11` and `d64` also follows that project.
-/
namespace Laver
namespace Row13
open LadderOne

abbrev D : Targets.SelfDistributive := Solved.SelfDistributiveStep hL

/-- Composition a∘b = a*(b+1) - 1, with 2^m in the place of 0. -/
def cmp (m a b : Nat) : Nat :=
  if b = 2 ^ m then a else if op (2 ^ m) a (b + 1) = 1 then 2 ^ m else op (2 ^ m) a (b + 1) - 1

theorem cmp_swap {m a b : Nat} (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) (hb : 1 ≤ b) :
    cmp m a b = cmp m (op (2 ^ m) a b) a := by
  by_cases h1 : b = 2 ^ m
  · rw [h1, hL m a ha ha']
    by_cases h2 : a = 2 ^ m
    · simp [cmp, h2]
    · have := op_zero_row (2 ^ m) (a + 1)
      simp [cmp, h2, this]; omega
  by_cases h2 : a = 2 ^ m
  · subst h2
    have := op_zero_row (2 ^ m) (b + 1)
    simp [cmp, h1, this, op_zero_row]; omega
  simp only [cmp, h1, h2, ite_false, op_succ (show a < 2 ^ m by omega) hb]

/-- a*(b∘c) = (a*b)∘(a*c). -/
theorem op_comp {m : Nat} : ∀ d a b c, 2 ^ m - b = d → 1 ≤ a → a ≤ 2 ^ m → 1 ≤ b → b ≤ 2 ^ m → 1 ≤ c → c ≤ 2 ^ m →
    op (2 ^ m) a (cmp m b c) = cmp m (op (2 ^ m) a b) (op (2 ^ m) a c) := by
  intro d
  have top : ∀ c, 1 ≤ c → c ≤ 2 ^ m → cmp m (2 ^ m) c = c := by
    intro c h1 h2
    by_cases h : c = 2 ^ m
    · simp [cmp, h]
    · have := op_zero_row (2 ^ m) (c + 1)
      simp [cmp, h, this]; omega
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro a b c hd ha ha' hb hb' hc hc'
    have le {a b : Nat} := @op_le (2 ^ m) _ a b rfl
    by_cases h : b = 2 ^ m
    · rw [h, top c hc hc', hL m a ha ha', top _ (op_pos hc) (le ha' hc hc')]
    · have g := op_gt (show b < 2 ^ m by omega) hc
      rw [cmp_swap hb hb' hc,
        ih _ (by omega) a (op (2 ^ m) b c) b rfl ha ha' (op_pos hc) (le hb' hc hc') hb hb',
        D m a b c ha ha' hb hb' hc hc']
      exact (cmp_swap (op_pos hb) (le ha' hb hb') (op_pos hc)).symm

/-- (a∘b)*c = a*(b*c). -/
theorem comp_op {m a b : Nat} (ha : 1 ≤ a) (ha' : a < 2 ^ m) (hb : 1 ≤ b) (hb' : b < 2 ^ m) :
    1 ≤ cmp m a b ∧ cmp m a b < 2 ^ m ∧ cmp m a b + 1 = op (2 ^ m) a (b + 1) ∧
    ∀ c, 1 ≤ c → c ≤ 2 ^ m → op (2 ^ m) (cmp m a b) c = op (2 ^ m) a (op (2 ^ m) b c) := by
  have le {a b : Nat} := @op_le (2 ^ m) _ a b rfl
  have g := op_gt ha' (show 1 ≤ b + 1 by omega)
  have l := le (b := b + 1) (Nat.le_of_lt ha') (by omega) (by omega)
  have e : cmp m a b = op (2 ^ m) a (b + 1) - 1 := by
    simp only [cmp]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h1 : 1 ≤ cmp m a b := by omega
  have h2 : cmp m a b < 2 ^ m := by omega
  have h3 : cmp m a b + 1 = op (2 ^ m) a (b + 1) := by omega
  refine ⟨h1, h2, h3, fun c hc => ?_⟩
  induction c with
  | zero => omega
  | succ c ih =>
    intro hc'
    by_cases h0 : c = 0
    · subst h0; rw [op_one _ _ h2, op_one _ _ hb', h3]
    · have hc1 : 1 ≤ c := by omega
      rw [op_succ h2 hc1, ih hc1 (by omega), h3, op_succ hb' hc1,
        D m a _ _ ha (by omega) (op_pos hc1) (le (by omega) hc1 (by omega)) (by omega) (by omega)]

/-- Equal rows modulo 2^k have equal exponents below k. -/
theorem J_congr {m k x y s : Nat} (hk : k ≤ m) (hx : 1 ≤ x) (hx' : x ≤ 2 ^ m) (hy : 1 ≤ y) (hy' : y ≤ 2 ^ m)
    (h : x % 2 ^ k = y % 2 ^ k) (hs : s ≤ m) (hlt : J m x s < k) : J m y s = J m x s := by
  have p1 := Nat.two_pow_pos s
  have p2 : 2 ^ s ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hs
  have r : red k x = red k y := red_eq_of_mod hx (red_pos _ _) (red_le _ _) (h.trans (red_mod hy).symm)
  have e : op (2 ^ m) x (2 ^ s) % 2 ^ k = op (2 ^ m) y (2 ^ s) % 2 ^ k := by
    rw [project hP hk hx hx' p1 p2, project hP hk hy hy' p1 p2, r]
  have q : ∀ j, j ≤ k → (2 ^ j ∣ op (2 ^ m) x (2 ^ s) ↔ 2 ^ j ∣ op (2 ^ m) y (2 ^ s)) := by
    intro j hj
    have := congrArg (· % 2 ^ j) e
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj)] at this
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, this]
  generalize hj : J m x s = j at hlt
  have a1 := (le_tz (m := m) (by omega)).2 ((q j (by omega)).1 ((le_tz (by omega)).1 (Nat.le_of_eq hj.symm)))
  have a2 : ¬ j + 1 ≤ J m y s := fun h => by
    have := (le_tz (m := m) (by omega)).2 ((q (j + 1) (by omega)).2 ((le_tz (by omega)).1 h))
    unfold J at hj; omega
  unfold J at a2 ⊢; omega

/-- A zero at column 2^t makes the row repeat with that period. -/
theorem repeats {N a z : Nat} (h : a < N) (hz : 1 ≤ z) (e : op N a z = N) (r : Nat) (hr : 1 ≤ r) :
    ∀ q, op N a (z * q + r) = op N a r := by
  intro q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, Nat.add_comm (z * q) z, Nat.add_assoc, row_restart h hz e _ (by omega), ih]

/-- Exponents strictly increase along a row until they reach m. -/
theorem strict {m a s t : Nat} (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) (hst : s < t) (ht : t ≤ m) (h : J m a t < m) :
    J m a s < J m a t := by
  refine Nat.lt_of_le_of_ne (mono ha ha' (by omega) ht) fun e => ?_
  generalize hk : J m a t = k at h e
  -- work in A_(k+1), where both entries are 2^k
  have hs1 := Nat.two_pow_pos s
  have ht1 := Nat.two_pow_pos t
  have hst2 : 2 ^ s < 2 ^ t := Nat.pow_lt_pow_right (by omega) hst
  have ht2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht
  have hM : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hk0 := Nat.two_pow_pos k
  have b1 := red_pos (k + 1) a
  have b2 := red_le (k + 1) a
  obtain ⟨p, hp, hz⟩ := hZ (k + 1) (red (k + 1) a) b1 b2
  have val : ∀ u, u ≤ m → J m a u = k → u < p ∧ op (2 ^ (k + 1)) (red (k + 1) a) (2 ^ u) = 2 ^ k := by
    intro u hu hj
    have u1 := Nat.two_pow_pos u
    have u2 : 2 ^ u ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hu
    have d1 := (le_tz (m := m) (n := op (2 ^ m) a (2 ^ u)) (s := k) (by omega)).1 (Nat.le_of_eq hj.symm)
    have d2 := (not_congr (le_tz (m := m) (n := op (2 ^ m) a (2 ^ u)) (s := k + 1) (by omega))).1
      (by unfold J at hj; omega)
    have pr := project hP (s := k + 1) (m := m) (a := a) (b := 2 ^ u) (by omega) ha ha' u1 u2
    have dv : ∀ j, j ≤ k + 1 → (2 ^ j ∣ op (2 ^ m) a (2 ^ u) ↔
        2 ^ j ∣ op (2 ^ (k + 1)) (red (k + 1) a) (red (k + 1) (2 ^ u))) := by
      intro j hj
      have := congrArg (· % 2 ^ j) pr
      simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hj)] at this
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, this]
    have hup : u < p := by
      apply Classical.byContradiction; intro hn
      have : 2 ^ p ∣ red (k + 1) (2 ^ u) := (dvd_red hp u1).2 (Nat.pow_dvd_pow 2 (by omega))
      have z := (hz _ (red_pos _ _) (red_le _ _)).2 this
      exact d2 ((dv (k + 1) (Nat.le_refl _)).2 (by rw [z]; exact Nat.dvd_refl _))
    have ru : red (k + 1) (2 ^ u) = 2 ^ u := red_self u1 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [ru] at dv
    refine ⟨hup, ?_⟩
    obtain ⟨c, hc⟩ := (dv k (by omega)).1 d1
    have l := op_le _ (red (k + 1) a) (2 ^ u) rfl b2 u1 (Nat.pow_le_pow_right (by omega) (by omega))
    have g : 1 ≤ op (2 ^ (k + 1)) (red (k + 1) a) (2 ^ u) := op_pos u1
    have n : op (2 ^ (k + 1)) (red (k + 1) a) (2 ^ u) ≠ 2 ^ (k + 1) := fun e =>
      d2 ((dv (k + 1) (Nat.le_refl _)).2 (by rw [e]; exact Nat.dvd_refl _))
    rw [hc] at l g n ⊢
    match c with
    | 0 => simp at g
    | 1 => simp
    | c + 2 =>
      have : 2 ^ k * 2 ≤ 2 ^ k * (c + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
  obtain ⟨_, vs⟩ := val s (by omega) e
  obtain ⟨tp, vt⟩ := val t ht hk
  have pp : 2 ^ t < 2 ^ p := Nat.pow_lt_pow_right (by omega) tp
  have pk : 2 ^ p ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) hp
  have alt : red (k + 1) a < 2 ^ (k + 1) := by
    apply Classical.byContradiction; intro hn
    rw [show red (k + 1) a = 2 ^ (k + 1) by omega, op_zero_row] at vs vt; omega
  have sh := row_shift alt hs1 ht1 (vs.trans vt.symm) (2 ^ p - 2 ^ t)
  rw [show 2 ^ t + (2 ^ p - 2 ^ t) = 2 ^ p by omega] at sh
  have z1 := (hz (2 ^ p) (Nat.two_pow_pos p) pk).2 (Nat.dvd_refl _)
  have z2 := (hz (2 ^ s + (2 ^ p - 2 ^ t)) (by omega) (by omega)).1 (sh.trans z1)
  have := Nat.le_of_dvd (by omega) z2
  omega

/-- The exponent table of the small rows, in any A_m with m ≥ 9. Everything unknown is one number, J 11 2. -/
theorem base {m : Nat} (hm : 9 ≤ m) :
    9 ≤ J m 11 2 ∧ J m 7 2 = J m 11 2 ∧ J m 12 4 = J m 11 2 ∧ J m 13 4 = J m 11 2 ∧
    J m 12 (J m 11 2) = J m 11 4 ∧ J m 14 4 = J m 13 2 := by
  have k : ∀ {a s k : Nat}, 1 ≤ a → a ≤ 512 → s ≤ 9 → k < 9 → lk rows9 512 a (2 ^ s) % 2 ^ k = 0 →
      lk rows9 512 a (2 ^ s) % 2 ^ (k + 1) ≠ 0 → J m a s = k := fun a b c d e f => known hm a b c d e f
  have J11 : J m 1 1 = 2 := k (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have J12 : J m 1 2 = 4 := k (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have n : ∀ {a s x y : Nat}, 1 ≤ a → a < 512 → s ≤ 9 → J m a s = x → J m 1 s = y → J m (a + 1) x = J m a y :=
    fun a b c d e => next hm a b (by omega) d e
  have e8 : J m 8 4 = J m 7 2 := n (by decide) (by decide) (by decide)
    (k (a := 7) (s := 1) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
  have e9 : J m 9 2 = J m 8 4 := n (by decide) (by decide) (by decide)
    (k (a := 8) (s := 2) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J12
  have e10 : J m 10 2 = J m 9 2 := n (by decide) (by decide) (by decide)
    (k (a := 9) (s := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
  have e11 : J m 11 2 = J m 10 2 := n (by decide) (by decide) (by decide)
    (k (a := 10) (s := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
  have e12 : J m 12 4 = J m 11 2 := n (by decide) (by decide) (by decide)
    (k (a := 11) (s := 1) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
  have e13 : J m 13 4 = J m 12 4 := n (by decide) (by decide) (by decide)
    (k (a := 12) (s := 2) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J12
  have e14 : J m 14 4 = J m 13 2 := n (by decide) (by decide) (by decide)
    (k (a := 13) (s := 1) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
  exact ⟨big hm (by decide) (by decide) (by decide) (by decide +kernel), by omega, e12, by omega,
    n (by decide) (by decide) (by decide) rfl J12, e14⟩

/-- While 11*4 is zero, 1*2 = 12. -/
theorem one_two {n : Nat} (hn : 9 ≤ n) (z : ∀ a, a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 9 ∨ a = 10 ∨ a = 11 → op (2 ^ n) a 4 = 2 ^ n) :
    op (2 ^ n) 1 2 = 12 := by
  have h9 : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have one : ∀ a, a < 20 → op (2 ^ n) a 1 = a + 1 := fun a h => op_one _ _ (by omega)
  have s : ∀ a b, a < 20 → 1 ≤ b → op (2 ^ n) a (b + 1) = op (2 ^ n) (op (2 ^ n) a b) (a + 1) :=
    fun a b h hb => op_succ (by omega) hb
  have five : ∀ a, a < 20 → op (2 ^ n) a 4 = 2 ^ n → op (2 ^ n) a 5 = a + 1 :=
    fun a h e => (row_restart (by omega) (by omega) e 1 (by omega)).trans (one a h)
  have a42 : op (2 ^ n) 4 2 = 6 := by rw [s 4 1 (by omega) (by omega), one 4 (by omega), five 5 (by omega) (z 5 (by simp))]
  have a43 : op (2 ^ n) 4 3 = 7 := by rw [s 4 2 (by omega) (by omega), a42, five 6 (by omega) (z 6 (by simp))]
  have a44 : op (2 ^ n) 4 4 = 8 := by rw [s 4 3 (by omega) (by omega), a43, five 7 (by omega) (z 7 (by simp))]
  have a82 : op (2 ^ n) 8 2 = 10 := by
    rw [s 8 1 (by omega) (by omega), one 8 (by omega), show 8 + 1 = 4 * 2 + 1 from rfl,
      repeats (by omega) (by omega) (z 9 (by simp)) 1 (by omega), one 9 (by omega)]
  have a83 : op (2 ^ n) 8 3 = 11 := by
    rw [s 8 2 (by omega) (by omega), a82, show 8 + 1 = 4 * 2 + 1 from rfl,
      repeats (by omega) (by omega) (z 10 (by simp)) 1 (by omega), one 10 (by omega)]
  have a84 : op (2 ^ n) 8 4 = 12 := by
    rw [s 8 3 (by omega) (by omega), a83, show 8 + 1 = 4 * 2 + 1 from rfl,
      repeats (by omega) (by omega) (z 11 (by simp)) 1 (by omega), one 11 (by omega)]
  rw [s 1 1 (by omega) (by omega), one 1 (by omega), s 2 1 (by omega) (by omega), one 2 (by omega),
    s 3 2 (by omega) (by omega), s 3 1 (by omega) (by omega), one 3 (by omega), a44, a84]

/-- Row C = 12*11 agrees with row 13∘13 as far as the row 11 event, and C*16 is that event. -/
theorem rowC {m : Nat} (hm : 9 ≤ m) : ∃ C', 1 ≤ C' ∧ C' ≤ 2 ^ m ∧
    op (2 ^ m) 12 11 % 2 ^ J m 11 4 = C' % 2 ^ J m 11 4 ∧
    J m (op (2 ^ m) 12 11) 4 = J m 11 4 ∧ J m C' 2 = J m 13 (J m 13 2) := by
  have h9 : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have le {a b : Nat} := @op_le (2 ^ m) _ a b rfl
  obtain ⟨n9, e7, e12, _, ek, _⟩ := base hm
  generalize hn : J m 11 2 = n at n9 e7 e12 ek
  have k : ∀ {a s k : Nat}, 1 ≤ a → a ≤ 512 → s ≤ 9 → k < 9 → lk rows9 512 a (2 ^ s) % 2 ^ k = 0 →
      lk rows9 512 a (2 ^ s) % 2 ^ (k + 1) ≠ 0 → J m a s = k := fun a b c d e f => known hm a b c d e f
  have J12 : J m 1 2 = 4 := k (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have J11 : J m 1 1 = 2 := k (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have nk : n ≤ J m 11 4 := hn ▸ mono (by omega) (by omega) (by omega) (by omega)
  have hnm : n ≤ m := by rw [← hn]; exact tz_le _ _
  have h : J m 11 4 ≤ m := tz_le _ _
  generalize hκ : J m 11 4 = κ at h ek nk ⊢
  -- the zeros of A_n
  have j9 : J m 9 2 = n := by
    have e10 : J m 10 2 = J m 9 2 := next hm (by decide) (by decide) (by omega)
      (k (a := 9) (s := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
    have e11 : J m 11 2 = J m 10 2 := next hm (by decide) (by decide) (by omega)
      (k (a := 10) (s := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
    omega
  have j10 : J m 10 2 = n := by
    have e11 : J m 11 2 = J m 10 2 := next hm (by decide) (by decide) (by omega)
      (k (a := 10) (s := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
    omega
  have j6 : n ≤ J m 6 2 := by
    have e : J m 7 3 = J m 6 2 := next hm (by decide) (by decide) (by omega)
      (k (a := 6) (s := 1) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
    have := mono (m := m) (a := 7) (s := 2) (t := 3) (by omega) (by omega) (by omega) (by omega)
    omega
  have j5 : n ≤ J m 5 2 := by
    have e : J m 6 3 = J m 5 2 := next hm (by decide) (by decide) (by omega)
      (k (a := 5) (s := 1) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)) J11
    have := mono (m := m) (a := 6) (s := 2) (t := 3) (by omega) (by omega) (by omega) (by omega)
    omega
  have hn9 : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) n9
  have hnm2 : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hnm
  have zero : ∀ {r a t : Nat}, r ≤ m → 1 ≤ a → a ≤ 2 ^ r → 2 ^ t ≤ 2 ^ r → r ≤ J m a t → op (2 ^ r) a (2 ^ t) = 2 ^ r := by
    intro r a t hr ha ha' ht hj
    have hrm : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hr
    have t1 := Nat.two_pow_pos t
    have d := (le_tz (m := m) hr).1 hj
    have p := project hP (s := r) (m := m) (a := a) (b := 2 ^ t) hr ha (by omega) t1 (by omega)
    rw [Nat.mod_eq_zero_of_dvd d, red_self ha ha', red_self t1 ht] at p
    exact Nat.le_antisymm (op_le _ _ _ rfl ha' t1 ht) (Nat.le_of_dvd (op_pos t1) (Nat.dvd_of_mod_eq_zero p.symm))
  have o12 : op (2 ^ n) 1 2 = 12 := one_two n9 fun a ha => by
    have : n ≤ J m a 2 := by rcases ha with h | h | h | h | h | h <;> subst h <;> omega
    exact zero (t := 2) hnm (by omega) (by omega) (by omega) this
  -- so 1∘1 = 11 modulo 2^n
  obtain ⟨x1, x2, x3, _⟩ := comp_op (m := m) (a := 1) (b := 1) (by omega) (by omega) (by omega) (by omega)
  generalize hx : cmp m 1 1 = x at x1 x2 x3
  have px := project hP (s := n) (m := m) (a := 1) (b := 2) hnm (by omega) (by omega) (by omega) (by omega)
  rw [red_self (by omega) (by omega), red_self (by omega) (by omega), o12, show (2:Nat) = 1 + 1 from rfl, ← x3] at px
  have xm : x % 2 ^ n = 11 := by
    rw [show 1 + 1 = 2 from rfl, Nat.mod_eq_of_lt (a := 12) (by omega)] at px
    have hd := Nat.div_add_mod (x + 1) (2 ^ n)
    have : x = 2 ^ n * ((x + 1) / 2 ^ n) + 11 := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  -- transport along row 12
  have hκ2 : 2 ^ n ≤ 2 ^ κ := Nat.pow_le_pow_right (by omega) nk
  have z12 : op (2 ^ κ) 12 (2 ^ n) = 2 ^ κ := zero (by omega) (by omega) (by omega) hκ2 (Nat.le_of_eq ek.symm)
  have y1 := red_pos κ x
  have ym : red κ x % 2 ^ n = 11 := by
    have := congrArg (· % 2 ^ n) (red_mod (m := κ) x1)
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 nk)] at this
    omega
  have cong : op (2 ^ m) 12 11 % 2 ^ κ = op (2 ^ m) 12 x % 2 ^ κ := by
    rw [project hP (by omega) (by omega) (by omega) (by omega) (by omega),
      project hP (by omega) (by omega) (by omega) x1 (by omega),
      red_self (m := κ) (a := 12) (by omega) (by omega), red_self (m := κ) (a := 11) (by omega) (by omega)]
    have hd := Nat.div_add_mod (red κ x) (2 ^ n)
    rw [ym] at hd
    rw [← hd, repeats (by omega) (by omega) z12 11 (by omega)]
  have c1 : 1 ≤ op (2 ^ m) 12 11 := op_pos (by omega)
  have c2 : op (2 ^ m) 12 11 ≤ 2 ^ m := le (by omega) (by omega) (by omega)
  have l1 := action_law hP hZ D (m := m) (a := 12) (b := 11) (t := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hn, ek, k (a := 12) (s := 2) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at l1
  -- 12*(1∘1) = 13∘13
  have e := op_comp (m := m) _ 12 1 1 rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hx, op_one _ _ (by omega)] at e
  obtain ⟨_, _, _, w⟩ := comp_op (m := m) (a := 13) (b := 13) (by omega) (by omega) (by omega) (by omega)
  have q : J m (op (2 ^ m) 12 x) 2 = J m 13 (J m 13 2) := by
    rw [e]
    show tz m (op (2 ^ m) (cmp m 13 13) (2 ^ 2)) = _
    rw [w _ (by omega) (by omega), tz_op hP hZ (by omega) (by omega) (op_pos (by omega)) (le (by omega) (by omega) (by omega))]
    rfl
  exact ⟨_, op_pos x1, le (by omega) x1 (by omega), cong, l1, q⟩

/-- If 11*16 is nonzero in A_m, then row 13 is nonzero at column 2^(J 13 2), and earlier. -/
theorem row11 {m : Nat} (hm : 9 ≤ m) (h : J m 11 4 < m) : J m 13 (J m 13 2) < J m 11 4 := by
  have h9 : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  obtain ⟨C', p1, p2, cong, l1, q⟩ := rowC hm
  have c1 : 1 ≤ op (2 ^ m) 12 11 := op_pos (by omega)
  have c2 : op (2 ^ m) 12 11 ≤ 2 ^ m := op_le _ _ _ rfl (by omega) (by omega) (by omega)
  have st := strict (s := 2) c1 c2 (show 2 < 4 by omega) (by omega) (by omega)
  rw [l1] at st
  have tr := J_congr (by omega) c1 c2 p1 p2 cong (by omega) st
  omega

/-- Row B meets the row 13 event at column 2^(J 11 2), and is zero at least as long as 11*4. -/
theorem rowB {m : Nat} (hm : 9 ≤ m) : J m (Targets.B m) (J m 11 2) = J m 13 (J m 13 2) ∧
    J m 11 2 ≤ J m (Targets.B m) 0 ∧ 1 ≤ Targets.B m ∧ Targets.B m ≤ 2 ^ m := by
  have h9 : 2 ^ 9 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  obtain ⟨n9, e7, e12, e13, _, e14⟩ := base hm
  generalize hn : J m 11 2 = n at n9 e7 e12 e13 ⊢
  have hnm : n ≤ m := by rw [← hn]; exact tz_le _ _
  have k : ∀ {a s k : Nat}, 1 ≤ a → a ≤ 512 → s ≤ 9 → k < 9 → lk rows9 512 a (2 ^ s) % 2 ^ k = 0 →
      lk rows9 512 a (2 ^ s) % 2 ^ (k + 1) ≠ 0 → J m a s = k := fun a b c d e f => known hm a b c d e f
  have law {a b t : Nat} (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) (hb : 1 ≤ b) (hb' : b ≤ 2 ^ m) (ht : t ≤ m) :=
    action_law hP hZ D (m := m) (a := a) (b := b) (t := t) ha ha' hb hb' ht
  have bd {a b : Nat} (ha' : a ≤ 2 ^ m) (hb : 1 ≤ b) (hb' : b ≤ 2 ^ m) : 1 ≤ op (2 ^ m) a b ∧ op (2 ^ m) a b ≤ 2 ^ m :=
    ⟨op_pos hb, op_le _ _ _ rfl ha' hb hb'⟩
  have bX := bd (a := 13) (b := 14) (by omega) (by omega) (by omega)
  have x4 := law (a := 13) (b := 14) (t := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [k (a := 13) (s := 1) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    k (a := 14) (s := 1) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), e13] at x4
  have xn := law (a := 13) (b := 14) (t := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [e13, e14] at xn
  have x2 : J m (op (2 ^ m) 13 14) 2 = 2 := by
    have p := project hP (s := 9) (m := m) (a := 13) (b := 14) hm (by omega) (by omega) (by omega) (by omega)
    rw [red_self (by decide) (by decide), red_self (by decide) (by decide), show (2:Nat) ^ 9 = 512 from rfl,
      op_of_allOK ok9 _ _ (by decide) (by decide) (by decide) (by decide)] at p
    have j : J m (lk rows9 512 13 14) 2 = 2 :=
      k (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have l5 : lk rows9 512 13 14 ≤ 512 := by decide +kernel
    exact (J_congr hm (by decide +kernel) (by omega) bX.1 bX.2 p.symm (by omega) (by omega)).trans j
  have x0 : J m (op (2 ^ m) 13 14) 0 = 0 := by
    have p := project hP (s := 9) (m := m) (a := 13) (b := 14) hm (by omega) (by omega) (by omega) (by omega)
    rw [red_self (by decide) (by decide), red_self (by decide) (by decide), show (2:Nat) ^ 9 = 512 from rfl,
      op_of_allOK ok9 _ _ (by decide) (by decide) (by decide) (by decide)] at p
    have j : J m (lk rows9 512 13 14) 0 = 0 :=
      k (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have l5 : lk rows9 512 13 14 ≤ 512 := by decide +kernel
    exact (J_congr hm (by decide +kernel) (by omega) bX.1 bX.2 p.symm (by omega) (by omega)).trans j
  generalize hX : op (2 ^ m) 13 14 = X at bX x4 xn x2 x0
  have bQ := bd (a := X) (b := 12) bX.2 (by omega) (by omega)
  have q2 := law (a := X) (b := 12) (t := 2) bX.1 bX.2 (by omega) (by omega) (by omega)
  rw [x2, k (a := 12) (s := 2) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), x4] at q2
  have qn := law (a := X) (b := 12) (t := 4) bX.1 bX.2 (by omega) (by omega) (by omega)
  rw [x4, e12, xn] at qn
  have q0 := law (a := X) (b := 12) (t := 0) bX.1 bX.2 (by omega) (by omega) (by omega)
  rw [x0, k (a := 12) (s := 0) (k := 0) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel), x0] at q0
  generalize hQ : op (2 ^ m) X 12 = Q at bQ q2 qn q0
  have bn := law (a := Q) (b := 7) (t := 2) bQ.1 bQ.2 (by omega) (by omega) (by omega)
  rw [q2, e7, qn] at bn
  have bB := bd (a := Q) (b := 7) bQ.2 (by omega) (by omega)
  have b0 := law (a := Q) (b := 7) (t := 0) bQ.1 bQ.2 (by omega) (by omega) (by omega)
  rw [q0, k (a := 7) (s := 0) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)] at b0
  have q3 := mono (m := m) (s := 2) (t := 3) bQ.1 bQ.2 (by omega) (by omega)
  show J m (op (2 ^ m) (op (2 ^ m) (op (2 ^ m) 13 14) 12) 7) n = _ ∧
    n ≤ J m (op (2 ^ m) (op (2 ^ m) (op (2 ^ m) 13 14) 12) 7) 0 ∧ 1 ≤ op (2 ^ m) (op (2 ^ m) (op (2 ^ m) 13 14) 12) 7 ∧
    op (2 ^ m) (op (2 ^ m) (op (2 ^ m) 13 14) 12) 7 ≤ 2 ^ m
  rw [hX, hQ]
  exact ⟨bn, by omega, bB⟩

/-- If row 13 is nonzero at column 2^(J 13 2), then d₆₄ is nonzero. -/
theorem d64 {m : Nat} (hm : 9 ≤ m) (h : J m 13 (J m 13 2) < m) : J m (Targets.B m) 6 < m := by
  obtain ⟨e, _, b1, b2⟩ := rowB hm
  have := mono (s := 6) (t := J m 11 2) b1 b2 (by have := (base hm).1; omega) (tz_le _ _)
  omega

/-- J 13 2 = 16, from the entry of A_17. -/
theorem thirteen (h : Targets.ThirteenFour) {m : Nat} (hm : 17 ≤ m) : J m 13 2 = 16 := by
  have h17 : 2 ^ 17 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have p := project hP (s := 17) (m := m) (a := 13) (b := 4) hm (by omega) (by omega) (by omega) (by omega)
  rw [red_self (by decide) (by decide), red_self (by decide) (by decide), h] at p
  have a1 := (le_tz (m := m) (n := op (2 ^ m) 13 4) (s := 16) (by omega)).2 (by omega)
  have a2 := (not_congr (le_tz (m := m) (n := op (2 ^ m) 13 4) (s := 17) (by omega))).2 (by omega)
  show tz m (op (2 ^ m) 13 4) = 16
  omega

/-- A nonzero entry, moved to a table with at least 17 more doublings. -/
theorem lift {m a t : Nat} (ha : 1 ≤ a) (ha' : a ≤ 16) (ht : 4 ≤ t) (hb : 2 ^ t ≤ 2 ^ m) (hz : ¬ Zero m a (2 ^ t)) :
    J (m + 17) a t < m + 17 := by
  have h4 : 2 ^ 4 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  have tm : t ≤ m := (Nat.pow_le_pow_iff_right (by omega)).1 hb
  have t1 := Nat.two_pow_pos t
  have up : ∀ k, ¬ Zero (m + k) a (2 ^ t) := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih =>
      have : 2 ^ m ≤ 2 ^ (m + k) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Solved.NonzeroPersistsStep hP (m + k) a (2 ^ t) ha (by omega) t1 (by omega) ih
  have h := up 17
  have : 2 ^ m ≤ 2 ^ (m + 17) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [zero_iff_J (by omega) (by omega)] at h
  have l : J (m + 17) a t ≤ m + 17 := tz_le _ _
  omega

theorem row13BeforeRow11_of (h : Targets.ThirteenFour) : Targets.Row13BeforeRow11 := by
  rintro ⟨m, hb, hz⟩
  have l := lift (t := 4) (by omega) (by omega) (by omega) hb hz
  have d := row11 (m := m + 17) (by omega) l
  rw [thirteen h (by omega)] at d
  have h17 : 2 ^ 16 ≤ 2 ^ (m + 17) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨m + 17, h17, ?_⟩
  rw [zero_iff_J (by omega) (by omega)]; omega

theorem d64BeforeRow13_of (h : Targets.ThirteenFour) : Targets.D64BeforeRow13 := by
  rintro ⟨m, hb, hz⟩
  have l := lift (t := 16) (by omega) (by omega) (by omega) hb hz
  have d := d64 (m := m + 17) (by omega) (by rw [thirteen h (by omega)]; exact l)
  have h17 : 2 ^ 17 ≤ 2 ^ (m + 17) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨m + 17, by omega, ?_⟩
  have b : Targets.B (m + 17) ≤ 2 ^ (m + 17) := by
    have q1 : op (2 ^ (m + 17)) 13 14 ≤ 2 ^ (m + 17) := op_le _ _ _ rfl (by omega) (by omega) (by omega)
    have q2 : op (2 ^ (m + 17)) (op (2 ^ (m + 17)) 13 14) 12 ≤ 2 ^ (m + 17) := op_le _ _ _ rfl q1 (by omega) (by omega)
    exact op_le _ _ _ rfl q2 (by omega) (by omega)
  rw [show (64:Nat) = 2 ^ 6 from rfl, zero_iff_J b (by omega)]; omega

end Row13
end Laver
