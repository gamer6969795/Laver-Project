import Laver.Lemmas
/-!
# The action law

Only the power of 2 in b matters for the power of 2 in a*b. So each a acts on exponents by `J m a`, and
  J (a*b) (J a t) = J a (J b t).
This turns a question about a table with 2^m rows into one about exponents up to m.

The law is proved here from `Projection`, `ZeroColumns` and `SelfDistributive`. Those follow from four
tasks on the board (F1 to F4), all now proved in Laver.Proofs. Import those four files and use them like this:

  have hL := lastColumn_of Solved.ProjectionStep Solved.LastColumnStep
  have hP := projection_of Solved.ProjectionStep Solved.LastColumnStep
  have law := action_law hP (Solved.ZeroColumnsStep hL) (Solved.SelfDistributiveStep hL)
-/
namespace Laver

/-- The two steps give the last column of every table. -/
theorem lastColumn_of (h1 : Targets.ProjectionStep) (h2 : Targets.LastColumnStep) : Targets.LastColumn := by
  intro m
  induction m with
  | zero => intro a ha ha'; obtain rfl : a = 1 := by simp at ha'; omega
            decide
  | succ m ih => exact h2 m ih (h1 m ih)

/-- The two steps give the projection of every table. -/
theorem projection_of (h1 : Targets.ProjectionStep) (h2 : Targets.LastColumnStep) : Targets.Projection :=
  fun m => h1 m (lastColumn_of h1 h2 m)

theorem le_tz : ∀ {m n s : Nat}, s ≤ m → (s ≤ tz m n ↔ 2 ^ s ∣ n) := by
  intro m
  induction m with
  | zero => intro n s h; obtain rfl : s = 0 := by omega
            simp
  | succ m ih =>
    intro n s h
    cases s with
    | zero => simp
    | succ s =>
      rw [tz]
      split
      · rename_i h0
        obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.add_le_add_iff_right, ih (by omega), Nat.pow_succ,
          Nat.mul_comm (2 ^ s) 2, Nat.mul_dvd_mul_iff_left (by omega)]
      · rename_i h0
        constructor
        · intro h; omega
        · intro hd
          have : 2 ∣ n := Nat.dvd_trans ⟨2 ^ s, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hd
          omega

theorem tz_le : ∀ m n, tz m n ≤ m := by
  intro m
  induction m with
  | zero => intro n; simp [tz]
  | succ m ih => intro n; rw [tz]; split
                 · have := ih (n / 2); omega
                 · omega

theorem tz_ext {m x y : Nat} (h : ∀ s, s ≤ m → (2 ^ s ∣ x ↔ 2 ^ s ∣ y)) : tz m x = tz m y := by
  have h1 := (le_tz (tz_le m x)).2 ((h _ (tz_le m x)).1 ((le_tz (tz_le m x)).1 (Nat.le_refl _)))
  have h2 := (le_tz (tz_le m y)).2 ((h _ (tz_le m y)).2 ((le_tz (tz_le m y)).1 (Nat.le_refl _)))
  omega

theorem tz_pow {m u : Nat} (h : u ≤ m) : tz m (2 ^ u) = u := by
  have h1 := (le_tz (n := 2 ^ u) h).2 (Nat.dvd_refl _)
  have h2 := (Nat.pow_dvd_pow_iff_le_right (by omega)).1 ((le_tz (tz_le m (2 ^ u))).1 (Nat.le_refl _))
  omega

theorem red_pos (m a : Nat) : 1 ≤ red m a := by simp [red]
theorem red_le (m a : Nat) : red m a ≤ 2 ^ m := by
  have := Nat.mod_lt (a - 1) (Nat.two_pow_pos m); simp only [red]; omega
theorem red_self {m a : Nat} (h1 : 1 ≤ a) (h2 : a ≤ 2 ^ m) : red m a = a := by
  rw [red, Nat.mod_eq_of_lt (by omega)]; omega
theorem red_red {s m : Nat} (h : s ≤ m) (a : Nat) : red s (red m a) = red s a := by
  simp only [red, Nat.add_sub_cancel]; rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
theorem dvd_red {p s x : Nat} (h : p ≤ s) (hx : 1 ≤ x) : 2 ^ p ∣ red s x ↔ 2 ^ p ∣ x := by
  have hd : 2 ^ p ∣ 2 ^ s * ((x - 1) / 2 ^ s) := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)
  have he : x = 2 ^ s * ((x - 1) / 2 ^ s) + red s x := by
    have := Nat.div_add_mod (x - 1) (2 ^ s); simp only [red]; omega
  constructor
  · intro h1; rw [he]; exact Nat.dvd_add hd h1
  · intro h1; rw [he] at h1; exact (Nat.dvd_add_right hd).1 h1

/-- `Projection` from A_m straight down to A_s. -/
theorem project (hP : Targets.Projection) {s m a b : Nat} (h : s ≤ m) (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m)
    (hb : 1 ≤ b) (hb' : b ≤ 2 ^ m) : op (2 ^ m) a b % 2 ^ s = op (2 ^ s) (red s a) (red s b) % 2 ^ s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d generalizing a b with
  | zero => rw [red_self (m := s) ha (by simpa using ha'), red_self (m := s) hb (by simpa using hb')]; rfl
  | succ d ih =>
    have h1 := hP (s + d) a b ha ha' hb hb'
    have hd : 2 ^ s ∣ 2 ^ (s + d) := Nat.pow_dvd_pow 2 (Nat.le_add_right _ _)
    have h2 := congrArg (· % 2 ^ s) h1
    simp only [Nat.mod_mod_of_dvd _ hd] at h2
    rw [← Nat.add_assoc, h2, ih (red_pos _ _) (red_pos _ _) (red_le _ _) (red_le _ _),
      red_red (Nat.le_add_right _ _), red_red (Nat.le_add_right _ _)]

/-- Only the power of 2 in x matters for the power of 2 in a*x. -/
theorem tz_op (hP : Targets.Projection) (hZ : Targets.ZeroColumns) {m a x : Nat} (ha : 1 ≤ a)
    (ha' : a ≤ 2 ^ m) (hx : 1 ≤ x) (hx' : x ≤ 2 ^ m) : tz m (op (2 ^ m) a x) = J m a (tz m x) := by
  have key : ∀ s, s ≤ m → ∃ p, p ≤ s ∧ ∀ y, 1 ≤ y → y ≤ 2 ^ m → (2 ^ s ∣ op (2 ^ m) a y ↔ 2 ^ p ∣ y) := by
    intro s hs
    obtain ⟨p, hp, h⟩ := hZ s (red s a) (red_pos _ _) (red_le _ _)
    refine ⟨p, hp, fun y h1 h2 => ?_⟩
    rw [← dvd_red hp h1, ← h _ (red_pos _ _) (red_le _ _), Nat.dvd_iff_mod_eq_zero,
      project hP hs ha ha' h1 h2, ← Nat.dvd_iff_mod_eq_zero, Zero]
    constructor
    · intro hd
      exact Nat.le_antisymm (op_le _ _ _ rfl (red_le _ _) (red_pos _ _) (red_le _ _))
        (Nat.le_of_dvd (op_pos (red_pos _ _)) hd)
    · intro he; rw [he]; exact Nat.dvd_refl _
  refine tz_ext fun s hs => ?_
  obtain ⟨p, hp, h⟩ := key s hs
  have hu := tz_le m x
  rw [h x hx hx', h _ (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by omega) hu),
    ← le_tz (Nat.le_trans hp hs), ← le_tz (Nat.le_trans hp hs), tz_pow hu]

/-- The action law: J (a*b) (J a t) = J a (J b t). -/
theorem action_law (hP : Targets.Projection) (hZ : Targets.ZeroColumns) (hD : Targets.SelfDistributive)
    {m a b t : Nat} (ha : 1 ≤ a) (ha' : a ≤ 2 ^ m) (hb : 1 ≤ b) (hb' : b ≤ 2 ^ m) (ht : t ≤ m) :
    J m (op (2 ^ m) a b) (J m a t) = J m a (J m b t) := by
  have h1 : 1 ≤ 2 ^ t := Nat.two_pow_pos _
  have h2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht
  have le {a b : Nat} := @op_le (2 ^ m) _ a b rfl
  rw [show J m a t = tz m (op (2 ^ m) a (2 ^ t)) from rfl, show J m b t = tz m (op (2 ^ m) b (2 ^ t)) from rfl,
    ← tz_op hP hZ (op_pos hb) (le ha' hb hb') (op_pos h1) (le ha' h1 h2),
    ← tz_op hP hZ ha ha' (op_pos h1) (le hb' h1 h2), hD m a b _ ha ha' hb hb' h1 h2]

/-- a*2^t is zero exactly when the action of a sends t to the top. -/
theorem zero_iff_J {m a t : Nat} (ha' : a ≤ 2 ^ m) (ht : t ≤ m) : Zero m a (2 ^ t) ↔ J m a t = m := by
  have h1 : 1 ≤ 2 ^ t := Nat.two_pow_pos _
  have h2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht
  constructor
  · intro h; rw [J, h, tz_pow (Nat.le_refl _)]
  · intro h
    have h3 := (le_tz (Nat.le_refl m)).1 (Nat.le_of_eq h.symm)
    exact Nat.le_antisymm (op_le _ _ _ rfl ha' h1 h2) (Nat.le_of_dvd (op_pos h1) h3)

end Laver
