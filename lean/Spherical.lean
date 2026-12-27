import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

section
/-!
For a preperiodic point of x ↦ x² - 2 away from 0, ±2, a multiple of x²
is 2 modulo 4. Except at the points mapping to 0, the same holds for x⁴.
These statements use congruences in a domain and do not require a valuation.
-/
namespace Sphere
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- An explicit congruence with 1 modulo 2. -/
def OddMod (b : R) : Prop := ∃ v : R, b = 1 + 2 * v

/-- The principal ideal of t contains an element congruent to 2 modulo 4. -/
def DivTwo (t : R) : Prop := ∃ u b : R, OddMod b ∧ t * u = 2 * b

variable {a b c x y z d s t : R}

omit [IsDomain R] [CharZero R] in
lemma OddMod.mul (ha : OddMod a) (hb : OddMod b) : OddMod (a * b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v + 2 * u * v, by ring⟩

omit [IsDomain R] [CharZero R] in
lemma DivTwo.of_shift (h : DivTwo ((x ^ 2 - 2) ^ 2)) : DivTwo (x ^ 4) := by
  obtain ⟨u, b, ⟨v, rfl⟩, he⟩ := h
  refine ⟨u, 1 + 2 * (v + (x ^ 2 - 1) * u), ⟨_, rfl⟩, ?_⟩
  linear_combination he

omit [IsDomain R] [CharZero R] in
lemma DivTwo.square_of_fourth (h : DivTwo (x ^ 4)) : DivTwo (x ^ 2) := by
  obtain ⟨u, b, ho, he⟩ := h
  refine ⟨x ^ 2 * u, b, ho, ?_⟩
  linear_combination he

omit [IsDomain R] [CharZero R] in
lemma DivTwo.of_cycle (w : R) (he : (x + 2) * w = 1) : DivTwo (x ^ 2) := by
  refine ⟨2 * w ^ 2, 1 + 2 * (2 * w ^ 2 - 2 * w), ⟨_, rfl⟩, ?_⟩
  have hw : x * w = 1 - 2 * w := by linear_combination he
  calc
    _ = 2 * (x * w) ^ 2 := by ring
    _ = _ := by rw [hw]; ring

omit [IsDomain R] [CharZero R] in
private lemma factor (f : ℕ → R) (step : ∀ n, f (n + 1) = f n ^ 2 - 2)
    (m k : ℕ) : ∃ w : R, f (m + (k + 1)) - 2 = (f m - 2) * ((f m + 2) * w) := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    rw [step]
    ring
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w * (f (m + (k + 1)) + 2), ?_⟩
    rw [← Nat.add_assoc m (k + 1) 1, step]
    linear_combination (f (m + (k + 1)) + 2) * hw

omit [CharZero R] in
private lemma back (f : ℕ → R) (step : ∀ n, f (n + 1) = f n ^ 2 - 2)
    (m : ℕ) (hm : DivTwo (f m ^ 2) ∨ f m = 0 ∨ f m = 2 ∨ f m = -2) :
    DivTwo (f 0 ^ 2) ∨ f 0 = 0 ∨ f 0 = 2 ∨ f 0 = -2 := by
  induction m with
  | zero => exact hm
  | succ m ih =>
    apply ih
    rw [step] at hm
    rcases hm with h | h | h | h
    · exact Or.inl (DivTwo.of_shift h).square_of_fourth
    · exact Or.inl ⟨1, 1, ⟨0, by ring⟩, by linear_combination h⟩
    · have hh : (f m - 2) * (f m + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hh with h1 | h1
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h1)))
      · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1)))
    · have hh : f m ^ 2 = 0 := by linear_combination h
      exact Or.inr (Or.inl (by simpa using hh))

omit [CharZero R] in
theorem preperiodic (f : ℕ → R) (step : ∀ n, f (n + 1) = f n ^ 2 - 2)
    (rep : ∃ m n : ℕ, m < n ∧ f m = f n)
    (hz : f 0 ≠ 0) (hp : f 0 ≠ 2) (hn : f 0 ≠ -2) : DivTwo (f 0 ^ 2) := by
  obtain ⟨m, n, lt, eq⟩ := rep
  have dis : DivTwo (f m ^ 2) ∨ f m = 0 ∨ f m = 2 ∨ f m = -2 := by
    by_cases h : f m = 2
    · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
    obtain ⟨w, hw⟩ := factor f step m k
    rw [Nat.add_assoc] at eq
    rw [← eq] at hw
    left
    apply DivTwo.of_cycle w
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    rw [mul_one, ← hw]
  exact (back f step m dis).resolve_right (by simp [hz, hp, hn])

/-- A product of three such elements cannot be divisible by 16.
Only this parity argument needs that 2 is not a unit. -/
private lemma obstruction (proper : ∀ u : R, 1 ≠ 2 * u)
    (ha : OddMod a) (hb : OddMod b) (hc : OddMod c) (w : R)
    (he : (2 * a) * (2 * b) * (2 * c) = 16 * w) : False := by
  obtain ⟨v, hv⟩ := (ha.mul hb).mul hc
  apply proper (w - v)
  apply mul_left_cancel₀ (show (8 : R) ≠ 0 by norm_num)
  linear_combination he - 8 * hv

theorem product_forces_square (proper : ∀ u : R, 1 ≠ 2 * u)
    (hx : DivTwo (x ^ 4)) (hy : DivTwo (y ^ 2)) (he : x * y = 2 * d) : False := by
  obtain ⟨u, a, ha, ea⟩ := hx
  obtain ⟨v, b, hb, eb⟩ := hy
  apply obstruction proper ha hb hb (d ^ 4 * u * v ^ 2)
  rw [← ea, ← eb]
  calc
    _ = (x * y) ^ 4 * u * v ^ 2 := by ring
    _ = _ := by rw [he]; ring

theorem triple_impossible (proper : ∀ u : R, 1 ≠ 2 * u)
    (hx : DivTwo (x ^ 2)) (hy : DivTwo (y ^ 2)) (hz : DivTwo (z ^ 2))
    (hs : x ^ 2 + s ^ 2 = 4) (ht : y ^ 2 + t ^ 2 = 4)
    (he : x * y * z = 4 * d - 2 * s * t) : False := by
  obtain ⟨u, a, ha, ea⟩ := hx
  obtain ⟨v, b, hb, eb⟩ := hy
  obtain ⟨w, c, hc, ec⟩ := hz
  have es : s ^ 2 * u = 2 * (2 * u - a) := by linear_combination u * hs - ea
  have et : t ^ 2 * v = 2 * (2 * v - b) := by linear_combination v * ht - eb
  apply obstruction proper ha hb hc
    ((d ^ 2 - d * s * t) * u * v * w + (2 * u - a) * (2 * v - b) * w)
  rw [← ea, ← eb, ← ec]
  calc
    _ = (x * y * z) ^ 2 * u * v * w := by ring
    _ = 16 * (d ^ 2 - d * s * t) * u * v * w + 4 * (s ^ 2 * u) * (t ^ 2 * v) * w := by
      rw [he]; ring
    _ = _ := by rw [es, et]; ring

end Sphere
end

section
/-! Double-angle orbits of rational angles in the ring of real algebraic integers. -/
noncomputable section
open Real
namespace Sphere

abbrev A := ↥(integralClosure ℤ ℝ)

theorem proper (u : A) : (1 : A) ≠ 2 * u := by
  intro he
  have hu : IsIntegral ℤ (u : ℝ) := (mem_integralClosure_iff ℤ ℝ).mp u.property
  have h : (1 : ℝ) = 2 * (u : ℝ) := congrArg (fun z : A => (z : ℝ)) he
  obtain ⟨m, hm⟩ := hu.exists_int_iff_exists_rat.mp
    ⟨(1 : ℚ) / 2, by push_cast; linarith⟩
  have hi : (1 : ℤ) = 2 * m := by
    rw [hm] at h
    exact_mod_cast h
  omega

def Angle (θ : ℝ) : Prop := ∃ q : ℚ, θ = (q : ℝ) * π

def C (θ : ℝ) (h : Angle θ) : A :=
  ⟨2 * cos θ, (mem_integralClosure_iff ℤ ℝ).mpr (by
    obtain ⟨q, rfl⟩ := h
    exact isIntegral_two_mul_cos_rat_mul_pi q)⟩

def S (θ : ℝ) (h : Angle θ) : A :=
  ⟨2 * sin θ, (mem_integralClosure_iff ℤ ℝ).mpr (by
    obtain ⟨q, rfl⟩ := h
    exact isIntegral_two_mul_sin_rat_mul_pi q)⟩

@[simp] theorem coe_C (θ : ℝ) (h : Angle θ) : (C θ h : ℝ) = 2 * cos θ := rfl
@[simp] theorem coe_S (θ : ℝ) (h : Angle θ) : (S θ h : ℝ) = 2 * sin θ := rfl

theorem Angle.nmul {θ : ℝ} (h : Angle θ) (n : ℕ) : Angle ((n : ℝ) * θ) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨n * q, by push_cast; ring⟩

theorem Angle.twice {θ : ℝ} (h : Angle θ) : Angle (2 * θ) := by
  simpa using h.nmul 2

theorem Angle.complement {θ : ℝ} (h : Angle θ) : Angle (π / 2 - θ) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨1 / 2 - q, by push_cast; ring⟩

private theorem reduced_cos (q : ℚ) (n : ℕ) :
    cos (n * ((q : ℝ) * π)) = cos (↑(n % (2 * q.den)) * ((q : ℝ) * π)) := by
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  have hmod := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div n (2 * q.den))
  push_cast at hmod
  have harg : (n : ℝ) * ((q : ℝ) * π) =
      ↑(n % (2 * q.den)) * ((q : ℝ) * π) +
      (↑((↑(n / (2 * q.den) : ℕ) : ℤ) * q.num) : ℝ) * (2 * π) := by
    simp only [Int.cast_mul, Int.cast_natCast]
    linear_combination -((q : ℝ) * π) * hmod +
      (2 * (↑(n / (2 * q.den)) : ℝ) * π) * hq
  rw [harg, cos_add_int_mul_two_pi]

private theorem repeat_cos (θ : ℝ) (h : Angle θ) :
    ∃ m n : ℕ, m < n ∧ cos ((↑(2 ^ m : ℕ) : ℝ) * θ) = cos ((↑(2 ^ n : ℕ) : ℝ) * θ) := by
  obtain ⟨q, rfl⟩ := h
  let g : ℕ → Fin (2 * q.den) := fun i =>
    ⟨2 ^ i % (2 * q.den), Nat.mod_lt _ (Nat.mul_pos (by decide) q.den_pos)⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hmod : (2 ^ m : ℕ) % (2 * q.den) = (2 ^ n : ℕ) % (2 * q.den) :=
    congrArg Fin.val he
  have heq : cos ((↑(2 ^ m : ℕ) : ℝ) * ((q : ℝ) * π)) =
      cos ((↑(2 ^ n : ℕ) : ℝ) * ((q : ℝ) * π)) := by
    rw [reduced_cos q (2 ^ m), reduced_cos q (2 ^ n), hmod]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨m, n, hlt, heq⟩
  · exact ⟨n, m, hgt, heq.symm⟩

theorem double_angle (θ : ℝ) (h : Angle θ) :
    C (2 * θ) h.twice = C θ h ^ 2 - 2 := by
  apply Subtype.ext
  change 2 * cos (2 * θ) = (2 * cos θ) ^ 2 - 2
  rw [cos_two_mul]
  ring

theorem circle (θ : ℝ) (h : Angle θ) : C θ h ^ 2 + S θ h ^ 2 = 4 := by
  apply Subtype.ext
  change (2 * cos θ) ^ 2 + (2 * sin θ) ^ 2 = 4
  linear_combination 4 * cos_sq_add_sin_sq θ

theorem div_square (θ : ℝ) (h : Angle θ) (hc : cos θ ≠ 0) (hs : sin θ ≠ 0) :
    DivTwo (C θ h ^ 2) := by
  let f : ℕ → A := fun n => C ((↑(2 ^ n : ℕ) : ℝ) * θ) (h.nmul (2 ^ n))
  have fzero : f 0 = C θ h := by
    apply Subtype.ext
    simp [f]
  have step : ∀ n : ℕ, f (n + 1) = f n ^ 2 - 2 := by
    intro n
    apply Subtype.ext
    change 2 * cos ((↑(2 ^ (n + 1) : ℕ) : ℝ) * θ) =
      (2 * cos ((↑(2 ^ n : ℕ) : ℝ) * θ)) ^ 2 - 2
    push_cast
    rw [show (2 : ℝ) ^ (n + 1) * θ = 2 * (2 ^ n * θ) by ring, cos_two_mul]
    ring
  have rep : ∃ m n : ℕ, m < n ∧ f m = f n := by
    obtain ⟨m, n, hlt, he⟩ := repeat_cos θ h
    refine ⟨m, n, hlt, Subtype.ext ?_⟩
    change 2 * cos ((↑(2 ^ m : ℕ) : ℝ) * θ) = 2 * cos ((↑(2 ^ n : ℕ) : ℝ) * θ)
    rw [he]
  have sn : ¬ (cos θ = 1 ∨ cos θ = -1) := mt sin_eq_zero_iff_cos_eq.mpr hs
  rw [← fzero]
  apply preperiodic f step rep
  · rw [fzero]
    intro e
    exact hc (by have he := congrArg (fun a : A => (a : ℝ)) e; simpa using he)
  · rw [fzero]
    intro e
    have he : 2 * cos θ = 2 := congrArg (fun a : A => (a : ℝ)) e
    exact sn (.inl (by linarith))
  · rw [fzero]
    intro e
    have he : 2 * cos θ = -2 := congrArg (fun a : A => (a : ℝ)) e
    exact sn (.inr (by linarith))

theorem div_fourth (θ : ℝ) (h : Angle θ) (hc : cos θ ≠ 0) (hs : sin θ ≠ 0)
    (hex : cos θ ^ 2 ≠ 1 / 2) : DivTwo (C θ h ^ 4) := by
  have hc' : cos (2 * θ) ≠ 0 := by rw [cos_two_mul]; intro e; apply hex; linarith
  have hs' : sin (2 * θ) ≠ 0 := by rw [sin_two_mul]; exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hc
  apply DivTwo.of_shift
  rw [← double_angle]
  exact div_square _ h.twice hc' hs'

theorem product_one {θ φ δ : ℝ} (h : Angle θ) (k : Angle φ) (j : Angle δ)
    (c : cos θ ≠ 0) (s : sin θ ≠ 0) (c' : cos φ ≠ 0) (s' : sin φ ≠ 0)
    (e : cos δ = cos θ * cos φ) : cos θ ^ 2 = 1 / 2 := by
  by_contra hn
  apply product_forces_square (d := C δ j) proper (div_fourth θ h c s hn) (div_square φ k c' s')
  apply Subtype.ext
  change (2 * cos θ) * (2 * cos φ) = 2 * (2 * cos δ)
  linear_combination -4 * e

theorem product_pair {θ φ δ : ℝ} (h : Angle θ) (k : Angle φ) (j : Angle δ)
    (c : cos θ ≠ 0) (s : sin θ ≠ 0) (c' : cos φ ≠ 0) (s' : sin φ ≠ 0)
    (e : cos δ = cos θ * cos φ) : cos θ ^ 2 = 1 / 2 ∧ cos φ ^ 2 = 1 / 2 :=
  ⟨product_one h k j c s c' s' e, product_one k h j c' s' c s (e.trans (mul_comm _ _))⟩

theorem no_general {b c L d : ℝ} (hb : Angle b) (hc : Angle c) (hL : Angle L) (hd : Angle d)
    (bc : cos b ≠ 0) (bs : sin b ≠ 0) (cc : cos c ≠ 0) (cs : sin c ≠ 0)
    (lc : cos L ≠ 0) (ls : sin L ≠ 0)
    (e : cos d = sin b * sin c + cos b * cos c * cos L) : False := by
  apply triple_impossible (d := C d hd) proper (div_square b hb bc bs)
    (div_square c hc cc cs) (div_square L hL lc ls) (circle b hb) (circle c hc)
  apply Subtype.ext
  change 2 * cos b * (2 * cos c) * (2 * cos L) = 4 * (2 * cos d) - 2 * (2 * sin b) * (2 * sin c)
  linear_combination -8 * e

end Sphere
end
end

section
/-!
All four quantities are rational multiples of π. The first two families in
`Families` are the trivial solutions. The last two give all exceptions.
-/
open Real Set
namespace Sphere

def Quarter (t : ℝ) : Prop := t = π / 4 ∨ t = -(π / 4)

def LongDistance (L d : ℝ) : Prop :=
  (L = π / 4 ∧ d = π / 3) ∨ (L = 3 * π / 4 ∧ d = 2 * π / 3)

def Families (b c L d : ℝ) : Prop :=
  (b = 0 ∧ c = 0 ∧ d = L) ∨
  ((b = 0 ∨ c = 0) ∧ L = π / 2 ∧ d = π / 2) ∨
  (((b = 0 ∧ Quarter c) ∨ (c = 0 ∧ Quarter b)) ∧ LongDistance L d) ∨
  (L = π / 2 ∧ Quarter b ∧
    ((c = b ∧ d = π / 3) ∨ (c = -b ∧ d = 2 * π / 3)))

variable {b c t L d : ℝ}

private theorem cos_three_quarters : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

private theorem cos_two_thirds : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

private theorem sqroot : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem lat_sin (ht : t ∈ Ioo (-(π / 2)) (π / 2)) (hne : t ≠ 0) :
    sin t ≠ 0 := by
  exact mt (sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1, pi_pos])
    (by linarith [ht.2, pi_pos])).mp hne

private theorem long_cos (hl : L ∈ Ioo 0 π) (hn : L ≠ π / 2) : cos L ≠ 0 := by
  intro h
  exact hn (injOn_cos (Ioo_subset_Icc_self hl) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    (h.trans cos_pi_div_two.symm))

private theorem quarter_of_sq (ht : t ∈ Ioo (-(π / 2)) (π / 2))
    (hs : cos t ^ 2 = 1 / 2) : Quarter t := by
  have hh : cos t = cos (π / 4) := by
    apply (sq_eq_sq₀ (cos_pos_of_mem_Ioo ht).le
      (cos_pos_of_mem_Ioo (x := π / 4) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).le).mp
    rw [hs, cos_pi_div_four]
    nlinarith [sqroot]
  have ha : |t| = π / 4 := by
    apply injOn_cos
    · exact ⟨abs_nonneg _, (abs_lt.mpr ht).le.trans (by linarith [pi_pos])⟩
    · exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    · rwa [cos_abs]
  rcases le_total 0 t with h | h
  · exact Or.inl ((abs_of_nonneg h).symm.trans ha)
  · rw [abs_of_nonpos h] at ha
    exact Or.inr (by linarith)

private theorem long_of_sq (hl : L ∈ Ioo 0 π) (hs : cos L ^ 2 = 1 / 2) :
    L = π / 4 ∨ L = 3 * π / 4 := by
  have hh : cos L ^ 2 = cos (π / 4) ^ 2 := by
    rw [hs, cos_pi_div_four]
    nlinarith [sqroot]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
  · exact Or.inl (injOn_cos (Ioo_subset_Icc_self hl)
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ h)
  · right
    apply injOn_cos (Ioo_subset_Icc_self hl) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [h, cos_pi_div_four, cos_three_quarters]

private theorem cos_quarter (h : Quarter t) : cos t = √2 / 2 := by
  rcases h with rfl | rfl <;> simp [cos_pi_div_four]

private theorem distance_eq (hd : d ∈ Ioo 0 π) {e : ℝ} (he : e ∈ Icc 0 π)
    (eq : cos d = cos e) : d = e :=
  injOn_cos (Ioo_subset_Icc_self hd) he eq

private theorem one_zero (ht : Angle t) (hl : Angle L) (hd : Angle d)
    (rt : t ∈ Ioo (-(π / 2)) (π / 2)) (rl : L ∈ Ioo 0 π) (rd : d ∈ Ioo 0 π)
    (ht0 : t ≠ 0) (hl0 : L ≠ π / 2) (eq : cos d = cos t * cos L) :
    Quarter t ∧ LongDistance L d := by
  obtain ⟨st, sl⟩ := product_pair ht hl hd (cos_pos_of_mem_Ioo rt).ne' (lat_sin rt ht0)
    (long_cos rl hl0) (sin_pos_of_mem_Ioo rl).ne' eq
  have qt := quarter_of_sq rt st
  refine ⟨qt, ?_⟩
  rw [cos_quarter qt] at eq
  rcases long_of_sq rl sl with h | h
  · refine Or.inl ⟨h, distance_eq rd ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_⟩
    rw [eq, h, cos_pi_div_four, cos_pi_div_three]
    nlinarith [sqroot]
  · refine Or.inr ⟨h, distance_eq rd ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_⟩
    rw [eq, h, cos_three_quarters, cos_two_thirds]
    nlinarith [sqroot]

private theorem two_nonzero (hb : Angle b) (hc : Angle c) (hd : Angle d)
    (rb : b ∈ Ioo (-(π / 2)) (π / 2)) (rc : c ∈ Ioo (-(π / 2)) (π / 2))
    (rd : d ∈ Ioo 0 π) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (eq : cos d = sin b * sin c) :
    Quarter b ∧ ((c = b ∧ d = π / 3) ∨ (c = -b ∧ d = 2 * π / 3)) := by
  have bp := (cos_pos_of_mem_Ioo rb).ne'
  have cp := (cos_pos_of_mem_Ioo rc).ne'
  obtain ⟨sb, sc⟩ := product_pair hb.complement hc.complement hd
    (by rw [cos_pi_div_two_sub]; exact lat_sin rb hb0)
    (by rw [sin_pi_div_two_sub]; exact bp)
    (by rw [cos_pi_div_two_sub]; exact lat_sin rc hc0)
    (by rw [sin_pi_div_two_sub]; exact cp)
    (by rw [cos_pi_div_two_sub, cos_pi_div_two_sub]; exact eq)
  rw [cos_pi_div_two_sub] at sb sc
  have qb := quarter_of_sq rb (by linarith [cos_sq_add_sin_sq b])
  have qc := quarter_of_sq rc (by linarith [cos_sq_add_sin_sq c])
  refine ⟨qb, ?_⟩
  have cases : c = b ∨ c = -b := by
    rcases qb with rfl | rfl <;> rcases qc with rfl | rfl <;> simp
  rcases cases with h | h
  · refine Or.inl ⟨h, distance_eq rd ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_⟩
    rw [eq, h, cos_pi_div_three, ← sq, sb]
  · refine Or.inr ⟨h, distance_eq rd ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_⟩
    rw [eq, h, sin_neg, mul_neg, ← sq, sb, cos_two_thirds]

theorem genuine_impossible (hb : Angle b) (hc : Angle c) (hl : Angle L) (hd : Angle d)
    (rb : b ∈ Ioo (-(π / 2)) (π / 2)) (rc : c ∈ Ioo (-(π / 2)) (π / 2))
    (rl : L ∈ Ioo 0 π) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hl0 : L ≠ π / 2) :
    cos d ≠ sin b * sin c + cos b * cos c * cos L :=
  no_general hb hc hl hd (cos_pos_of_mem_Ioo rb).ne' (lat_sin rb hb0)
    (cos_pos_of_mem_Ioo rc).ne' (lat_sin rc hc0) (long_cos rl hl0) (sin_pos_of_mem_Ioo rl).ne'

theorem classify (hb : Angle b) (hc : Angle c) (hl : Angle L) (hd : Angle d)
    (rb : b ∈ Ioo (-(π / 2)) (π / 2)) (rc : c ∈ Ioo (-(π / 2)) (π / 2))
    (rl : L ∈ Ioo 0 π) (rd : d ∈ Ioo 0 π) :
    cos d = sin b * sin c + cos b * cos c * cos L ↔ Families b c L d := by
  constructor
  · intro eq
    by_cases hb0 : b = 0
    · rw [hb0, sin_zero, cos_zero, zero_mul, zero_add, one_mul] at eq
      by_cases hc0 : c = 0
      · rw [hc0, cos_zero, one_mul] at eq
        exact Or.inl ⟨hb0, hc0, distance_eq rd (Ioo_subset_Icc_self rl) eq⟩
      by_cases hl0 : L = π / 2
      · rw [hl0, cos_pi_div_two, mul_zero] at eq
        exact Or.inr (Or.inl ⟨Or.inl hb0, hl0, distance_eq rd
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (eq.trans cos_pi_div_two.symm)⟩)
      obtain ⟨q, ds⟩ := one_zero hc hl hd rc rl rd hc0 hl0 eq
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨hb0, q⟩, ds⟩))
    by_cases hc0 : c = 0
    · rw [hc0, sin_zero, cos_zero, mul_zero, zero_add, mul_one] at eq
      by_cases hl0 : L = π / 2
      · rw [hl0, cos_pi_div_two, mul_zero] at eq
        exact Or.inr (Or.inl ⟨Or.inr hc0, hl0, distance_eq rd
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (eq.trans cos_pi_div_two.symm)⟩)
      obtain ⟨q, ds⟩ := one_zero hb hl hd rb rl rd hb0 hl0 eq
      exact Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨hc0, q⟩, ds⟩))
    by_cases hl0 : L = π / 2
    · rw [hl0, cos_pi_div_two, mul_zero, add_zero] at eq
      exact Or.inr (Or.inr (Or.inr ⟨hl0, two_nonzero hb hc hd rb rc rd hb0 hc0 eq⟩))
    exact (genuine_impossible hb hc hl hd rb rc rl hb0 hc0 hl0 eq).elim
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, ds⟩ | ⟨rfl, q, h⟩)
    · simp
    · rcases h with rfl | rfl <;> simp
    · rcases h with ⟨rfl, hq⟩ | ⟨rfl, hq⟩ <;>
        rcases ds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [cos_zero, sin_zero, mul_zero, zero_mul, one_mul, mul_one, zero_add,
          cos_quarter hq, cos_pi_div_four, cos_three_quarters, cos_pi_div_three, cos_two_thirds] <;>
        nlinarith [sqroot]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases q with rfl | rfl <;>
        simp only [cos_pi_div_two, mul_zero, add_zero, sin_neg, sin_pi_div_four,
          cos_pi_div_three, cos_two_thirds] <;> nlinarith [sqroot]

end Sphere
end
