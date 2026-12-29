module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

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
