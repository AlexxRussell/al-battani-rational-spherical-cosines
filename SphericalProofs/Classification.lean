module

public import SphericalProofs.Traces

@[expose] public section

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
