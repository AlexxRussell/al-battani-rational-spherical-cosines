module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Sphere

/-- For signed latitudes b and c, longitude separation L and spherical distance d,
all rational multiples of π in the indicated open intervals, the spherical
cosine equation holds precisely in two elementary families and twelve
isolated ordered cases. All angles are in radians. -/
theorem rational_spherical_cosines :
  ∀ {b c L d : ℝ},
    (∃ q : ℚ, b = (q : ℝ) * Real.pi) →
    (∃ q : ℚ, c = (q : ℝ) * Real.pi) →
    (∃ q : ℚ, L = (q : ℝ) * Real.pi) →
    (∃ q : ℚ, d = (q : ℝ) * Real.pi) →
    (-(Real.pi / 2) < b ∧ b < Real.pi / 2) →
    (-(Real.pi / 2) < c ∧ c < Real.pi / 2) →
    (0 < L ∧ L < Real.pi) → (0 < d ∧ d < Real.pi) →
    (Real.cos d = Real.sin b * Real.sin c + Real.cos b * Real.cos c * Real.cos L ↔
      (b = 0 ∧ c = 0 ∧ d = L) ∨
      ((b = 0 ∨ c = 0) ∧ L = Real.pi / 2 ∧ d = Real.pi / 2) ∨
      (((b = 0 ∧ (c = Real.pi / 4 ∨ c = -(Real.pi / 4))) ∨
        (c = 0 ∧ (b = Real.pi / 4 ∨ b = -(Real.pi / 4)))) ∧
        ((L = Real.pi / 4 ∧ d = Real.pi / 3) ∨
         (L = 3 * Real.pi / 4 ∧ d = 2 * Real.pi / 3))) ∨
      (L = Real.pi / 2 ∧ (b = Real.pi / 4 ∨ b = -(Real.pi / 4)) ∧
        ((c = b ∧ d = Real.pi / 3) ∨ (c = -b ∧ d = 2 * Real.pi / 3)))) := by
  sorry

end Sphere
