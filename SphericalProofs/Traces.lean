module

public import SphericalProofs.Parity
public import Mathlib.NumberTheory.Niven
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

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
