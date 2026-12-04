import GoldbachE9.Statement
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Analysis.ComplexAnalysis
import GoldbachE9.Analysis.LFunctionBounds
import GoldbachE9.Analysis.RankinSmooth
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# QRH Partial-Sum Consequences: Character Sums, Möbius Sums, Rough Möbius Sums, and Prime Sums

This module formalizes the contour-integration and partial-sum consequences of `QRH σ₀`
needed by `MajorArc.lean` and `TypeI.lean`:

1. **Rectangle Contour-Shift Helpers**:
   - `contour_shift_holomorphic`: holomorphic rectangle contour shift on `[σ₁, σ] × [-T, T]`.
   - `contour_shift_simple_pole_one`: rectangle contour shift with a simple pole at `s = 1`
     of residue `R`.
2. **Interval Character Sums (Major Arc Lemma 5.4)**:
   - `qrh_char_sum_upto`, `qrh_char_sum_interval`: twisted character sums for `χ ≠ 1`.
3. **Pure Möbius Twisted Sums (Major Arc Lemma 5.5 & Type I)**:
   - `LSeries_moebius_char`, `invLFunction`, `qrh_invLFunction_bound`,
     `qrh_moebius_twisted_sum`.
4. **Unified Rough Möbius Convolution + Rankin Bounds**:
   - `qrh_rough_moebius_twisted_sum_upto`, `qrh_rough_moebius_twisted_sum`,
     `qrh_rough_moebius_sum_upto`.
5. **Prime Character Sums & Harmonic Window Sum**:
   - `qrh_vonMangoldt_char_sum`, `qrh_prime_char_sum`, `qrh_prime_ap_sum`,
     `qrh_harmonic_prime_window`.
-/

open scoped Classical Real ComplexConjugate Topology BigOperators ArithmeticFunction.Moebius Interval
open Complex Real MeasureTheory Filter Set Metric Finset

namespace GoldbachE9

/-! ## Section 1: Rectangle Contour-Shift Helpers -/

section ContourShift

/-- **Holomorphic rectangle contour shift**:
If `g : ℂ → ℂ` is differentiable on the closed rectangle `[σ₁, σ] × [-T, T]` (`σ₁ ≤ σ`, `0 ≤ T`),
then the right vertical integral equals the left vertical integral plus the horizontal integrals:
`∫ t in (-T)..T, g (σ + t * I) = (∫ t in (-T)..T, g (σ₁ + t * I)) + (1 / I) * (∫ u in σ₁..σ, g (u + T * I)) - (1 / I) * (∫ u in σ₁..σ, g (u - T * I))`. -/
theorem contour_shift_holomorphic {g : ℂ → ℂ} {σ₁ σ T : ℝ}
    (hσ : σ₁ ≤ σ) (hT : 0 ≤ T)
    (hg : DifferentiableOn ℂ g (Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T)) :
    ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((σ₁ : ℂ) + (-T : ℂ) * Complex.I) ((σ : ℂ) + (T : ℂ) * Complex.I)
    (by
      have hre : (([[((σ₁ : ℂ) + (-T : ℂ) * Complex.I).re, ((σ : ℂ) + (T : ℂ) * Complex.I).re]] :
          Set ℝ)) = Set.Icc σ₁ σ := by
        simp [Set.uIcc_of_le hσ]
      have him : (([[((σ₁ : ℂ) + (-T : ℂ) * Complex.I).im, ((σ : ℂ) + (T : ℂ) * Complex.I).im]] :
          Set ℝ)) = Set.Icc (-T) T := by
        simp [Set.uIcc_of_le (by linarith : -T ≤ T)]
      rwa [hre, him])
  simp only [add_re, ofReal_re, mul_re, neg_re, I_re, mul_zero, neg_im, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul, ofReal_neg, neg_mul,
    neg_zero] at hrect
  have hbot_eq : (∫ u in σ₁..σ, g ((u : ℂ) + -((T : ℂ) * Complex.I))) =
      ∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [sub_eq_add_neg]
  rw [hbot_eq] at hrect
  -- `hrect : bot - top + I * right - I * left = 0`
  have hI : Complex.I * (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * (∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)) := by
    linear_combination hrect
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hI]
  field_simp [Complex.I_ne_zero]

/-- Explicit vertical integral `∫ t in (-T)..T, (x + t * I)⁻¹ = 2 * arctan (T / x)` for `x ≠ 0`. -/
private lemma integral_inv_vertical {x T : ℝ} (hx : x ≠ 0) :
    (∫ t in (-T)..T, ((x : ℂ) + (t : ℂ) * Complex.I)⁻¹) =
      (2 * Real.arctan (T / x) : ℂ) := by
  have hsplit : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      ((x / (x ^ 2 + t ^ 2) : ℝ) : ℂ) - ((t / (x ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro t
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
        Complex.normSq_apply, Complex.add_im, Complex.mul_im, zero_add, sub_re, sub_zero, sq]
    · simp only [Complex.inv_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
        Complex.normSq_apply, Complex.add_re, Complex.mul_re, sub_self, sub_im,
        zero_sub, sq, neg_div]
  simp_rw [hsplit]
  have hc1 : Continuous (fun t : ℝ => ((x / (x ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun t => ?_)
    positivity
  have hc2 : Continuous (fun t : ℝ => ((t / (x ^ 2 + t ^ 2) : ℝ) : ℂ) * Complex.I) := by
    refine (Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun t => ?_)).mul
      continuous_const
    positivity
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have h1 : (∫ t in (-T)..T, x / (x ^ 2 + t ^ 2)) = 2 * Real.arctan (T / x) := by
    rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg]
    ring
  have h2 : (∫ t in (-T)..T, t / (x ^ 2 + t ^ 2)) = 0 := by
    rw [integral_id_div_sq_add_sq hx, neg_sq, sub_self, zero_div]
  rw [h1, h2]
  simp

/-- Explicit horizontal integral `∫ u in a..b, (u + y * I)⁻¹` for `y ≠ 0`. -/
private lemma integral_inv_horizontal {a b y : ℝ} (hy : y ≠ 0) :
    (∫ u in a..b, ((u : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      (((Real.log (y ^ 2 + b ^ 2) - Real.log (y ^ 2 + a ^ 2)) / 2 : ℝ) : ℂ) -
        ((Real.arctan (b / y) - Real.arctan (a / y) : ℝ) : ℂ) * Complex.I := by
  have hsplit : ∀ u : ℝ, ((u : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      ((u / (y ^ 2 + u ^ 2) : ℝ) : ℂ) - ((y / (y ^ 2 + u ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro u
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero,
        Complex.normSq_apply, Complex.add_im, Complex.mul_im, zero_add, sub_re, sub_zero, sq]
      ring
    · simp only [Complex.inv_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
        Complex.normSq_apply, Complex.add_re, Complex.mul_re, sub_self, sub_im,
        zero_sub, sq, neg_div]
      ring
  simp_rw [hsplit]
  have hc1 : Continuous (fun u : ℝ => ((u / (y ^ 2 + u ^ 2) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun u => ?_)
    positivity
  have hc2 : Continuous (fun u : ℝ => ((y / (y ^ 2 + u ^ 2) : ℝ) : ℂ) * Complex.I) := by
    refine (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun u => ?_)).mul
      continuous_const
    positivity
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_id_div_sq_add_sq hy, integral_div_sq_add_sq]

/-- Exact rectangle integral for the simple pole `s ↦ 1 / (s - 1)` around `[σ₁, σ] × [-T, T]`
with `σ₁ < 1 < σ` and `0 < T`. -/
lemma rectangle_integral_inv_sub_one {σ₁ σ T : ℝ} (hσ₁ : σ₁ < 1) (h1σ : 1 < σ) (hT : 0 < T) :
    (∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) =
      2 * (Real.pi : ℂ) +
        ((∫ t in (-T)..T, (1 : ℂ) / ((σ₁ : ℂ) + (t : ℂ) * Complex.I - 1)) +
          (1 / Complex.I) * (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) + (T : ℂ) * Complex.I - 1)) -
          (1 / Complex.I) * (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) - (T : ℂ) * Complex.I - 1))) := by
  set a : ℝ := σ₁ - 1
  set b : ℝ := σ - 1
  have ha_neg : a < 0 := sub_neg.mpr hσ₁
  have hb_pos : 0 < b := sub_pos.mpr h1σ
  have ha_ne : a ≠ 0 := ha_neg.ne
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hright : (∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) =
      (2 * Real.arctan (T / b) : ℂ) := by
    have hcongr : ∀ t : ℝ, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - 1) =
        ((b : ℂ) + (t : ℂ) * Complex.I)⁻¹ := fun t => by
      rw [one_div]; congr 1; dsimp [b]; push_cast; ring
    simp_rw [hcongr]
    exact integral_inv_vertical hb_ne
  have hleft : (∫ t in (-T)..T, (1 : ℂ) / ((σ₁ : ℂ) + (t : ℂ) * Complex.I - 1)) =
      (2 * Real.arctan (T / a) : ℂ) := by
    have hcongr : ∀ t : ℝ, (1 : ℂ) / ((σ₁ : ℂ) + (t : ℂ) * Complex.I - 1) =
        ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹ := fun t => by
      rw [one_div]; congr 1; dsimp [a]; push_cast; ring
    simp_rw [hcongr]
    exact integral_inv_vertical ha_ne
  have htop : (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) + (T : ℂ) * Complex.I - 1)) =
      (((Real.log (T ^ 2 + b ^ 2) - Real.log (T ^ 2 + a ^ 2)) / 2 : ℝ) : ℂ) -
        ((Real.arctan (b / T) - Real.arctan (a / T) : ℝ) : ℂ) * Complex.I := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) (1 : ℝ) (a := σ₁) (b := σ)
    have hcongr : (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) + (T : ℂ) * Complex.I - 1)) =
        ∫ u in σ₁..σ, (((u - 1 : ℝ) : ℂ) + (T : ℂ) * Complex.I)⁻¹ := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [one_div]; congr 1; push_cast; ring
    rw [hcongr, hshift]
    exact integral_inv_horizontal hT.ne'
  have hbot : (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) - (T : ℂ) * Complex.I - 1)) =
      (((Real.log ((-T) ^ 2 + b ^ 2) - Real.log ((-T) ^ 2 + a ^ 2)) / 2 : ℝ) : ℂ) -
        ((Real.arctan (b / (-T)) - Real.arctan (a / (-T)) : ℝ) : ℂ) * Complex.I := by
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) (1 : ℝ) (a := σ₁) (b := σ)
    have hcongr : (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) - (T : ℂ) * Complex.I - 1)) =
        ∫ u in σ₁..σ, (((u - 1 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [one_div]; congr 1; push_cast; ring
    rw [hcongr, hshift]
    exact integral_inv_horizontal (neg_ne_zero.mpr hT.ne')
  rw [hright, hleft, htop, hbot]
  have h1 : Real.arctan (b / T) + Real.arctan (T / b) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hb_pos hT)
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan ((-a) / T) + Real.arctan (T / (-a)) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha_neg) hT)
    rw [inv_div] at hinv
    linarith
  have h3 : Real.arctan (a / T) = -Real.arctan ((-a) / T) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have h4 : Real.arctan (T / a) = -Real.arctan (T / (-a)) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hIinv : (1 : ℂ) / Complex.I = -Complex.I := by
    field_simp [Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hIinv]
  simp only [neg_sq, div_neg, Real.arctan_neg]
  apply Complex.ext
  · simp
    linarith
  · simp

/-- **Rectangle contour shift with a simple pole at `s = 1`**:
If `σ₁ < 1 < σ`, `0 < T`, `h` is differentiable on `[σ₁, σ] × [-T, T]`, and
`g s - R / (s - 1) = h s` for all `s ∈ [σ₁, σ] × [-T, T]` with `s ≠ 1`, then
`(1 / (2 * π)) * ∫ t in (-T)..T, g (σ + t * I)` equals `R` plus `(1 / (2 * π))` times the
left vertical and horizontal boundary integrals. -/
theorem contour_shift_simple_pole_one {g h : ℂ → ℂ} {R : ℂ} {σ₁ σ T : ℝ}
    (hσ₁ : σ₁ < 1) (h1σ : 1 < σ) (hT : 0 < T)
    (hh : DifferentiableOn ℂ h (Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T))
    (hg : ∀ s ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T, s ≠ 1 → g s - R / (s - 1) = h s) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I) =
      R + (1 / (2 * (Real.pi : ℂ))) *
        ((∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I))) := by
  have hσ_le : σ₁ ≤ σ := (hσ₁.trans h1σ).le
  have hshift_h := contour_shift_holomorphic hσ_le hT.le hh
  have hpole := rectangle_integral_inv_sub_one hσ₁ h1σ hT
  -- Continuity of `h` and `R / (s - 1)` on the four boundary edges.
  have hh_cont : ContinuousOn h (Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T) := hh.continuousOn
  have hright_g : (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-T)..T, h ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        R * (∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) := by
    have hcongr : ∀ t ∈ Set.uIcc (-T) T,
        g ((σ : ℂ) + (t : ℂ) * Complex.I) =
          h ((σ : ℂ) + (t : ℂ) * Complex.I) +
            R * ((1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      have hmem : (σ : ℂ) + (t : ℂ) * Complex.I ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T :=
        ⟨by simp [hσ_le], by simpa using ht⟩
      have hne : (σ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h1 => by
        have := congr_arg Complex.re h1; simp at this; linarith
      have heq := hg _ hmem hne
      rw [mul_one_div]
      exact eq_add_of_sub_eq heq
    have hint1 : IntervalIntegrable (fun t : ℝ => h ((σ : ℂ) + (t : ℂ) * Complex.I)) volume (-T) T := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      exact hh_cont.comp (by fun_prop) fun t ht => ⟨by simp [hσ_le], by simpa using ht⟩
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.div (by fun_prop) fun t h0 => ?_
      have := congr_arg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hint1 (hint2.const_mul R),
      intervalIntegral.integral_const_mul]
  have hleft_g : (∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-T)..T, h ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
        R * (∫ t in (-T)..T, (1 : ℂ) / ((σ₁ : ℂ) + (t : ℂ) * Complex.I - 1)) := by
    have hcongr : ∀ t ∈ Set.uIcc (-T) T,
        g ((σ₁ : ℂ) + (t : ℂ) * Complex.I) =
          h ((σ₁ : ℂ) + (t : ℂ) * Complex.I) +
            R * ((1 : ℂ) / ((σ₁ : ℂ) + (t : ℂ) * Complex.I - 1)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
      have hmem : (σ₁ : ℂ) + (t : ℂ) * Complex.I ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T :=
        ⟨by simp [hσ_le], by simpa using ht⟩
      have hne : (σ₁ : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h1 => by
        have := congr_arg Complex.re h1; simp at this; linarith
      have heq := hg _ hmem hne
      rw [mul_one_div]
      exact eq_add_of_sub_eq heq
    have hint1 : IntervalIntegrable (fun t : ℝ => h ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) volume (-T) T := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      exact hh_cont.comp (by fun_prop) fun t ht => ⟨by simp [hσ_le], by simpa using ht⟩
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((σ₁ : ℂ) + (t : ℂ) * Complex.I - 1)) volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.div (by fun_prop) fun t h0 => ?_
      have := congr_arg Complex.re h0; simp at this; linarith
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hint1 (hint2.const_mul R),
      intervalIntegral.integral_const_mul]
  have htop_g : (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) =
      (∫ u in σ₁..σ, h ((u : ℂ) + (T : ℂ) * Complex.I)) +
        R * (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) + (T : ℂ) * Complex.I - 1)) := by
    have hcongr : ∀ u ∈ Set.uIcc σ₁ σ,
        g ((u : ℂ) + (T : ℂ) * Complex.I) =
          h ((u : ℂ) + (T : ℂ) * Complex.I) +
            R * ((1 : ℂ) / ((u : ℂ) + (T : ℂ) * Complex.I - 1)) := by
      intro u hu
      rw [Set.uIcc_of_le hσ_le] at hu
      have hmem : (u : ℂ) + (T : ℂ) * Complex.I ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T :=
        ⟨by simpa using hu, by simp; linarith⟩
      have hne : (u : ℂ) + (T : ℂ) * Complex.I ≠ 1 := fun h1 => by
        have := congr_arg Complex.im h1; simp at this; linarith
      have heq := hg _ hmem hne
      rw [mul_one_div]
      exact eq_add_of_sub_eq heq
    have hint1 : IntervalIntegrable (fun u : ℝ => h ((u : ℂ) + (T : ℂ) * Complex.I)) volume σ₁ σ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hσ_le ?_
      exact hh_cont.comp (by fun_prop) fun u hu => ⟨by simpa using hu, by simp; linarith⟩
    have hint2 : IntervalIntegrable (fun u : ℝ => (1 : ℂ) / ((u : ℂ) + (T : ℂ) * Complex.I - 1)) volume σ₁ σ := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.div (by fun_prop) fun u h0 => ?_
      have := congr_arg Complex.im h0; simp at this; linarith
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hint1 (hint2.const_mul R),
      intervalIntegral.integral_const_mul]
  have hbot_g : (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)) =
      (∫ u in σ₁..σ, h ((u : ℂ) - (T : ℂ) * Complex.I)) +
        R * (∫ u in σ₁..σ, (1 : ℂ) / ((u : ℂ) - (T : ℂ) * Complex.I - 1)) := by
    have hcongr : ∀ u ∈ Set.uIcc σ₁ σ,
        g ((u : ℂ) - (T : ℂ) * Complex.I) =
          h ((u : ℂ) - (T : ℂ) * Complex.I) +
            R * ((1 : ℂ) / ((u : ℂ) - (T : ℂ) * Complex.I - 1)) := by
      intro u hu
      rw [Set.uIcc_of_le hσ_le] at hu
      have hmem : (u : ℂ) - (T : ℂ) * Complex.I ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T :=
        ⟨by simpa using hu, by simp; linarith⟩
      have hne : (u : ℂ) - (T : ℂ) * Complex.I ≠ 1 := fun h1 => by
        have := congr_arg Complex.im h1; simp at this; linarith
      have heq := hg _ hmem hne
      rw [mul_one_div]
      exact eq_add_of_sub_eq heq
    have hint1 : IntervalIntegrable (fun u : ℝ => h ((u : ℂ) - (T : ℂ) * Complex.I)) volume σ₁ σ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hσ_le ?_
      exact hh_cont.comp (by fun_prop) fun u hu => ⟨by simpa using hu, by simp; linarith⟩
    have hint2 : IntervalIntegrable (fun u : ℝ => (1 : ℂ) / ((u : ℂ) - (T : ℂ) * Complex.I - 1)) volume σ₁ σ := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.div (by fun_prop) fun u h0 => ?_
      have := congr_arg Complex.im h0; simp at this; linarith
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hint1 (hint2.const_mul R),
      intervalIntegral.integral_const_mul]
  rw [hright_g, hleft_g, htop_g, hbot_g, hshift_h, hpole]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

end ContourShift

/-! ## Shared Analytic Helpers for Perron Contour Shifts -/

section PerronHelpers

/-- Elementary bound `Real.log u ≤ (1 / α) * u ^ α` for `1 ≤ u` and `0 < α`. -/
private lemma real_log_le_inv_mul_rpow {u α : ℝ} (hu : 1 ≤ u) (hα : 0 < α) :
    Real.log u ≤ (1 / α) * u ^ α := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : Real.log (u ^ α) ≤ u ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos α)
  rw [Real.log_rpow hu_pos] at h1
  have h2 : α * Real.log u ≤ u ^ α := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hα.le)
  have hcancel : (1 / α) * (α * Real.log u) = Real.log u := by field_simp [hα.ne']
  linarith

/-- Helper: `1 < Real.log 3`. -/
private lemma one_lt_log_three' : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- Vertical-line integral bound: for `0 < σ₁` and `0 ≤ T`,
`∫ t in (-T)..T, 1 / (σ₁ + |t|) = 2 * Real.log (1 + T / σ₁)`. -/
private lemma integral_inv_add_abs_eq {σ₁ T : ℝ} (hσ₁ : 0 < σ₁) (hT : 0 ≤ T) :
    (∫ t in (-T)..T, (1 : ℝ) / (σ₁ + |t|)) = 2 * Real.log (1 + T / σ₁) := by
  have hcont : Continuous (fun t : ℝ => (1 : ℝ) / (σ₁ + |t|)) := by
    refine continuous_const.div (continuous_const.add continuous_abs) fun t => ?_
    linarith [abs_nonneg t]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (0 : ℝ)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hpos_int : (∫ t in (0 : ℝ)..T, (1 : ℝ) / (σ₁ + |t|)) = Real.log (1 + T / σ₁) := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) T, (1 : ℝ) / (σ₁ + |t|) = (σ₁ + t)⁻¹ := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      rw [one_div, abs_of_nonneg ht.1]
    rw [intervalIntegral.integral_congr hcongr]
    have hftc : (∫ t in (0 : ℝ)..T, (σ₁ + t)⁻¹) = Real.log (σ₁ + T) - Real.log (σ₁ + 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (σ₁ + t))
        (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le hT] at ht
        have hpos : 0 < σ₁ + t := by linarith [ht.1]
        have hd := ((hasDerivAt_id t).const_add σ₁).log hpos.ne'
        simpa [one_div] using hd
      · refine ContinuousOn.intervalIntegrable_of_Icc hT fun t ht => ?_
        have hne : σ₁ + t ≠ 0 := by linarith [ht.1]
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    rw [hftc, add_zero, ← Real.log_div (by linarith) hσ₁.ne']
    congr 1
    field_simp [hσ₁.ne']
  have hneg_int : (∫ t in (-T)..(0 : ℝ), (1 : ℝ) / (σ₁ + |t|)) =
      ∫ t in (0 : ℝ)..T, (1 : ℝ) / (σ₁ + |t|) := by
    have hsub := intervalIntegral.integral_comp_neg (fun t : ℝ => (1 : ℝ) / (σ₁ + |t|))
      (a := (0 : ℝ)) (b := T)
    simp only [neg_zero, abs_neg] at hsub
    exact hsub.symm
  rw [hneg_int, hpos_int]
  ring

/-- General holomorphic Perron + rectangle contour shift bound:
for `a : ℕ → ℂ` with `‖a n‖ ≤ 1`, `G : ℂ → ℂ` matching its Dirichlet series on `Re s > 1`
and holomorphic on `[σ₁, σ] × [-x, x]` with `‖G s‖ ≤ M_G` there (where `0 < σ₁ < 1`, `1 ≤ N`,
`x = N + 1/2`, `σ = 1 + 1 / log (2 * x)`), we have:
`‖∑ n ∈ Icc 1 N, a n‖ ≤ 16 * exp 1 * log (2 * x) + (2 / π) * M_G * (x ^ σ₁ * log (1 + x / σ₁) + exp 1)`. -/
private lemma perron_contour_shift_holomorphic_bound {a : ℕ → ℂ} {G : ℂ → ℂ}
    {σ₁ M_G : ℝ} {N : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1)
    (hσ₁_pos : 0 < σ₁) (hσ₁_lt : σ₁ < 1) (hN : 1 ≤ N) (hM_G : 0 ≤ M_G)
    (hG_eq : ∀ s : ℂ, 1 < s.re →
      (∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ s else 0) = G s)
    (hG_diff : DifferentiableOn ℂ G
      (Set.Icc σ₁ (1 + 1 / Real.log (2 * ((N : ℝ) + 1 / 2))) ×ℂ
        Set.Icc (-((N : ℝ) + 1 / 2)) ((N : ℝ) + 1 / 2)))
    (hG_bound : ∀ s ∈ Set.Icc σ₁ (1 + 1 / Real.log (2 * ((N : ℝ) + 1 / 2))) ×ℂ
        Set.Icc (-((N : ℝ) + 1 / 2)) ((N : ℝ) + 1 / 2), ‖G s‖ ≤ M_G) :
    let x : ℝ := (N : ℝ) + 1 / 2
    ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤
      16 * Real.exp 1 * Real.log (2 * x) +
        (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1) := by
  intro x
  set σ : ℝ := 1 + 1 / Real.log (2 * x)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_ge : (3 / 2 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx_pos : 0 < x := by linarith
  have h2x_ge3 : (3 : ℝ) ≤ 2 * x := by linarith
  have hlog2x_gt1 : 1 < Real.log (2 * x) :=
    one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h2x_ge3)
  have hlog2x_pos : 0 < Real.log (2 * x) := zero_lt_one.trans hlog2x_gt1
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hlog2x_pos]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log (2 * x) ≤ 1 := (div_le_one hlog2x_pos).mpr hlog2x_gt1.le
    linarith
  have hσ₁_le_σ : σ₁ ≤ σ := (hσ₁_lt.trans hσ1).le
  have hxσ_le : x ^ σ ≤ Real.exp 1 * x := by
    have hsplit : x ^ σ = x * x ^ (1 / Real.log (2 * x)) := by
      dsimp [σ]
      rw [Real.rpow_add hx_pos, Real.rpow_one]
    rw [hsplit, Real.rpow_def_of_pos hx_pos, mul_comm (Real.exp 1) x]
    gcongr
    have hlog_le : Real.log x ≤ Real.log (2 * x) :=
      Real.log_le_log hx_pos (by linarith)
    have hdiv_le : Real.log x * (1 / Real.log (2 * x)) ≤ 1 := by
      rw [mul_one_div, div_le_one hlog2x_pos]
      exact hlog_le
    exact hdiv_le
  -- Step 1: Truncated Perron formula on `Re s = σ` with `T = x`.
  have hperron := truncated_perron_dirichlet zero_le_one ha hσ1 hσ2 hx_pos hN
  dsimp only at hperron
  have hperron_rhs :
      8 * 1 * (x ^ σ / x) * (1 / (σ - 1) + Real.log (2 * x)) ≤
        16 * Real.exp 1 * Real.log (2 * x) := by
    have hσm1 : 1 / (σ - 1) = Real.log (2 * x) := by
      dsimp [σ]; rw [add_sub_cancel_left, one_div_one_div]
    have hdiv : x ^ σ / x ≤ Real.exp 1 := by
      rw [div_le_iff₀ hx_pos]; exact hxσ_le
    rw [hσm1, mul_one]
    calc 8 * (x ^ σ / x) * (Real.log (2 * x) + Real.log (2 * x))
        ≤ 8 * Real.exp 1 * (Real.log (2 * x) + Real.log (2 * x)) := by gcongr
      _ = 16 * Real.exp 1 * Real.log (2 * x) := by ring
  -- Replace `F` by `G` on `Re s = σ > 1`.
  let g : ℂ → ℂ := fun s => G s * ((x : ℂ) ^ s) / s
  have hInt_eq :
      (∫ t in (-x)..x,
        (∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) else 0) *
          ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t in (-x)..x, g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [g]
    rw [hG_eq ((σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ1)]
  rw [hInt_eq] at hperron
  -- Step 2: Shift contour left from `σ` to `σ₁`.
  have hg_diff : DifferentiableOn ℂ g (Set.Icc σ₁ σ ×ℂ Set.Icc (-x) x) := by
    refine (hG_diff.mul ?_).div differentiableOn_id fun s hs => ?_
    · have hpow : (fun z : ℂ => (x : ℂ) ^ z) = fun z => Complex.exp ((Real.log x : ℂ) * z) := by
        ext z
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
          Complex.ofReal_log hx_pos.le]
      change DifferentiableOn ℂ (fun z : ℂ => (x : ℂ) ^ z) _
      rw [hpow]
      exact ((differentiable_id.const_mul _).cexp).differentiableOn
    · intro h0
      have := hs.1.1
      rw [h0, Complex.zero_re] at this
      linarith
  have hshift := contour_shift_holomorphic hσ₁_le_σ hx_pos.le hg_diff
  -- Step 3: Bound left vertical integral.
  have hleft_le : ‖∫ t in (-x)..x, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * M_G * x ^ σ₁ * Real.log (1 + x / σ₁) := by
    have hdom_int : IntervalIntegrable (fun t : ℝ => 2 * M_G * x ^ σ₁ * ((1 : ℝ) / (σ₁ + |t|)))
        volume (-x) x := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs) ?_)
      intro t; linarith [abs_nonneg t]
    have hpt : ∀ t ∈ Set.Ioc (-x) x,
        ‖g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2 * M_G * x ^ σ₁ * ((1 : ℝ) / (σ₁ + |t|)) := by
      intro t ht
      have hs_mem : (σ₁ : ℂ) + (t : ℂ) * Complex.I ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-x) x :=
        ⟨by simp [hσ₁_le_σ], by simp [ht.1.le, ht.2]⟩
      dsimp [g]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : ((σ₁ : ℂ) + (t : ℂ) * Complex.I).re = σ₁ := by simp
      rw [hre]
      have hG_le := hG_bound _ hs_mem
      have hnorm_ge : (σ₁ + |t|) / 2 ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have h1 : σ₁ ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa [abs_of_pos hσ₁_pos] using Complex.abs_re_le_norm ((σ₁ : ℂ) + (t : ℂ) * Complex.I)
        have h2 : |t| ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa using Complex.abs_im_le_norm ((σ₁ : ℂ) + (t : ℂ) * Complex.I)
        linarith
      have hden_pos : 0 < (σ₁ + |t|) / 2 := by linarith [abs_nonneg t]
      calc ‖G ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ σ₁ /
            ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ M_G * x ^ σ₁ / ((σ₁ + |t|) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hG_le (Real.rpow_nonneg hx_pos.le _)) hden_pos hnorm_ge
        _ = 2 * M_G * x ^ σ₁ * ((1 : ℝ) / (σ₁ + |t|)) := by
            have hne : σ₁ + |t| ≠ 0 := by linarith [abs_nonneg t]
            field_simp [hne]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -x ≤ x)
      (ae_of_all _ hpt) hdom_int
    rw [intervalIntegral.integral_const_mul, integral_inv_add_abs_eq hσ₁_pos hx_pos.le] at hbd
    linarith
  -- Step 4: Bound both horizontal integrals.
  have hhoriz_le : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ u in σ₁..σ, g ((u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * M_G * Real.exp 1 := by
    intro sgn hsgn
    have hpt : ∀ u ∈ Set.uIoc σ₁ σ,
        ‖g ((u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I)‖ ≤ M_G * Real.exp 1 := by
      intro u hu
      rw [Set.uIoc_of_le hσ₁_le_σ] at hu
      have him_abs : |sgn * x| = x := by rw [abs_mul, hsgn, one_mul, abs_of_pos hx_pos]
      have hs_mem : (u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I ∈
          Set.Icc σ₁ σ ×ℂ Set.Icc (-x) x :=
        ⟨by simp [hu.1.le, hu.2], by simp [abs_le.mp him_abs.le]⟩
      dsimp [g]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre : ((u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I).re = u := by simp
      rw [hre]
      have hG_le := hG_bound _ hs_mem
      have hpow_le : x ^ u ≤ Real.exp 1 * x :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2).trans hxσ_le
      have hnorm_ge : x ≤ ‖(u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I)
        simpa [him_abs] using this
      calc ‖G ((u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I)‖ * x ^ u /
            ‖(u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I‖
          ≤ M_G * (Real.exp 1 * x) / x :=
            div_le_div₀ (by positivity)
              (mul_le_mul hG_le hpow_le (Real.rpow_nonneg hx_pos.le _) hM_G) hx_pos hnorm_ge
        _ = M_G * Real.exp 1 := by field_simp [hx_pos.ne']
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |σ - σ₁| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hσ₁_le_σ)]
      linarith
    calc ‖∫ u in σ₁..σ, g ((u : ℂ) + ((sgn * x : ℝ) : ℂ) * Complex.I)‖
        ≤ M_G * Real.exp 1 * |σ - σ₁| := hbd
      _ ≤ M_G * Real.exp 1 * 2 := by gcongr
      _ = 2 * M_G * Real.exp 1 := by ring
  have htop_le : ‖∫ u in σ₁..σ, g ((u : ℂ) + (x : ℂ) * Complex.I)‖ ≤ 2 * M_G * Real.exp 1 := by
    simpa using hhoriz_le 1 (by norm_num)
  have hbot_le : ‖∫ u in σ₁..σ, g ((u : ℂ) - (x : ℂ) * Complex.I)‖ ≤ 2 * M_G * Real.exp 1 := by
    have h := hhoriz_le (-1) (by norm_num)
    simpa [sub_eq_add_neg] using h
  -- Step 5: Combine Perron error and contour-shifted integral.
  have hcont_le :
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-x)..x, g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1) := by
    rw [hshift, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hsum_le :
        ‖(∫ t in (-x)..x, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (x : ℂ) * Complex.I)) -
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (x : ℂ) * Complex.I))‖ ≤
        4 * M_G * x ^ σ₁ * Real.log (1 + x / σ₁) + 4 * M_G * Real.exp 1 := by
      have h1 := norm_sub_le
        ((∫ t in (-x)..x, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (x : ℂ) * Complex.I)))
        ((1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (x : ℂ) * Complex.I)))
      have h2 := norm_add_le
        (∫ t in (-x)..x, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I))
        ((1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (x : ℂ) * Complex.I)))
      rw [norm_mul, norm_div, norm_one, Complex.norm_I, div_one, one_mul] at h1 h2
      linarith
    calc 1 / (2 * Real.pi) * _
        ≤ 1 / (2 * Real.pi) *
            (4 * M_G * x ^ σ₁ * Real.log (1 + x / σ₁) + 4 * M_G * Real.exp 1) := by
          gcongr
      _ = (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1) := by
          field_simp [Real.pi_ne_zero]
          ring
  calc ‖∑ n ∈ Finset.Icc 1 N, a n‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, a n) -
            (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-x)..x, g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-x)..x, g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ 16 * Real.exp 1 * Real.log (2 * x) +
          (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1) :=
        add_le_add (hperron.trans hperron_rhs) hcont_le

end PerronHelpers

/-! ## Section 2: Interval Character Sums under QRH (Major Arc Lemma 5.4) -/

section CharacterSums

/-- Prefix twisted character sum bound under `QRH σ₀` for nontrivial characters `χ ≠ 1`. -/
theorem qrh_char_sum_upto {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 →
      ∀ (Δ : ℝ) (N : ℕ), 1 ≤ N →
        ‖∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
          C * (N : ℝ) ^ ((1 + σ₀) / 2) * ((Q : ℝ) * ((N : ℝ) + |Δ| + 3)) ^ ε := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := hQRH.1
  have hσ₀_hi : σ₀ < 1 := hQRH.2.1
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C_L, hC_L_pos, hC_L⟩ := qrh_littlewood_bounds hQRH hε2
  set C₁ : ℝ := 16 * Real.exp 1 * (2 / ε) * (2 : ℝ) ^ (ε / 2)
  set C₂ : ℝ := (2 / Real.pi) * C_L * (2 : ℝ) ^ (ε / 2) *
    (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2) + Real.exp 1)
  set C : ℝ := C₁ + C₂ + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C₁ := by positivity
    have h2 : 0 ≤ C₂ := by positivity
    linarith
  refine ⟨C, hC_pos, fun Q _ χ hχ Δ N hN => ?_⟩
  set x : ℝ := (N : ℝ) + 1 / 2
  set X : ℝ := (Q : ℝ) * ((N : ℝ) + |Δ| + 3)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hX_ge4 : (4 : ℝ) ≤ X := by dsimp [X]; nlinarith [abs_nonneg Δ]
  have hX_pos : 0 < X := by linarith
  have hNσ₁_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ σ₁ := Real.one_le_rpow hN1 hσ₁_pos.le
  have hxσ₁_le : x ^ σ₁ ≤ 2 * (N : ℝ) ^ σ₁ := by
    have hx_le : x ≤ 2 * (N : ℝ) := by dsimp [x]; linarith
    calc x ^ σ₁ ≤ (2 * (N : ℝ)) ^ σ₁ := Real.rpow_le_rpow hx_pos.le hx_le hσ₁_pos.le
      _ = (2 : ℝ) ^ σ₁ * (N : ℝ) ^ σ₁ := Real.mul_rpow (by norm_num) hN_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ σ₁ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁_lt.le) (by positivity)
      _ = 2 * (N : ℝ) ^ σ₁ := by rw [Real.rpow_one]
  let a : ℕ → ℂ := fun n => χ n * (n : ℂ) ^ (Complex.I * (Δ : ℂ))
  let G : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ (s - Complex.I * (Δ : ℂ))
  have ha_le : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 1 := by
    intro n hn
    dsimp [a]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (Complex.I * (Δ : ℂ)).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact χ.norm_le_one n
  have hG_eq : ∀ s : ℂ, 1 < s.re →
      (∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ s else 0) = G s := by
    intro s hs
    have hw_re : 1 < (s - Complex.I * (Δ : ℂ)).re := by simpa using hs
    dsimp [G]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw_re]
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases n with _ | k
    · simp [LSeries.term]
    · set m : ℕ := k + 1
      have hm_pos : 0 < m := by omega
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      simp only [show 1 ≤ m by omega, ↓reduceIte, LSeries.term_of_ne_zero hm_pos.ne', a]
      rw [Complex.cpow_sub _ _ hm_ne]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne)]
  have hG_diff : DifferentiableOn ℂ G
      (Set.Icc σ₁ (1 + 1 / Real.log (2 * x)) ×ℂ Set.Icc (-x) x) :=
    ((DirichletCharacter.differentiable_LFunction hχ).comp
      (differentiable_id.sub_const _)).differentiableOn
  set M_G : ℝ := C_L * (2 * X) ^ (ε / 2)
  have hM_G_nn : 0 ≤ M_G := by positivity
  have hG_bound : ∀ s ∈ Set.Icc σ₁ (1 + 1 / Real.log (2 * x)) ×ℂ Set.Icc (-x) x, ‖G s‖ ≤ M_G := by
    intro s hs
    have hs_re : σ₁ ≤ (s - Complex.I * (Δ : ℂ)).re := by simpa using hs.1.1
    have hlit := (hC_L Q χ (s - Complex.I * (Δ : ℂ)) hs_re (fun h => absurd h hχ)).1
    refine hlit.trans ?_
    dsimp [M_G]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hε2.le) hC_L_pos.le
    have him : |(s - Complex.I * (Δ : ℂ)).im| + 3 ≤ 2 * ((N : ℝ) + |Δ| + 3) := by
      have him_eq : (s - Complex.I * (Δ : ℂ)).im = s.im - Δ := by simp
      rw [him_eq]
      have hs_im : |s.im| ≤ x := abs_le.mpr hs.2
      have htri : |s.im - Δ| ≤ |s.im| + |Δ| := abs_sub _ _
      dsimp [x] at hs_im
      linarith [abs_nonneg Δ]
    calc (Q : ℝ) * (|(s - Complex.I * (Δ : ℂ)).im| + 3)
        ≤ (Q : ℝ) * (2 * ((N : ℝ) + |Δ| + 3)) :=
          mul_le_mul_of_nonneg_left him (by positivity)
      _ = 2 * X := by dsimp [X]; ring
  have hmain := perron_contour_shift_holomorphic_bound ha_le hσ₁_pos hσ₁_lt hN hM_G_nn
    hG_eq hG_diff hG_bound
  dsimp only at hmain
  -- Absorb logarithms into `X ^ (ε / 2)`.
  have hlog2x_le : Real.log (2 * x) ≤ (2 / ε) * (2 * X) ^ (ε / 2) := by
    have hle : 2 * x ≤ 2 * X := by
      have h1 : 2 * x ≤ 2 * ((N : ℝ) + |Δ| + 3) := by dsimp [x]; linarith [abs_nonneg Δ]
      have h2 : 2 * ((N : ℝ) + |Δ| + 3) ≤ 2 * X := by dsimp [X]; nlinarith [abs_nonneg Δ]
      linarith
    calc Real.log (2 * x) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hle
      _ ≤ (1 / (ε / 2)) * (2 * X) ^ (ε / 2) := real_log_le_inv_mul_rpow (by linarith) hε2
      _ = (2 / ε) * (2 * X) ^ (ε / 2) := by ring
  have hlog1x_le : Real.log (1 + x / σ₁) ≤ (2 / ε) * (3 * X) ^ (ε / 2) := by
    have hσ₁_ge : (3 / 4 : ℝ) ≤ σ₁ := by dsimp [σ₁]; linarith
    have hle : 1 + x / σ₁ ≤ 3 * X := by
      have hdiv : x / σ₁ ≤ x / (3 / 4) := div_le_div_of_nonneg_left hx_pos.le (by norm_num) hσ₁_ge
      have h1 : 1 + x / (3 / 4) ≤ 3 * ((N : ℝ) + |Δ| + 3) := by
        dsimp [x]; linarith [abs_nonneg Δ]
      have h2 : 3 * ((N : ℝ) + |Δ| + 3) ≤ 3 * X := by dsimp [X]; nlinarith [abs_nonneg Δ]
      linarith
    calc Real.log (1 + x / σ₁) ≤ Real.log (3 * X) :=
          Real.log_le_log (by positivity) hle
      _ ≤ (1 / (ε / 2)) * (3 * X) ^ (ε / 2) := real_log_le_inv_mul_rpow (by linarith) hε2
      _ = (2 / ε) * (3 * X) ^ (ε / 2) := by ring
  have hXhalf_ge1 : (1 : ℝ) ≤ X ^ (ε / 2) := Real.one_le_rpow (by linarith) hε2.le
  have hXhalf_mul : X ^ (ε / 2) * X ^ (ε / 2) = X ^ ε := by
    rw [← Real.rpow_add hX_pos, add_halves]
  have hterm1 : 16 * Real.exp 1 * Real.log (2 * x) ≤ C₁ * (N : ℝ) ^ σ₁ * X ^ ε := by
    have h2X : (2 * X) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * X ^ (ε / 2) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    calc 16 * Real.exp 1 * Real.log (2 * x)
        ≤ 16 * Real.exp 1 * ((2 / ε) * ((2 : ℝ) ^ (ε / 2) * X ^ (ε / 2))) := by
          rw [← h2X]; gcongr
      _ = C₁ * 1 * X ^ (ε / 2) := by dsimp [C₁]; ring
      _ ≤ C₁ * (N : ℝ) ^ σ₁ * (X ^ (ε / 2) * X ^ (ε / 2)) := by
          have h1 : C₁ * 1 ≤ C₁ * (N : ℝ) ^ σ₁ :=
            mul_le_mul_of_nonneg_left hNσ₁_ge1 (by positivity)
          have h2 : X ^ (ε / 2) ≤ X ^ (ε / 2) * X ^ (ε / 2) :=
            le_mul_of_one_le_right (by positivity) hXhalf_ge1
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C₁ * (N : ℝ) ^ σ₁ * X ^ ε := by rw [hXhalf_mul]
  have hterm2 : (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1) ≤
      C₂ * (N : ℝ) ^ σ₁ * X ^ ε := by
    have h2X : (2 * X) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * X ^ (ε / 2) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    have h3X : (3 * X) ^ (ε / 2) = (3 : ℝ) ^ (ε / 2) * X ^ (ε / 2) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    have hinner : x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1 ≤
        (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2) + Real.exp 1) * (N : ℝ) ^ σ₁ * X ^ (ε / 2) := by
      have ha' : x ^ σ₁ * Real.log (1 + x / σ₁) ≤
          (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2)) * (N : ℝ) ^ σ₁ * X ^ (ε / 2) := by
        calc x ^ σ₁ * Real.log (1 + x / σ₁)
            ≤ (2 * (N : ℝ) ^ σ₁) * ((2 / ε) * ((3 : ℝ) ^ (ε / 2) * X ^ (ε / 2))) := by
              rw [← h3X]
              exact mul_le_mul hxσ₁_le hlog1x_le (Real.log_nonneg (by
                have : 0 ≤ x / σ₁ := by positivity
                linarith)) (by positivity)
          _ = (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2)) * (N : ℝ) ^ σ₁ * X ^ (ε / 2) := by ring
      have hb' : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) ^ σ₁ * X ^ (ε / 2) := by
        have h1 : Real.exp 1 ≤ Real.exp 1 * (N : ℝ) ^ σ₁ :=
          le_mul_of_one_le_right (Real.exp_pos 1).le hNσ₁_ge1
        exact h1.trans (le_mul_of_one_le_right (by positivity) hXhalf_ge1)
      linarith
    calc (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1)
        ≤ (2 / Real.pi) * (C_L * ((2 : ℝ) ^ (ε / 2) * X ^ (ε / 2))) *
            ((2 * (2 / ε) * (3 : ℝ) ^ (ε / 2) + Real.exp 1) * (N : ℝ) ^ σ₁ * X ^ (ε / 2)) := by
          dsimp [M_G]; rw [h2X]
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C₂ * (N : ℝ) ^ σ₁ * (X ^ (ε / 2) * X ^ (ε / 2)) := by dsimp [C₂]; ring
      _ = C₂ * (N : ℝ) ^ σ₁ * X ^ ε := by rw [hXhalf_mul]
  calc ‖∑ n ∈ Finset.Icc 1 N, a n‖
      ≤ 16 * Real.exp 1 * Real.log (2 * x) +
          (2 / Real.pi) * M_G * (x ^ σ₁ * Real.log (1 + x / σ₁) + Real.exp 1) := hmain
    _ ≤ C₁ * (N : ℝ) ^ σ₁ * X ^ ε + C₂ * (N : ℝ) ^ σ₁ * X ^ ε := add_le_add hterm1 hterm2
    _ = (C₁ + C₂) * (N : ℝ) ^ σ₁ * X ^ ε := by ring
    _ ≤ C * (N : ℝ) ^ σ₁ * X ^ ε := by
        have : C₁ + C₂ ≤ C := by dsimp [C]; linarith
        gcongr

/-- **Interval Character Sum under `QRH σ₀` (Major Arc Lemma 5.4)**:
For every `ε > 0`, there exists `C > 0` (depending only on `σ₀, ε`) such that for all `Q ≥ 1`,
all nontrivial `χ : DirichletCharacter ℂ Q` (`χ ≠ 1`), all `Δ : ℝ`, and all `1 ≤ N₀ < N₀' ≤ 2 * N₀`:
`‖∑ n ∈ Finset.Ioc N₀ N₀', χ n * n ^ (I * Δ)‖ ≤ C * N₀ ^ ((1 + σ₀) / 2) * (Q * (N₀ + |Δ| + 3)) ^ ε`. -/
theorem qrh_char_sum_interval {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 →
      ∀ (Δ : ℝ) (N₀ N₀' : ℕ), 1 ≤ N₀ → N₀ < N₀' → N₀' ≤ 2 * N₀ →
        ‖∑ n ∈ Finset.Ioc N₀ N₀', χ n * (n : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
          C * (N₀ : ℝ) ^ ((1 + σ₀) / 2) * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := qrh_char_sum_upto hQRH hε
  refine ⟨(1 + 2 * (2 : ℝ) ^ ε) * C₀, by positivity, fun Q _ χ hχ Δ N₀ N₀' hN₀ hlt hle => ?_⟩
  let a : ℕ → ℂ := fun n => χ n * (n : ℂ) ^ (Complex.I * (Δ : ℂ))
  have hsplit : ∑ n ∈ Finset.Ioc N₀ N₀', a n =
      (∑ n ∈ Finset.Icc 1 N₀', a n) - ∑ n ∈ Finset.Icc 1 N₀, a n := by
    have hunion : Finset.Icc 1 N₀' = Finset.Icc 1 N₀ ∪ Finset.Ioc N₀ N₀' := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Ioc N₀ N₀') := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsplit]
  have h1 := hC₀ Q χ hχ Δ N₀' (by omega)
  have h2 := hC₀ Q χ hχ Δ N₀ hN₀
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hN₀'_le : (N₀' : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hle
  have hpow : (N₀' : ℝ) ^ σ₁ ≤ 2 * (N₀ : ℝ) ^ σ₁ := by
    calc (N₀' : ℝ) ^ σ₁ ≤ (2 * (N₀ : ℝ)) ^ σ₁ :=
          Real.rpow_le_rpow (by positivity) hN₀'_le hσ₁_pos.le
      _ = (2 : ℝ) ^ σ₁ * (N₀ : ℝ) ^ σ₁ := Real.mul_rpow (by norm_num) hN₀_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (N₀ : ℝ) ^ σ₁ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁_lt.le) (by positivity)
      _ = 2 * (N₀ : ℝ) ^ σ₁ := by rw [Real.rpow_one]
  have harg : ((Q : ℝ) * ((N₀' : ℝ) + |Δ| + 3)) ^ ε ≤
      (2 : ℝ) ^ ε * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε := by
    have hle' : (Q : ℝ) * ((N₀' : ℝ) + |Δ| + 3) ≤ 2 * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) := by
      have : (N₀' : ℝ) + |Δ| + 3 ≤ 2 * ((N₀ : ℝ) + |Δ| + 3) := by linarith [abs_nonneg Δ]
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      nlinarith
    calc ((Q : ℝ) * ((N₀' : ℝ) + |Δ| + 3)) ^ ε
        ≤ (2 * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3))) ^ ε :=
          Real.rpow_le_rpow (by positivity) hle' hε.le
      _ = (2 : ℝ) ^ ε * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε :=
          Real.mul_rpow (by norm_num) (by positivity)
  have h1' : ‖∑ n ∈ Finset.Icc 1 N₀', a n‖ ≤
      (2 * (2 : ℝ) ^ ε) * C₀ * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε := by
    calc ‖∑ n ∈ Finset.Icc 1 N₀', a n‖
        ≤ C₀ * (N₀' : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀' : ℝ) + |Δ| + 3)) ^ ε := h1
      _ ≤ C₀ * (2 * (N₀ : ℝ) ^ σ₁) * ((2 : ℝ) ^ ε * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε) := by
          gcongr
      _ = (2 * (2 : ℝ) ^ ε) * C₀ * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε := by
          ring
  calc ‖(∑ n ∈ Finset.Icc 1 N₀', a n) - ∑ n ∈ Finset.Icc 1 N₀, a n‖
      ≤ ‖∑ n ∈ Finset.Icc 1 N₀', a n‖ + ‖∑ n ∈ Finset.Icc 1 N₀, a n‖ := norm_sub_le _ _
    _ ≤ (2 * (2 : ℝ) ^ ε) * C₀ * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε +
          C₀ * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε := add_le_add h1' h2
    _ = (1 + 2 * (2 : ℝ) ^ ε) * C₀ * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε := by
        ring

end CharacterSums

/-! ## Section 3: Pure Möbius Twisted Sum under QRH (Major Arc Lemma 5.5 & Type I) -/

section MoebiusTwistedSum

/-- For `1 < s.re`, the Dirichlet series of `μ(k) * χ(k) * k ^ (I * τ)` equals
`(DirichletCharacter.LFunction χ (s - I * τ))⁻¹`. -/
theorem LSeries_moebius_char {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k *
        (k : ℂ) ^ (Complex.I * (τ : ℂ))) s =
      (DirichletCharacter.LFunction χ (s - Complex.I * (τ : ℂ)))⁻¹ := by
  set w : ℂ := s - Complex.I * (τ : ℂ)
  have hw_re : 1 < w.re := by simpa [w] using hs
  have hshift : LSeries (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k *
      (k : ℂ) ^ (Complex.I * (τ : ℂ))) s = LSeries (fun k => χ k * (μ k : ℂ)) w := by
    unfold LSeries
    refine tsum_congr fun k => ?_
    rcases k with _ | m
    · simp [LSeries.term]
    · set n : ℕ := m + 1
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [LSeries.term_of_ne_zero (show n ≠ 0 by omega), w]
      rw [Complex.cpow_sub _ _ hn_ne]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)]
  rw [hshift, DirichletCharacter.LFunction_eq_LSeries χ hw_re]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hw_re
  have hne : LSeries (fun k => χ k) w ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hw_re
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  exact hmul

/-- Holomorphic continuation of `(DirichletCharacter.LFunction χ z)⁻¹` to `{z : ℂ | σ₀ < z.re}`
(removing the zero of `1 / ζ(z)` at `z = 1` when `χ = 1`). -/
noncomputable def invLFunction {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ) : ℂ :=
  if χ = 1 then
    Function.update (fun w : ℂ => (riemannZeta w)⁻¹) 1 0 z *
      (∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-z)))⁻¹
  else
    (DirichletCharacter.LFunction χ z)⁻¹

/-- Helper: for the principal character `χ = 1` mod `Q`, `χ.primitiveCharacter = 1` and
`χ.primitiveCharacter p = 1` for all `p : ℕ`, and `LFunction χ.primitiveCharacter = riemannZeta`. -/
private lemma primitiveCharacter_of_eq_one {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q}
    (hχ : χ = 1) :
    DirichletCharacter.LFunction χ.primitiveCharacter = riemannZeta ∧
      (∀ p : ℕ, χ.primitiveCharacter p = 1) := by
  subst hχ
  have hq1 : (1 : DirichletCharacter ℂ Q).conductor = 1 := DirichletCharacter.conductor_one
  have hL : ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m), m = 1 →
      DirichletCharacter.LFunction ψ = riemannZeta ∧ (∀ p : ℕ, ψ p = 1) := by
    intro m _ ψ hm
    subst hm
    refine ⟨DirichletCharacter.LFunction_modOne_eq, fun p => ?_⟩
    have h1 : (p : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
    rw [h1, map_one]
  exact hL (1 : DirichletCharacter ℂ Q).conductor (1 : DirichletCharacter ℂ Q).primitiveCharacter hq1

/-- Away from `(χ = 1 ∧ z = 1)`, `invLFunction χ z = (DirichletCharacter.LFunction χ z)⁻¹`. -/
lemma invLFunction_eq_inv {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {z : ℂ}
    (h : χ ≠ 1 ∨ z ≠ 1) :
    invLFunction χ z = (DirichletCharacter.LFunction χ z)⁻¹ := by
  unfold invLFunction
  by_cases hχ : χ = 1
  · simp only [hχ, ↓reduceIte]
    have hz1 : z ≠ 1 := h.resolve_left (not_not.mpr hχ)
    rw [Function.update_of_ne hz1]
    have hfac := LFunction_eq_primitive_mul_euler χ (Or.inr hz1)
    obtain ⟨hL_eq, hp_eq⟩ := primitiveCharacter_of_eq_one hχ
    rw [hL_eq] at hfac
    have hprod_eq : ∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) =
        ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-z)) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [hp_eq p, one_mul]
    rw [hprod_eq] at hfac
    rw [hχ] at hfac
    rw [hfac, mul_inv]
  · simp [hχ]

/-- Under `QRH σ₀`, `invLFunction χ` is differentiable on `{z : ℂ | σ₀ < z.re}`. -/
lemma differentiableOn_invLFunction {σ₀ : ℝ} (hQRH : QRH σ₀)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    DifferentiableOn ℂ (invLFunction χ) {z : ℂ | σ₀ < z.re} := by
  have hσ₀_pos : 0 < σ₀ := by linarith [hQRH.1]
  unfold invLFunction
  by_cases hχ : χ = 1
  · simp only [hχ, ↓reduceIte]
    have h1 : DifferentiableOn ℂ (Function.update (fun w : ℂ => (riemannZeta w)⁻¹) 1 0)
        {z : ℂ | σ₀ < z.re} :=
      (analyticOnNhd_inv_riemannZeta_update hQRH).differentiableOn
    have h2 : DifferentiableOn ℂ
        (fun z : ℂ => ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-z))) {z : ℂ | σ₀ < z.re} := by
      intro z _
      refine (DifferentiableAt.fun_finsetProd fun p hp => ?_).differentiableWithinAt
      have hp_ne : ((p : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp_ne))
    have h2_ne : ∀ z ∈ {z : ℂ | σ₀ < z.re},
        ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-z)) ≠ 0 := by
      intro z hz
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hne := imprimitive_euler_factor_ne_zero (1 : DirichletCharacter ℂ Q) hσ₀_pos hz.le hp
      obtain ⟨_, hp_eq⟩ := primitiveCharacter_of_eq_one (Q := Q) (χ := 1) rfl
      rwa [hp_eq p, one_mul] at hne
    exact h1.mul (h2.inv h2_ne)
  · simp only [hχ, ↓reduceIte]
    exact (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.inv fun z hz =>
      hQRH.LFunction_ne_zero χ hz (fun h1 => absurd h1 hχ)

/-- Uniform Littlewood bound on `invLFunction χ` throughout `{w : ℂ | (1 + σ₀) / 2 ≤ w.re}`
for ALL characters `χ` (principal or non-principal) with NO pole exclusion needed. -/
theorem qrh_invLFunction_bound {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (w : ℂ),
      (1 + σ₀) / 2 ≤ w.re →
      ‖invLFunction χ w‖ ≤ C * ((Q : ℝ) * (|w.im| + 3)) ^ ε := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  obtain ⟨C_L, hC_L_pos, hC_L⟩ := qrh_littlewood_bounds hQRH hε
  obtain ⟨C_K, hC_K_pos, hC_K⟩ := qrh_inv_riemannZeta_compact_bound hQRH
  obtain ⟨C_E, hC_E_pos, hC_E⟩ := imprimitive_euler_factor_bound hσ₁_pos hε
  set C : ℝ := max (max C_L 4) (C_K * C_E)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) ((le_max_right C_L 4).trans (le_max_left _ _))
  refine ⟨C, hC_pos, fun Q _ χ w hw => ?_⟩
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hX_ge3 : (3 : ℝ) ≤ (Q : ℝ) * (|w.im| + 3) := by nlinarith [abs_nonneg w.im]
  have hXε_ge1 : (1 : ℝ) ≤ ((Q : ℝ) * (|w.im| + 3)) ^ ε :=
    Real.one_le_rpow (by linarith) hε.le
  by_cases hcase : χ = 1 → 3 ≤ |w.im|
  · have hcond : χ ≠ 1 ∨ w ≠ 1 := by
      by_cases hχ : χ = 1
      · refine Or.inr fun h1 => ?_
        have := hcase hχ; subst h1; simp at this; linarith
      · exact Or.inl hχ
    rw [invLFunction_eq_inv χ hcond]
    have h1 := (hC_L Q χ w hw hcase).2
    have hC_ge : C_L ≤ C := (le_max_left C_L 4).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity))
  · push Not at hcase
    obtain ⟨hχ1, him_lt⟩ := hcase
    by_cases hw2 : 2 ≤ w.re
    · have hw_ne1 : w ≠ 1 := fun h1 => by subst h1; simp at hw2
      rw [invLFunction_eq_inv χ (Or.inr hw_ne1)]
      have h4 := norm_inv_LFunction_le_four χ (s := w) (by linarith)
      have hC_ge : (4 : ℝ) ≤ C := (le_max_right C_L 4).trans (le_max_left _ _)
      calc ‖(DirichletCharacter.LFunction χ w)⁻¹‖ ≤ 4 := h4
        _ ≤ C := hC_ge
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * ((Q : ℝ) * (|w.im| + 3)) ^ ε := mul_le_mul_of_nonneg_left hXε_ge1 hC_pos.le
    · push Not at hw2
      unfold invLFunction
      simp only [hχ1, ↓reduceIte, norm_mul]
      have hfac1 : ‖Function.update (fun u : ℂ => (riemannZeta u)⁻¹) 1 0 w‖ ≤ C_K := by
        by_cases hw1 : w = 1
        · subst hw1; simp [hC_K_pos.le]
        · rw [Function.update_of_ne hw1]
          exact hC_K w hw hw2.le him_lt.le
      have hfac2 : ‖(∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-w)))⁻¹‖ ≤ C_E * (Q : ℝ) ^ ε := by
        have hE := (hC_E Q 1 w hw).2.1
        obtain ⟨_, hp_eq⟩ := primitiveCharacter_of_eq_one (Q := Q) (χ := 1) rfl
        have hpeq : (∏ p ∈ Q.primeFactors,
            (1 - (1 : DirichletCharacter ℂ Q).primitiveCharacter p * (p : ℂ) ^ (-w))) =
            ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-w)) := by
          refine Finset.prod_congr rfl fun p _ => by rw [hp_eq p, one_mul]
        rwa [hpeq] at hE
      have hQ_le_X : (Q : ℝ) ^ ε ≤ ((Q : ℝ) * (|w.im| + 3)) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg w.im]) hε.le
      have hC_ge : C_K * C_E ≤ C := le_max_right _ _
      calc ‖Function.update (fun u : ℂ => (riemannZeta u)⁻¹) 1 0 w‖ *
            ‖(∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-w)))⁻¹‖
          ≤ C_K * (C_E * (Q : ℝ) ^ ε) := mul_le_mul hfac1 hfac2 (norm_nonneg _) hC_K_pos.le
        _ ≤ C_K * (C_E * ((Q : ℝ) * (|w.im| + 3)) ^ ε) := by gcongr
        _ = (C_K * C_E) * ((Q : ℝ) * (|w.im| + 3)) ^ ε := by ring
        _ ≤ C * ((Q : ℝ) * (|w.im| + 3)) ^ ε := by gcongr

/-- **Pure Möbius Twisted Sum under `QRH σ₀` (Major Arc Lemma 5.5 & Type I)**:
For every `ε > 0`, there exists `C > 0` (depending only on `σ₀, ε`) such that for ALL `Q ≥ 1`,
ALL `χ : DirichletCharacter ℂ Q` (principal OR non-principal), ALL `τ : ℝ`, and ALL `x ≥ 2`:
`‖∑ k ∈ Icc 1 ⌊x⌋₊, μ(k) * χ(k) * k ^ (I * τ)‖ ≤ C * x ^ ((1 + σ₀) / 2) * (Q * (x + |τ| + 3)) ^ ε`. -/
theorem qrh_moebius_twisted_sum {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ : ℝ) (x : ℝ),
      2 ≤ x →
      ‖∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
        C * x ^ ((1 + σ₀) / 2) * ((Q : ℝ) * (x + |τ| + 3)) ^ ε := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := hQRH.1
  have hσ₀_hi : σ₀ < 1 := hQRH.2.1
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C_I, hC_I_pos, hC_I⟩ := qrh_invLFunction_bound hQRH hε2
  set C₁ : ℝ := 16 * Real.exp 1 * (2 / ε) * (2 : ℝ) ^ (ε / 2)
  set C₂ : ℝ := (2 / Real.pi) * C_I * (2 : ℝ) ^ (ε / 2) *
    (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2) + Real.exp 1)
  set C : ℝ := C₁ + C₂ + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C₁ := by positivity
    have h2 : 0 ≤ C₂ := by positivity
    linarith
  refine ⟨C, hC_pos, fun Q _ χ τ x hx2 => ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx2
  have hN1 : 1 ≤ N := by omega
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  set x₀ : ℝ := (N : ℝ) + 1 / 2
  set X : ℝ := (Q : ℝ) * (x + |τ| + 3)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hx_pos : 0 < x := by linarith
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀_le : x₀ ≤ 2 * x := by dsimp [x₀]; linarith
  have hX_ge5 : (5 : ℝ) ≤ X := by dsimp [X]; nlinarith [abs_nonneg τ]
  have hX_pos : 0 < X := by linarith
  have hxσ₁_ge1 : (1 : ℝ) ≤ x ^ σ₁ := Real.one_le_rpow (by linarith) hσ₁_pos.le
  have hx₀σ₁_le : x₀ ^ σ₁ ≤ 2 * x ^ σ₁ := by
    calc x₀ ^ σ₁ ≤ (2 * x) ^ σ₁ := Real.rpow_le_rpow hx₀_pos.le hx₀_le hσ₁_pos.le
      _ = (2 : ℝ) ^ σ₁ * x ^ σ₁ := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * x ^ σ₁ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁_lt.le) (by positivity)
      _ = 2 * x ^ σ₁ := by rw [Real.rpow_one]
  let a : ℕ → ℂ := fun k =>
    ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))
  let G : ℂ → ℂ := fun s => invLFunction χ (s - Complex.I * (τ : ℂ))
  have ha_le : ∀ k : ℕ, 1 ≤ k → ‖a k‖ ≤ 1 := by
    intro k hk
    dsimp [a]
    rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (Complex.I * (τ : ℂ)).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    have hμ : (|(ArithmeticFunction.moebius k : ℤ)| : ℝ) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    calc (|(ArithmeticFunction.moebius k : ℤ)| : ℝ) * ‖χ k‖
        ≤ 1 * 1 := mul_le_mul hμ (χ.norm_le_one k) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hG_eq : ∀ s : ℂ, 1 < s.re →
      (∑' k : ℕ, if 1 ≤ k then a k / (k : ℂ) ^ s else 0) = G s := by
    intro s hs
    have hL : (∑' k : ℕ, if 1 ≤ k then a k / (k : ℂ) ^ s else 0) = LSeries a s := by
      unfold LSeries
      refine tsum_congr fun k => ?_
      rcases k with _ | m
      · simp [LSeries.term]
      · simp [LSeries.term_of_ne_zero]
    rw [hL, LSeries_moebius_char χ τ hs]
    dsimp [G]
    have hw_ne1 : s - Complex.I * (τ : ℂ) ≠ 1 := fun h1 => by
      have := congr_arg Complex.re h1; simp at this; linarith
    exact (invLFunction_eq_inv χ (Or.inr hw_ne1)).symm
  have hG_diff : DifferentiableOn ℂ G
      (Set.Icc σ₁ (1 + 1 / Real.log (2 * x₀)) ×ℂ Set.Icc (-x₀) x₀) := by
    refine (differentiableOn_invLFunction hQRH χ).comp
      (differentiable_id.sub_const _).differentiableOn fun s hs => ?_
    have hσ₀_lt_σ₁ : σ₀ < σ₁ := by dsimp [σ₁]; linarith
    change σ₀ < (s - Complex.I * (τ : ℂ)).re
    have := hs.1.1
    simp only [sub_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      sub_zero]
    linarith
  set M_G : ℝ := C_I * (2 * X) ^ (ε / 2)
  have hM_G_nn : 0 ≤ M_G := by positivity
  have hG_bound : ∀ s ∈ Set.Icc σ₁ (1 + 1 / Real.log (2 * x₀)) ×ℂ Set.Icc (-x₀) x₀,
      ‖G s‖ ≤ M_G := by
    intro s hs
    have hs_re : σ₁ ≤ (s - Complex.I * (τ : ℂ)).re := by simpa using hs.1.1
    have hbd := hC_I Q χ (s - Complex.I * (τ : ℂ)) hs_re
    refine hbd.trans ?_
    dsimp [M_G]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hε2.le) hC_I_pos.le
    have him : |(s - Complex.I * (τ : ℂ)).im| + 3 ≤ 2 * (x + |τ| + 3) := by
      have him_eq : (s - Complex.I * (τ : ℂ)).im = s.im - τ := by simp
      rw [him_eq]
      have hs_im : |s.im| ≤ x₀ := abs_le.mpr hs.2
      have htri : |s.im - τ| ≤ |s.im| + |τ| := abs_sub _ _
      dsimp [x₀] at hs_im
      linarith [abs_nonneg τ]
    calc (Q : ℝ) * (|(s - Complex.I * (τ : ℂ)).im| + 3)
        ≤ (Q : ℝ) * (2 * (x + |τ| + 3)) := mul_le_mul_of_nonneg_left him (by positivity)
      _ = 2 * X := by dsimp [X]; ring
  have hmain := perron_contour_shift_holomorphic_bound ha_le hσ₁_pos hσ₁_lt hN1 hM_G_nn
    hG_eq hG_diff hG_bound
  dsimp only at hmain
  have hlog2x_le : Real.log (2 * x₀) ≤ (2 / ε) * (2 * X) ^ (ε / 2) := by
    have hle : 2 * x₀ ≤ 2 * X := by
      have h1 : 2 * x₀ ≤ 2 * (x + |τ| + 3) := by dsimp [x₀]; linarith [abs_nonneg τ]
      have h2 : 2 * (x + |τ| + 3) ≤ 2 * X := by dsimp [X]; nlinarith [abs_nonneg τ]
      linarith
    calc Real.log (2 * x₀) ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hle
      _ ≤ (1 / (ε / 2)) * (2 * X) ^ (ε / 2) := real_log_le_inv_mul_rpow (by linarith) hε2
      _ = (2 / ε) * (2 * X) ^ (ε / 2) := by ring
  have hlog1x_le : Real.log (1 + x₀ / σ₁) ≤ (2 / ε) * (3 * X) ^ (ε / 2) := by
    have hσ₁_ge : (3 / 4 : ℝ) ≤ σ₁ := by dsimp [σ₁]; linarith
    have hle : 1 + x₀ / σ₁ ≤ 3 * X := by
      have hdiv : x₀ / σ₁ ≤ x₀ / (3 / 4) := div_le_div_of_nonneg_left hx₀_pos.le (by norm_num) hσ₁_ge
      have h1 : 1 + x₀ / (3 / 4) ≤ 3 * (x + |τ| + 3) := by
        dsimp [x₀]; linarith [abs_nonneg τ]
      have h2 : 3 * (x + |τ| + 3) ≤ 3 * X := by dsimp [X]; nlinarith [abs_nonneg τ]
      linarith
    calc Real.log (1 + x₀ / σ₁) ≤ Real.log (3 * X) :=
          Real.log_le_log (by positivity) hle
      _ ≤ (1 / (ε / 2)) * (3 * X) ^ (ε / 2) := real_log_le_inv_mul_rpow (by linarith) hε2
      _ = (2 / ε) * (3 * X) ^ (ε / 2) := by ring
  have hXhalf_ge1 : (1 : ℝ) ≤ X ^ (ε / 2) := Real.one_le_rpow (by linarith) hε2.le
  have hXhalf_mul : X ^ (ε / 2) * X ^ (ε / 2) = X ^ ε := by
    rw [← Real.rpow_add hX_pos, add_halves]
  have hterm1 : 16 * Real.exp 1 * Real.log (2 * x₀) ≤ C₁ * x ^ σ₁ * X ^ ε := by
    have h2X : (2 * X) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * X ^ (ε / 2) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    calc 16 * Real.exp 1 * Real.log (2 * x₀)
        ≤ 16 * Real.exp 1 * ((2 / ε) * ((2 : ℝ) ^ (ε / 2) * X ^ (ε / 2))) := by
          rw [← h2X]; gcongr
      _ = C₁ * 1 * X ^ (ε / 2) := by dsimp [C₁]; ring
      _ ≤ C₁ * x ^ σ₁ * (X ^ (ε / 2) * X ^ (ε / 2)) := by
          have h1 : C₁ * 1 ≤ C₁ * x ^ σ₁ := mul_le_mul_of_nonneg_left hxσ₁_ge1 (by positivity)
          have h2 : X ^ (ε / 2) ≤ X ^ (ε / 2) * X ^ (ε / 2) :=
            le_mul_of_one_le_right (by positivity) hXhalf_ge1
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = C₁ * x ^ σ₁ * X ^ ε := by rw [hXhalf_mul]
  have hterm2 : (2 / Real.pi) * M_G * (x₀ ^ σ₁ * Real.log (1 + x₀ / σ₁) + Real.exp 1) ≤
      C₂ * x ^ σ₁ * X ^ ε := by
    have h2X : (2 * X) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * X ^ (ε / 2) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    have h3X : (3 * X) ^ (ε / 2) = (3 : ℝ) ^ (ε / 2) * X ^ (ε / 2) :=
      Real.mul_rpow (by norm_num) hX_pos.le
    have hinner : x₀ ^ σ₁ * Real.log (1 + x₀ / σ₁) + Real.exp 1 ≤
        (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2) + Real.exp 1) * x ^ σ₁ * X ^ (ε / 2) := by
      have ha' : x₀ ^ σ₁ * Real.log (1 + x₀ / σ₁) ≤
          (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2)) * x ^ σ₁ * X ^ (ε / 2) := by
        calc x₀ ^ σ₁ * Real.log (1 + x₀ / σ₁)
            ≤ (2 * x ^ σ₁) * ((2 / ε) * ((3 : ℝ) ^ (ε / 2) * X ^ (ε / 2))) := by
              rw [← h3X]
              exact mul_le_mul hx₀σ₁_le hlog1x_le (Real.log_nonneg (by
                have hnn : 0 ≤ x₀ / σ₁ := by positivity
                linarith)) (by positivity)
          _ = (2 * (2 / ε) * (3 : ℝ) ^ (ε / 2)) * x ^ σ₁ * X ^ (ε / 2) := by ring
      have hb' : Real.exp 1 ≤ Real.exp 1 * x ^ σ₁ * X ^ (ε / 2) :=
        (le_mul_of_one_le_right (Real.exp_pos 1).le hxσ₁_ge1).trans
          (le_mul_of_one_le_right (by positivity) hXhalf_ge1)
      linarith
    calc (2 / Real.pi) * M_G * (x₀ ^ σ₁ * Real.log (1 + x₀ / σ₁) + Real.exp 1)
        ≤ (2 / Real.pi) * (C_I * ((2 : ℝ) ^ (ε / 2) * X ^ (ε / 2))) *
            ((2 * (2 / ε) * (3 : ℝ) ^ (ε / 2) + Real.exp 1) * x ^ σ₁ * X ^ (ε / 2)) := by
          dsimp [M_G]; rw [h2X]
          exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C₂ * x ^ σ₁ * (X ^ (ε / 2) * X ^ (ε / 2)) := by dsimp [C₂]; ring
      _ = C₂ * x ^ σ₁ * X ^ ε := by rw [hXhalf_mul]
  calc ‖∑ k ∈ Finset.Icc 1 N, a k‖
      ≤ 16 * Real.exp 1 * Real.log (2 * x₀) +
          (2 / Real.pi) * M_G * (x₀ ^ σ₁ * Real.log (1 + x₀ / σ₁) + Real.exp 1) := hmain
    _ ≤ C₁ * x ^ σ₁ * X ^ ε + C₂ * x ^ σ₁ * X ^ ε := add_le_add hterm1 hterm2
    _ = (C₁ + C₂) * x ^ σ₁ * X ^ ε := by ring
    _ ≤ C * x ^ σ₁ * X ^ ε := by
        have : C₁ + C₂ ≤ C := by dsimp [C]; linarith
        gcongr

end MoebiusTwistedSum

/-! ## Section 4: Unified Rough Möbius Convolution + Rankin Bounds -/

section RoughMoebiusSums

/-- Helper: `((a * k : ℕ) : ℂ) ^ s = (a : ℂ) ^ s * (k : ℂ) ^ s` for all `a, k : ℕ`. -/
private lemma natCast_mul_cpow (a k : ℕ) (s : ℂ) :
    ((a * k : ℕ) : ℂ) ^ s = (a : ℂ) ^ s * (k : ℂ) ^ s := by
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simpa [Nat.cast_mul] using Complex.mul_cpow_ofReal_nonneg ha hk s

/-- Generic divisor-smooth double-sum rearrangement:
`∑_{1 ≤ n ≤ N} ∑_{a ∣ n, P^+(a) ≤ z} G (a, n / a) = ∑_{a ≤ N, P^+(a) ≤ z, k ≤ N, a * k ≤ N} G (a, k)`. -/
private lemma sum_Icc_divisors_filter_smooth {N z : ℕ} (G : ℕ × ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors.filter (isSmooth z), G (a, n / a)) =
    ∑ p ∈ ((Finset.Icc 1 N).filter (isSmooth z) ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 * p.2 ≤ N), G p := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.2, x.1 / x.2)) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨hn1, hnN⟩, ⟨⟨ha_dvd, _⟩, ha_sm⟩⟩
    have ha_pos : 0 < x.2 := ha_sm.1
    have hdiv_pos : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
    have hmul_eq : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' ha_dvd
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨⟨ha_pos, le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN⟩, ha_sm⟩,
      ⟨hdiv_pos, le_trans (Nat.div_le_self x.1 x.2) hnN⟩⟩, by rw [hmul_eq]; exact hnN⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨⟨ha1, _⟩, ha_sm⟩, ⟨hk1, _⟩⟩, hmul_le⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.mul_pos ha1 hk1, hmul_le⟩,
      ⟨⟨dvd_mul_right p.1 p.2, (Nat.mul_pos ha1 hk1).ne'⟩, ha_sm⟩⟩
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hx
    exact Sigma.ext (Nat.mul_div_cancel' hx.2.1.1) (heq_of_eq rfl)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    exact Prod.ext rfl (Nat.mul_div_cancel_left p.2 hp.1.1.1.1)
  · intro _ _; rfl

/-- Exact convolution rearrangement for twisted rough Möbius sums up to `x`:
`∑_{n ≤ x} μ(n) R_z(n) χ(n) n^(I τ) = ∑_{a ≤ x, P^+(a) ≤ z} χ(a) a^(I τ) ∑_{k ≤ x / a} μ(k) χ(k) k^(I τ)`. -/
private lemma sum_rough_moebius_twisted_eq {Q : ℕ} (χ : DirichletCharacter ℂ Q) (τ : ℝ)
    (z : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let N : ℕ := ⌊x⌋₊
    ∑ n ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) * χ n *
        (n : ℂ) ^ (Complex.I * (τ : ℂ)) =
    ∑ a ∈ (Finset.Icc 1 N).filter (isSmooth z),
      χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
        ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
          ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  intro N
  let P : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N).filter (isSmooth z) ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
  let F : ℕ × ℕ → ℂ := fun p =>
    χ p.1 * (p.1 : ℂ) ^ (Complex.I * (τ : ℂ)) *
      (((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * χ p.2 * (p.2 : ℂ) ^ (Complex.I * (τ : ℂ)))
  have hRHS :
      (∑ a ∈ (Finset.Icc 1 N).filter (isSmooth z),
        χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ p ∈ P, F p := by
    dsimp only [P]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hk1, hkf⟩
      have hkx : (k : ℝ) ≤ x / (a : ℝ) := (Nat.le_floor_iff (div_nonneg hx ha_pos.le)).mp hkf
      have hak_real : ((a * k : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_mul]
        exact (le_div_iff₀' ha_pos).mp hkx
      have hak_le : a * k ≤ N := Nat.le_floor hak_real
      have hk_le : k ≤ N := le_trans (Nat.le_mul_of_pos_left k (by omega)) hak_le
      exact ⟨⟨hk1, hk_le⟩, hak_le⟩
    · rintro ⟨⟨hk1, _⟩, hak_le⟩
      refine ⟨hk1, Nat.le_floor ?_⟩
      rw [le_div_iff₀' ha_pos]
      have hak_real : ((a * k : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast hak_le : ((a * k : ℕ) : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx)
      simpa [Nat.cast_mul] using hak_real
  have hLHS :
      (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) * χ n *
          (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
      ∑ p ∈ P, F p := by
    have hstep1 :
        (∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) * χ n *
            (n : ℂ) ^ (Complex.I * (τ : ℂ))) =
        ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ n.divisors.filter (isSmooth z), F (a, n / a) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hconvR := moebius_mul_rough_eq_conv (z := z) hn_pos
      have hconvC :
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) =
            ∑ a ∈ n.divisors.filter (isSmooth z),
              ((ArithmeticFunction.moebius (n / a) : ℤ) : ℂ) := by
        have h := congr_arg Complex.ofReal hconvR
        simpa [Complex.ofReal_sum] using h
      rw [hconvC, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_dvd : a ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      have hmul_eq : a * (n / a) = n := Nat.mul_div_cancel' ha_dvd
      have hχ_mul : χ n = χ a * χ (n / a) := by
        conv_lhs => rw [← hmul_eq]
        rw [Nat.cast_mul, map_mul]
      have hcpow_mul : (n : ℂ) ^ (Complex.I * (τ : ℂ)) =
          (a : ℂ) ^ (Complex.I * (τ : ℂ)) * ((n / a : ℕ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
        conv_lhs => rw [← hmul_eq]
        exact natCast_mul_cpow a (n / a) (Complex.I * (τ : ℂ))
      dsimp [F]
      rw [hχ_mul, hcpow_mul]
      ring
    rw [hstep1]
    exact sum_Icc_divisors_filter_smooth F
  rw [hLHS, hRHS]

/-- Unified prefix twisted rough Möbius sum bound under `QRH σ₀`:
for every `ε > 0`, there exists `C > 0` (depending only on `σ₀, ε`) such that for all
`Q ≥ 1`, `χ : DirichletCharacter ℂ Q`, `τ : ℝ`, `z ≥ 3`, and `x ≥ 2`:
`‖∑_{1 ≤ n ≤ x} μ(n) R_z(n) χ(n) n^(I τ)‖ ≤ C * x * ((log (2z))^3 exp(-log x / (4 log z)) + log (2z) * x^(-(3/4)(1 - σ₁)) * (Q * (x + |τ| + 3))^ε)`. -/
theorem qrh_rough_moebius_twisted_sum_upto {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ : ℝ) (z : ℕ) (x : ℝ),
      3 ≤ z → 2 ≤ x →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) * χ n *
          (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
        C * x *
          ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
              ((Q : ℝ) * (x + |τ| + 3)) ^ ε) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  obtain ⟨C_μ, hC_μ_pos, hC_μ⟩ := qrh_moebius_twisted_sum hQRH hε
  set C : ℝ := max 10000 (4 * C_μ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun Q _ χ τ z x hz hx => ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hx_pos : 0 < x := by linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  rw [sum_rough_moebius_twisted_eq χ τ z hx_pos.le]
  set Y : ℝ := x ^ (1 / 4 : ℝ)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hx_pos _
  -- Split smooth `a ≤ N` into `a ≤ Y` (head) and `a > Y` (tail).
  let S := (Finset.Icc 1 N).filter (isSmooth z)
  let S_hi := S.filter (fun a : ℕ => Y < (a : ℝ))
  let S_lo := S.filter (fun a : ℕ => ¬ Y < (a : ℝ))
  have hsplit : ∑ a ∈ S,
        χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ)) =
      (∑ a ∈ S_hi,
        χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))) +
      (∑ a ∈ S_lo,
        χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun a : ℕ => Y < (a : ℝ)) _).symm
  rw [hsplit]
  have hcoeff_le : ∀ a : ℕ, 1 ≤ a → ‖χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ 1 := by
    intro a ha
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (Complex.I * (τ : ℂ)).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact χ.norm_le_one a
  -- Tail bound (`a > Y`) via Rankin's trick (`rankin_smooth_tail`).
  have hhi_le :
      ‖∑ a ∈ S_hi,
        χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      10000 * x * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) := by
    have hpt : ∀ a ∈ S_hi,
        ‖χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
        x * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      rw [norm_mul]
      have hinner :
          ‖∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
          x / (a : ℝ) := by
        calc ‖∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
              ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖
            ≤ ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
              ‖((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (by omega)]
              have hre : (Complex.I * (τ : ℂ)).re = 0 := by simp
              rw [hre, Real.rpow_zero, mul_one]
              have hμ : (|(ArithmeticFunction.moebius k : ℤ)| : ℝ) ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
              calc (|(ArithmeticFunction.moebius k : ℤ)| : ℝ) * ‖χ k‖
                  ≤ 1 * 1 := mul_le_mul hμ (χ.norm_le_one k) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
          _ = (⌊x / (a : ℝ)⌋₊ : ℝ) := by simp
          _ ≤ x / (a : ℝ) := Nat.floor_le (div_nonneg hx_pos.le ha_pos.le)
      calc ‖χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ))‖ *
            ‖∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
              ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖
          ≤ 1 * (x / (a : ℝ)) := mul_le_mul (hcoeff_le a ha1) hinner (norm_nonneg _) zero_le_one
        _ = x * ((1 : ℝ) / (a : ℝ)) := by ring
    have hShi_eq : S_hi = (Finset.Icc 1 N).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)) := by
      ext a; simp only [S_hi, S, Finset.mem_filter]; tauto
    have hlogY : -(Real.log Y) / Real.log (z : ℝ) = -(Real.log x) / (4 * Real.log (z : ℝ)) := by
      dsimp [Y]
      rw [Real.log_rpow hx_pos]
      ring
    calc ‖∑ a ∈ S_hi, _‖
        ≤ ∑ a ∈ S_hi, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S_hi, x * ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = x * ∑ a ∈ (Finset.Icc 1 N).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)),
            (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum, hShi_eq]
      _ ≤ x * (10000 * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log Y) / Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left (rankin_smooth_tail hz hY_pos) hx_pos.le
      _ = 10000 * x * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) := by
          rw [hlogY]; ring
  -- Head bound (`a ≤ Y`) via `qrh_moebius_twisted_sum` + `sum_smooth_inv_le` + Mertens.
  have hlo_le :
      ‖∑ a ∈ S_lo,
        χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
      4 * C_μ * x * Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
        ((Q : ℝ) * (x + |τ| + 3)) ^ ε := by
    have hpt : ∀ a ∈ S_lo,
        ‖χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
        (C_μ * x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((Q : ℝ) * (x + |τ| + 3)) ^ ε) *
          ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
      have ha_le_Y : (a : ℝ) ≤ Y := not_lt.mp (Finset.mem_filter.mp ha).2
      -- Key arithmetic check: for every integer `a ≥ 1` with `a ≤ x ^ (1/4)` and `x ≥ 2`, `2 ≤ x / a`.
      have hxa2 : 2 ≤ x / (a : ℝ) := by
        rcases eq_or_lt_of_le ha1 with rfl | ha2
        · simpa using hx
        · have ha2R : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
          have h2leY : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := ha2R.trans ha_le_Y
          have h16x : (16 : ℝ) ≤ x := by
            have h4 := pow_le_pow_left₀ (by norm_num) h2leY 4
            rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le] at h4
            norm_num at h4
            exact h4
          have hdiv_ge : x ^ (3 / 4 : ℝ) ≤ x / (a : ℝ) := by
            have h1 : x / Y ≤ x / (a : ℝ) := div_le_div_of_nonneg_left hx_pos.le ha_pos ha_le_Y
            have h2 : x / Y = x ^ (3 / 4 : ℝ) := by
              dsimp [Y]
              rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
              conv_lhs => arg 1; rw [← Real.rpow_one x]
              rw [← Real.rpow_add hx_pos]
              congr 1; norm_num
            linarith
          have h2le : (2 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
            have h1 : (16 : ℝ) ^ (3 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) h16x (by norm_num)
            have h16_val : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
            linarith
          linarith
      have hinner := hC_μ Q χ τ (x / (a : ℝ)) hxa2
      have hxa_le_x : x / (a : ℝ) ≤ x := div_le_self hx_pos.le (by exact_mod_cast ha1)
      have harg_le : ((Q : ℝ) * (x / (a : ℝ) + |τ| + 3)) ^ ε ≤ ((Q : ℝ) * (x + |τ| + 3)) ^ ε := by
        refine Real.rpow_le_rpow (by positivity) ?_ hε.le
        gcongr
      have hpow_le : (x / (a : ℝ)) ^ σ₁ ≤ x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((1 : ℝ) / (a : ℝ)) := by
        rw [Real.div_rpow hx_pos.le ha_pos.le]
        have ha_split : (a : ℝ) ^ σ₁ = (a : ℝ) * (a : ℝ) ^ (-(1 - σ₁)) := by
          conv_rhs => arg 1; rw [← Real.rpow_one (a : ℝ)]
          rw [← Real.rpow_add ha_pos]
          congr 1; ring
        have ha_rpow : (a : ℝ) ^ (1 - σ₁) ≤ x ^ ((1 / 4 : ℝ) * (1 - σ₁)) := by
          calc (a : ℝ) ^ (1 - σ₁) ≤ Y ^ (1 - σ₁) :=
                Real.rpow_le_rpow ha_pos.le ha_le_Y (by linarith)
            _ = x ^ ((1 / 4 : ℝ) * (1 - σ₁)) := by dsimp [Y]; rw [← Real.rpow_mul hx_pos.le]
        have hstep : x ^ σ₁ / (a : ℝ) ^ σ₁ = (x ^ σ₁ * (a : ℝ) ^ (1 - σ₁)) * ((1 : ℝ) / (a : ℝ)) := by
          rw [ha_split, Real.rpow_neg ha_pos.le]
          have h1 : (a : ℝ) ^ (1 - σ₁) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
          field_simp [ha_pos.ne', h1]
        rw [hstep]
        have hmul : x ^ σ₁ * (a : ℝ) ^ (1 - σ₁) ≤ x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) := by
          calc x ^ σ₁ * (a : ℝ) ^ (1 - σ₁)
              ≤ x ^ σ₁ * x ^ ((1 / 4 : ℝ) * (1 - σ₁)) :=
                mul_le_mul_of_nonneg_left ha_rpow (Real.rpow_nonneg hx_pos.le _)
            _ = x ^ (σ₁ + (1 / 4 : ℝ) * (1 - σ₁)) := (Real.rpow_add hx_pos _ _).symm
            _ = x ^ ((1 : ℝ) + -(3 / 4 : ℝ) * (1 - σ₁)) := by congr 1; ring
            _ = x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) := by rw [Real.rpow_add hx_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hmul (by positivity)
      rw [norm_mul]
      calc ‖χ a * (a : ℂ) ^ (Complex.I * (τ : ℂ))‖ *
            ‖∑ k ∈ Finset.Icc 1 ⌊x / (a : ℝ)⌋₊,
              ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ k * (k : ℂ) ^ (Complex.I * (τ : ℂ))‖
          ≤ 1 * (C_μ * (x / (a : ℝ)) ^ σ₁ * ((Q : ℝ) * (x / (a : ℝ) + |τ| + 3)) ^ ε) :=
            mul_le_mul (hcoeff_le a ha1) hinner (norm_nonneg _) zero_le_one
        _ = C_μ * (x / (a : ℝ)) ^ σ₁ * ((Q : ℝ) * (x / (a : ℝ) + |τ| + 3)) ^ ε := one_mul _
        _ ≤ C_μ * (x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((1 : ℝ) / (a : ℝ))) *
              ((Q : ℝ) * (x + |τ| + 3)) ^ ε := by gcongr
        _ = (C_μ * x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((Q : ℝ) * (x + |τ| + 3)) ^ ε) *
              ((1 : ℝ) / (a : ℝ)) := by ring
    have hsum_inv : ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) ≤ 4 * Real.log (2 * (z : ℝ)) := by
      calc ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
            sum_smooth_inv_le z N
        _ ≤ 4 * Real.log (2 * (z : ℝ)) := prod_one_sub_prime_inv_inv_le (by omega)
    calc ‖∑ a ∈ S_lo, _‖
        ≤ ∑ a ∈ S_lo, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ S_lo, (C_μ * x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((Q : ℝ) * (x + |τ| + 3)) ^ ε) *
            ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (C_μ * x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((Q : ℝ) * (x + |τ| + 3)) ^ ε) *
            ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_μ * x * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) * ((Q : ℝ) * (x + |τ| + 3)) ^ ε) *
            (4 * Real.log (2 * (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 4 * C_μ * x * Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * (x + |τ| + 3)) ^ ε := by ring
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  have hC1 : (10000 : ℝ) ≤ C := le_max_left _ _
  have hC2 : 4 * C_μ ≤ C := le_max_right _ _
  calc ‖(∑ a ∈ S_hi, _) + (∑ a ∈ S_lo, _)‖
      ≤ ‖∑ a ∈ S_hi, _‖ + ‖∑ a ∈ S_lo, _‖ := norm_add_le _ _
    _ ≤ 10000 * x * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) +
          4 * C_μ * x * Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * (x + |τ| + 3)) ^ ε := add_le_add hhi_le hlo_le
    _ ≤ C * x * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) +
          C * x * Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * (x + |τ| + 3)) ^ ε := by gcongr
    _ = C * x *
          ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
              ((Q : ℝ) * (x + |τ| + 3)) ^ ε) := by ring

/-- **Dyadic Twisted Rough Möbius Sum under `QRH σ₀`**:
For every `ε > 0`, there exists `C > 0` (depending only on `σ₀, ε`) such that for all
`Q ≥ 1`, `χ : DirichletCharacter ℂ Q`, `τ : ℝ`, `z ≥ 3`, and `2 ≤ M ≤ M' ≤ 2 * M`:
`‖∑ d ∈ Ioc M M', μ(d) R_z(d) χ(d) d^(I τ)‖ ≤ C * M * ((log (2z))^3 exp(-log M / (4 log z)) + log (2z) * M^(-(3/4)(1 - σ₁)) * (Q * (M + |τ| + 3))^ε)`. -/
theorem qrh_rough_moebius_twisted_sum {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ : ℝ) (z M M' : ℕ),
      3 ≤ z → 2 ≤ M → M ≤ M' → M' ≤ 2 * M →
      ‖∑ d ∈ Finset.Ioc M M',
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) * χ d *
          (d : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
        C * (M : ℝ) *
          ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
              ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := qrh_rough_moebius_twisted_sum_upto hQRH hε
  refine ⟨(1 + 2 * (2 : ℝ) ^ ε) * C₀, by positivity, fun Q _ χ τ z M M' hz hM hMM' hM'2M => ?_⟩
  let f : ℕ → ℂ := fun d =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) * χ d *
      (d : ℂ) ^ (Complex.I * (τ : ℂ))
  have hsplit : ∑ d ∈ Finset.Ioc M M', f d =
      (∑ d ∈ Finset.Icc 1 M', f d) - ∑ d ∈ Finset.Icc 1 M, f d := by
    have hunion : Finset.Icc 1 M' = Finset.Icc 1 M ∪ Finset.Ioc M M' := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M M') := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsplit]
  have h1 := hC₀ Q χ τ z (M' : ℝ) hz (by exact_mod_cast (show 2 ≤ M' by omega))
  have h2 := hC₀ Q χ τ z (M : ℝ) hz (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at h1 h2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_le_M' : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hMM'
  have hM'_le_2M : (M' : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hM'2M
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  have hexp_le : Real.exp (-(Real.log (M' : ℝ)) / (4 * Real.log (z : ℝ))) ≤
      Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact neg_le_neg (Real.log_le_log hM_pos hM_le_M')
  have hrpow_le : (M' : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) ≤ (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) :=
    Real.rpow_le_rpow_of_nonpos hM_pos hM_le_M' (by nlinarith)
  have harg_le : ((Q : ℝ) * ((M' : ℝ) + |τ| + 3)) ^ ε ≤
      (2 : ℝ) ^ ε * ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε := by
    have hle' : (Q : ℝ) * ((M' : ℝ) + |τ| + 3) ≤ 2 * ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) := by
      have : (M' : ℝ) + |τ| + 3 ≤ 2 * ((M : ℝ) + |τ| + 3) := by linarith [abs_nonneg τ]
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      nlinarith
    calc ((Q : ℝ) * ((M' : ℝ) + |τ| + 3)) ^ ε
        ≤ (2 * ((Q : ℝ) * ((M : ℝ) + |τ| + 3))) ^ ε :=
          Real.rpow_le_rpow (by positivity) hle' hε.le
      _ = (2 : ℝ) ^ ε * ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε :=
          Real.mul_rpow (by norm_num) (by positivity)
  have h2ε_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) hε.le
  have h1' : ‖∑ d ∈ Finset.Icc 1 M', f d‖ ≤
      (2 * (2 : ℝ) ^ ε) * C₀ * (M : ℝ) *
        ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by
    have hbr :
        (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M' : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M' : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * ((M' : ℝ) + |τ| + 3)) ^ ε ≤
        (2 : ℝ) ^ ε *
          ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
              ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by
      have ha : (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M' : ℝ)) / (4 * Real.log (z : ℝ))) ≤
          (2 : ℝ) ^ ε * ((Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ)))) := by
        have hstep := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hlog2z_nn 3)
        exact hstep.trans (le_mul_of_one_le_left (by positivity) h2ε_ge1)
      have hb : Real.log (2 * (z : ℝ)) * (M' : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * ((M' : ℝ) + |τ| + 3)) ^ ε ≤
          (2 : ℝ) ^ ε * (Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by
        calc Real.log (2 * (z : ℝ)) * (M' : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
              ((Q : ℝ) * ((M' : ℝ) + |τ| + 3)) ^ ε
            ≤ Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
              ((2 : ℝ) ^ ε * ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by gcongr
          _ = (2 : ℝ) ^ ε * (Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
              ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by ring
      linarith
    calc ‖∑ d ∈ Finset.Icc 1 M', f d‖
        ≤ C₀ * (M' : ℝ) *
            ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M' : ℝ)) / (4 * Real.log (z : ℝ))) +
              Real.log (2 * (z : ℝ)) * (M' : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
                ((Q : ℝ) * ((M' : ℝ) + |τ| + 3)) ^ ε) := h1
      _ ≤ C₀ * (2 * (M : ℝ)) *
            ((2 : ℝ) ^ ε *
              ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
                Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
                  ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε)) := by gcongr
      _ = (2 * (2 : ℝ) ^ ε) * C₀ * (M : ℝ) *
            ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
              Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
                ((Q : ℝ) * ((M : ℝ) + |τ| + 3)) ^ ε) := by ring
  calc ‖(∑ d ∈ Finset.Icc 1 M', f d) - ∑ d ∈ Finset.Icc 1 M, f d‖
      ≤ ‖∑ d ∈ Finset.Icc 1 M', f d‖ + ‖∑ d ∈ Finset.Icc 1 M, f d‖ := norm_sub_le _ _
    _ ≤ (2 * (2 : ℝ) ^ ε) * C₀ * (M : ℝ) * _ + C₀ * (M : ℝ) * _ := add_le_add h1' h2
    _ = (1 + 2 * (2 : ℝ) ^ ε) * C₀ * (M : ℝ) * _ := by ring

/-- **Untwisted Rough Möbius Prefix Sum under `QRH σ₀` (Type I `A_z(x)`)**:
For every `ε > 0`, there exists `C > 0` (depending only on `σ₀, ε`) such that for all `z ≥ 3`
and all `x ≥ 2`:
`|∑ n ∈ Icc 1 ⌊x⌋₊, μ(n) R_z(n)| ≤ C * x * ((log (2z))^3 exp(-log x / (4 log z)) + log (2z) * x^(-(3/4)(1 - σ₁)) * (x + 3)^ε)`. -/
theorem qrh_rough_moebius_sum_upto {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (z : ℕ) (x : ℝ), 3 ≤ z → 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * roughInd z n| ≤
        C * x *
          ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log x) / (4 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * x ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) * (x + 3) ^ ε) := by
  obtain ⟨C, hC_pos, hC⟩ := qrh_rough_moebius_twisted_sum_upto hQRH hε
  refine ⟨C, hC_pos, fun z x hz hx => ?_⟩
  have h := hC 1 (1 : DirichletCharacter ℂ 1) 0 z x hz hx
  have hlhs :
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) *
          (1 : DirichletCharacter ℂ 1) n * (n : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))‖ =
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * roughInd z n| := by
    have hsum :
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (roughInd z n : ℂ) *
            (1 : DirichletCharacter ℂ 1) n * (n : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) =
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * roughInd z n : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have h1 : (n : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
      simp [h1]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs] at h
  simpa using h

end RoughMoebiusSums

/-! ## Section 5: Prime Character Sums & Harmonic Window Sum under QRH -/

section PrimeSums

/-- On `1 < s.re`, the Dirichlet series of `Λ(n) * χ(n)` equals
`-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s`. -/
theorem LSeries_vonMangoldt_char {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, if 1 ≤ n then ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) / (n : ℂ) ^ s else 0) =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  have hL : (∑' n : ℕ, if 1 ≤ n then ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) / (n : ℂ) ^ s else 0) =
      LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases n with _ | k
    · simp [LSeries.term]
    · simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
      ring
  rw [hL]
  have htw := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have hcast : LSeries (fun n : ℕ => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
    refine LSeries_congr (fun {n} _ => ?_) s
    simp [Pi.mul_apply]
  rw [hcast, htw]
  have hderiv : deriv (LSeries fun n : ℕ => χ n) s = deriv (DirichletCharacter.LFunction χ) s := by
    refine Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ?_)
    exact ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
      fun z hz => (DirichletCharacter.LFunction_eq_LSeries χ hz).symm⟩
  rw [hderiv, ← DirichletCharacter.LFunction_eq_LSeries χ hs]

/-- Bound `∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) ≤ 1 + 1 / (σ - 1)` for `1 < σ`. -/
private lemma tsum_rpow_neg_ge_one_le {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) ∧
      (∑' n : ℕ, if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) ≤ 1 + 1 / (σ - 1) := by
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  have hsum : Summable (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) := by
    have h0 := (Real.summable_nat_rpow_inv (p := σ)).mpr hσ
    refine h0.congr fun n => ?_
    by_cases hn : 1 ≤ n
    · simp [hn, Real.rpow_neg]
    · have hn0 : n = 0 := by omega
      simp [hn0, Real.zero_rpow hσ0.ne']
  refine ⟨hsum, Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) fun K => ?_⟩
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 < 1 / (σ - 1) := one_div_pos.mpr (sub_pos.mpr hσ)
    linarith
  | succ m =>
    cases m with
    | zero =>
      simp
      linarith [inv_pos.mpr (sub_pos.mpr hσ)]
    | succ r =>
      have hsplit : ∑ n ∈ Finset.range (r + 2), (if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) =
          1 + ∑ k ∈ Finset.range r, ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, zero_add, le_refl, Nat.cast_one,
          Real.one_rpow]
        rw [add_comm]
        congr 1
      rw [hsplit]
      gcongr
      have hstep : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤
          ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) := by
        intro k
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
        have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ))
            (Set.uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
          refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
          rw [Set.uIcc_of_le hk_le] at ht
          linarith [ht.1]
        have hle_pt : ∀ t ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
            ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ t ^ (-σ) := by
          intro t ht
          have ht0 : 0 < t := hk1.trans_le ht.1
          exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
        have h1 : (∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 2 : ℕ) : ℝ) ^ (-σ)) ≤
            ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) :=
          intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
            hcont.intervalIntegrable hle_pt
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at h1
        exact h1
      have hsum_int : ∀ M : ℕ, ∑ k ∈ Finset.range M,
          ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) =
          ∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-σ) := by
        intro M
        induction M with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, iht, intervalIntegral.integral_add_adjacent_intervals]
          · refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
            rw [Set.uIcc_of_le (by norm_cast; omega : (1 : ℝ) ≤ (t + 1 : ℕ))] at hu
            simp only [id_eq]; linarith [hu.1]
          · refine (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl ?_).intervalIntegrable
            rw [Set.uIcc_of_le (by norm_cast; omega : ((t + 1 : ℕ) : ℝ) ≤ (t + 2 : ℕ))] at hu
            have : (0 : ℝ) < (t + 1 : ℕ) := by positivity
            simp only [id_eq]; linarith [hu.1]
      have hint_eval : (∫ t in (1 : ℝ)..((r + 1 : ℕ) : ℝ), t ^ (-σ)) ≤ 1 / (σ - 1) := by
        have hne : -σ ≠ -1 := by linarith
        have h0not : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((r + 1 : ℕ) : ℝ) := by
          rw [Set.uIcc_of_le (by norm_cast; omega : (1 : ℝ) ≤ (r + 1 : ℕ))]
          intro h0; linarith [h0.1]
        rw [integral_rpow (Or.inr ⟨hne, h0not⟩), Real.one_rpow]
        have hden : -σ + 1 = -(σ - 1) := by ring
        rw [hden, div_neg, sub_div, neg_sub]
        have hpos : 0 < ((r + 1 : ℕ) : ℝ) ^ (-(σ - 1)) / (σ - 1) :=
          div_pos (Real.rpow_pos_of_pos (by positivity) _) (sub_pos.mpr hσ)
        linarith
      calc ∑ k ∈ Finset.range r, ((k + 2 : ℕ) : ℝ) ^ (-σ)
          ≤ ∑ k ∈ Finset.range r, ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = ∫ t in (1 : ℝ)..((r + 1 : ℕ) : ℝ), t ^ (-σ) := hsum_int r
        _ ≤ 1 / (σ - 1) := hint_eval

/-- Bound `∑' n ≥ 1, (Real.log n) * n ^ (-σ) ≤ 6 / (σ - 1) ^ 2` for `1 < σ ≤ 2`. -/
private lemma tsum_log_mul_rpow_neg_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    Summable (fun n : ℕ => if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) ∧
      (∑' n : ℕ, if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) ≤ 6 / (σ - 1) ^ 2 := by
  set δ : ℝ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ' : 1 < 1 + δ := by linarith
  obtain ⟨hsum', hle'⟩ := tsum_rpow_neg_ge_one_le hσ'
  have hpt : ∀ n : ℕ,
      (if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) ≤
        (1 / δ) * (if 1 ≤ n then (n : ℝ) ^ (-(1 + δ)) else 0) := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog := real_log_le_inv_mul_rpow hn1 hδ
      calc Real.log (n : ℝ) * (n : ℝ) ^ (-σ)
          ≤ ((1 / δ) * (n : ℝ) ^ δ) * (n : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn_pos.le _)
        _ = (1 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (-σ)) := by ring
        _ = (1 / δ) * (n : ℝ) ^ (δ + (-σ)) := by rw [← Real.rpow_add hn_pos]
        _ = (1 / δ) * (n : ℝ) ^ (-(1 + δ)) := by congr 2; dsimp [δ]; ring
    · simp [hn]
  have hnn : ∀ n : ℕ, 0 ≤ (if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte]
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · simp [hn]
  have hsum : Summable (fun n : ℕ => if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) :=
    (hsum'.mul_left (1 / δ)).of_nonneg_of_le hnn hpt
  refine ⟨hsum, ?_⟩
  have htsum : (∑' n : ℕ, if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) ≤
      (1 / δ) * (1 + 1 / δ) := by
    calc (∑' n : ℕ, if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0)
        ≤ ∑' n : ℕ, (1 / δ) * (if 1 ≤ n then (n : ℝ) ^ (-(1 + δ)) else 0) :=
          hsum.tsum_le_tsum hpt (hsum'.mul_left _)
      _ = (1 / δ) * ∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-(1 + δ)) else 0) := tsum_mul_left
      _ ≤ (1 / δ) * (1 + 1 / ((1 + δ) - 1)) := mul_le_mul_of_nonneg_left hle' (by positivity)
      _ = (1 / δ) * (1 + 1 / δ) := by ring_nf
  have h1le : 1 ≤ 1 / (σ - 1) := by rw [le_div_iff₀ (sub_pos.mpr hσ1)]; linarith
  have hcalc : (1 / δ) * (1 + 1 / δ) ≤ 6 / (σ - 1) ^ 2 := by
    have hσm1 : 0 < σ - 1 := sub_pos.mpr hσ1
    have h1 : 1 / δ = 2 / (σ - 1) := by dsimp [δ]; field_simp [hσm1.ne']
    rw [h1]
    have h2 : 1 + 2 / (σ - 1) ≤ 3 / (σ - 1) := by
      have : (3 : ℝ) / (σ - 1) = 1 / (σ - 1) + 2 / (σ - 1) := by ring
      linarith
    calc (2 / (σ - 1)) * (1 + 2 / (σ - 1))
        ≤ (2 / (σ - 1)) * (3 / (σ - 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 6 / (σ - 1) ^ 2 := by rw [div_mul_div_comm, sq]; norm_num
  exact htsum.trans hcalc

/-- Helper: `∑ k ∈ Finset.range N, 1 / (k + 1 / 2) ≤ 2 + 2 * Real.log N` for `1 ≤ N`. -/
private lemma sum_inv_add_half_le' {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2)) ≤ 2 + 2 * Real.log (N : ℝ) := by
  cases N with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_div_one_div]
    have htail : (∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 2)) ≤
        2 * Real.log ((m + 1 : ℕ) : ℝ) := by
      have hterm : ∀ k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 2) ≤
          2 * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
        intro k
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        have hlog_ge : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
            Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
          rw [Real.log_div hk1.ne' hk2.ne'] at h1
          rw [Real.log_div hk2.ne' hk1.ne']
          linarith
        rw [Real.log_div hk2.ne' hk1.ne'] at hlog_ge
        have hfrac : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
          field_simp [hk2.ne']; push_cast; ring
        rw [hfrac] at hlog_ge
        have hcmp : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 2) ≤ 2 * (1 / ((k + 2 : ℕ) : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hk2]
          push_cast; linarith
        linarith
      calc ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 2)
          ≤ ∑ k ∈ Finset.range m,
              2 * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = 2 * ∑ k ∈ Finset.range m,
              (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by rw [Finset.mul_sum]
        _ = 2 * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ)) := by
            congr 1; exact Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) m
        _ = 2 * Real.log ((m + 1 : ℕ) : ℝ) := by simp
    linarith

/-- Helper: `1 / 2 < Real.log 2`. -/
private lemma half_lt_log_two' : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- **Truncated Perron formula for logarithmically bounded Dirichlet series** (`‖a n‖ ≤ log n`):
For `1 < σ ≤ 2`, `0 < T`, `1 ≤ N`, `x = (N : ℝ) + 1 / 2`, and
`F(s) := ∑' n, if 1 ≤ n then a n / n ^ s else 0`:
`‖(∑ n ∈ Icc 1 N, a n) - (1 / (2 * π)) * ∫ t in (-T)..T, F (σ + t * I) * x ^ (σ + t * I) / (σ + t * I)‖ ≤ 16 * (x ^ σ / T) * (1 / (σ - 1) ^ 2 + (Real.log (2 * x)) ^ 2)`. -/
private lemma truncated_perron_log_bounded {a : ℕ → ℂ} {σ T : ℝ} {N : ℕ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ Real.log (n : ℝ))
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) (hN : 1 ≤ N) :
    let x : ℝ := (N : ℝ) + 1 / 2
    let F : ℂ → ℂ := fun s => ∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ s else 0
    ‖(∑ n ∈ Finset.Icc 1 N, a n) -
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          F ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      16 * (x ^ σ / T) * (1 / (σ - 1) ^ 2 + (Real.log (2 * x)) ^ 2) := by
  intro x F
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx1 : (1 : ℝ) < x := by dsimp [x]; linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxσ_ge : x ≤ x ^ σ := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_le hx1.le hσ1.le
  have hlog2x_ge : (1 : ℝ) ≤ Real.log (2 * x) := by
    have h3 : (3 : ℝ) ≤ 2 * x := by dsimp [x]; linarith
    exact one_lt_log_three'.le.trans (Real.log_le_log (by norm_num) h3)
  have hlog2x_pos : 0 < Real.log (2 * x) := zero_lt_one.trans_le hlog2x_ge
  obtain ⟨hsum_log_rpow, htsum_log_rpow⟩ := tsum_log_mul_rpow_neg_le hσ1 hσ2
  -- Termwise integrand `g n t`.
  let g : ℕ → ℝ → ℂ := fun n t =>
    if 1 ≤ n then
      (a n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) *
        ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I)
    else 0
  have htsum_eq : ∀ t : ℝ,
      F ((σ : ℂ) + (t : ℂ) * Complex.I) *
        ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        ((σ : ℂ) + (t : ℂ) * Complex.I) = ∑' n : ℕ, g n t := by
    intro t
    dsimp [F, g]
    rw [← tsum_mul_right, ← tsum_div_const]
    congr 1; ext n; split_ifs <;> simp
  have hg_norm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖g n t‖ ≤ (x ^ σ / σ) * (if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) := by
    intro n t
    by_cases hn : 1 ≤ n
    · simp only [g, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_div, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.norm_natCast_cpow_of_pos (by omega)]
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [hre]
      have hnorm_s : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        simpa [abs_of_pos hσ0] using Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      calc ‖a n‖ / (n : ℝ) ^ σ * x ^ σ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ Real.log (n : ℝ) / (n : ℝ) ^ σ * x ^ σ / σ := by
            have h1 : ‖a n‖ / (n : ℝ) ^ σ * x ^ σ ≤ Real.log (n : ℝ) / (n : ℝ) ^ σ * x ^ σ := by
              gcongr; exact ha n hn
            exact div_le_div₀ (by positivity) h1 hσ0 hnorm_s
        _ = x ^ σ / σ * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
            rw [Real.rpow_neg hn_pos.le]; ring
    · simp [g, hn]
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Set.Ioc (-T) T) volume := by
    intro n
    by_cases hn : 1 ≤ n
    · have hcont : Continuous (g n) := by
        simp only [g, hn, ↓reduceIte]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hne_s : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by
          have := congr_arg Complex.re h0; simp at this; exact hσ0.ne' this
        have hcpow_n : ∀ t : ℝ, (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            Complex.exp ((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun t => by
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            Complex.ofReal_log hn_pos.le]
        have hcpow_x : ∀ t : ℝ, (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            Complex.exp ((Real.log x : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun t => by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
            Complex.ofReal_log hx0.le]
        simp_rw [hcpow_n, hcpow_x]
        refine ((continuous_const.div (by fun_prop) fun t => Complex.exp_ne_zero _).mul
          (by fun_prop)).div (by fun_prop) hne_s
      exact hcont.integrableOn_Ioc
    · simp only [g, hn, ↓reduceIte]; exact integrableOn_zero
  have hsum_int_norm : Summable fun n : ℕ => ∫ t in Set.Ioc (-T) T, ‖g n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsum_log_rpow.mul_left ((2 * T) * (x ^ σ / σ)))
    have hle : (∫ t in Set.Ioc (-T) T, ‖g n t‖) ≤
        ∫ _ in Set.Ioc (-T) T, (x ^ σ / σ) * (if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) :=
      integral_mono (hg_int n).norm (integrableOn_const (by simp)) (hg_norm_le n)
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ T - (-T)), smul_eq_mul] at hle
    have hlen : T - (-T) = 2 * T := by ring
    rw [hlen] at hle
    linarith
  -- Interchange `∫` and `∑'`.
  have hinterchange :
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          F ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, if 1 ≤ n then a n * perronIntegral (x / n) σ T else 0 := by
    simp_rw [htsum_eq]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      ← integral_tsum_of_summable_integral_norm hg_int hsum_int_norm, ← tsum_mul_left]
    congr 1; ext n
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte]
      rw [perronIntegral_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hterm_eq : ∀ t : ℝ,
          g n t = a n * (((x / n : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
        intro t
        simp only [g, hn, ↓reduceIte]
        have hdiv : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) /
              (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx0 hn_pos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
            ← Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            ← Complex.ofReal_log (div_pos hx0 hn_pos).le, ← Complex.ofReal_log hx0.le,
            ← Complex.ofReal_log hn_pos.le, Real.log_div hx0.ne' hn_pos.ne',
            Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        rw [hdiv]; ring
      simp_rw [hterm_eq]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      ring
    · simp [g, hn]
  have hfin_tsum : (∑ n ∈ Finset.Icc 1 N, a n) =
      ∑' n : ℕ, if 1 ≤ n ∧ n ≤ N then a n else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun n hn => by rw [Finset.mem_Icc] at hn; simp [hn]
    · intro n hn; rw [Finset.mem_Icc] at hn; simp [hn]
  let err : ℕ → ℂ := fun n =>
    if 1 ≤ n then a n * ((if n ≤ N then (1 : ℂ) else 0) - perronIntegral (x / n) σ T) else 0
  let bound : ℕ → ℝ := fun n =>
    if 1 ≤ n then Real.log (n : ℝ) * ((x / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
    else 0
  have herr_le : ∀ n : ℕ, ‖err n‖ ≤ bound n := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [err, bound, hn, ↓reduceIte, norm_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hratio_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      by_cases hnN : n ≤ N
      · simp only [hnN, ↓reduceIte]
        have hgt1 : 1 < x / (n : ℝ) := by
          rw [one_lt_div hn_pos]
          have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
          dsimp [x]; linarith
        rw [norm_sub_rev, abs_of_pos (Real.log_pos hgt1)]
        exact mul_le_mul (ha n hn) (truncated_perron_single_gt_one hgt1 hσ0 hT)
          (norm_nonneg _) hlog_nn
      · simp only [hnN, ↓reduceIte, zero_sub, norm_neg]
        have hlt1 : x / (n : ℝ) < 1 := by
          rw [div_lt_one hn_pos]
          have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ n by omega)
          dsimp [x]; linarith
        exact mul_le_mul (ha n hn) (truncated_perron_single_lt_one hratio_pos hlt1 hσ0 hT)
          (norm_nonneg _) hlog_nn
    · simp [err, bound, hn]
  let farBound : ℕ → ℝ := fun n =>
    if 1 ≤ n ∧ ((n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ)) then
      (1 / (Real.pi * T)) * (2 * x ^ σ * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)))
    else 0
  let nearL : ℕ → ℝ := fun n =>
    if 1 ≤ n ∧ n ≤ N ∧ x / 2 < (n : ℝ) then
      (Real.log (2 * x) / (Real.pi * T)) * (4 * x / (x - (n : ℝ)))
    else 0
  let nearR : ℕ → ℝ := fun n =>
    if N + 1 ≤ n ∧ n ≤ 2 * N then
      (Real.log (2 * x) / (Real.pi * T)) * (2 * x / ((n : ℝ) - x))
    else 0
  have hbound_le_split : ∀ n : ℕ, bound n ≤ farBound n + nearL n + nearR n := by
    intro n
    by_cases hn : 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hratio_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hfar0 : 0 ≤ farBound n := by
        dsimp [farBound]; split_ifs
        · exact mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (mul_nonneg hlog_nn (Real.rpow_nonneg hn_pos.le _)))
        · exact le_rfl
      have hnearL0 : 0 ≤ nearL n := by
        dsimp [nearL]; split_ifs with h
        · have : (n : ℝ) < x := by
            have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.1
            dsimp [x]; linarith
          have : 0 < x - (n : ℝ) := sub_pos.mpr this
          positivity
        · exact le_rfl
      have hnearR0 : 0 ≤ nearR n := by
        dsimp [nearR]; split_ifs with h
        · have : x < (n : ℝ) := by
            have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h.1
            dsimp [x]; linarith
          have : 0 < (n : ℝ) - x := sub_pos.mpr this
          positivity
        · exact le_rfl
      by_cases hfar : (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ)
      · have hlog_ge : (1 : ℝ) / 2 ≤ |Real.log (x / (n : ℝ))| := by
          rcases hfar with hle | hge
          · have h2 : (2 : ℝ) ≤ x / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; linarith
            exact (half_lt_log_two'.le.trans (Real.log_le_log (by norm_num) h2)).trans (le_abs_self _)
          · have h2 : (2 : ℝ) ≤ (n : ℝ) / x := by rw [le_div_iff₀ hx0]; linarith
            have hlog2 := half_lt_log_two'.le.trans (Real.log_le_log (by norm_num) h2)
            rw [Real.log_div hn_pos.ne' hx0.ne'] at hlog2
            rw [Real.log_div hx0.ne' hn_pos.ne']
            exact hlog2.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
        have hstep : bound n ≤ farBound n := by
          simp only [bound, farBound, hn, hfar, and_self, ↓reduceIte]
          rw [Real.div_rpow hx0.le hn_pos.le, Real.rpow_neg hn_pos.le]
          have h1 : x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|) ≤
              x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * (1 / 2)) := by gcongr
          calc Real.log (n : ℝ) * (x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
              ≤ Real.log (n : ℝ) * (x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * (1 / 2))) :=
                mul_le_mul_of_nonneg_left h1 hlog_nn
            _ = 1 / (Real.pi * T) * (2 * x ^ σ * (Real.log (n : ℝ) * ((n : ℝ) ^ σ)⁻¹)) := by
                field_simp [Real.pi_ne_zero, hT.ne']
        linarith
      · push Not at hfar
        have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
          Real.log_le_log hn_pos hfar.2.le
        have hle2N : n ≤ 2 * N := by
          have : (n : ℝ) < (2 * N + 1 : ℕ) := by
            have : (2 * x : ℝ) = (2 * N + 1 : ℕ) := by dsimp [x]; push_cast; ring
            linarith [hfar.2]
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
        by_cases hnN : n ≤ N
        · have hstep : bound n ≤ nearL n := by
            simp only [bound, nearL, hn, hnN, hfar.1, and_self, ↓reduceIte]
            have hnx : (n : ℝ) < x := by
              have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
              dsimp [x]; linarith
            have hpow4 : (x / (n : ℝ)) ^ σ ≤ 4 := by
              have hlt2 : x / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ hn_pos]; linarith [hfar.1]
              calc (x / (n : ℝ)) ^ σ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow hratio_pos.le hlt2 hσ0.le
                _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ2
                _ = 4 := by norm_num
            have hlog_ge : (x - (n : ℝ)) / x ≤ |Real.log (x / (n : ℝ))| := by
              have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hx0)
              rw [Real.log_div hn_pos.ne' hx0.ne'] at h1
              have h2 : (x - (n : ℝ)) / x = 1 - (n : ℝ) / x := by field_simp [hx0.ne']
              rw [h2, Real.log_div hx0.ne' hn_pos.ne']
              exact (by linarith : 1 - (n : ℝ) / x ≤ Real.log x - Real.log (n : ℝ)).trans (le_abs_self _)
            have hpos_num : 0 < (x - (n : ℝ)) / x := div_pos (sub_pos.mpr hnx) hx0
            calc Real.log (n : ℝ) * ((x / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
                ≤ Real.log (2 * x) * (4 / (Real.pi * T * ((x - (n : ℝ)) / x))) := by gcongr
              _ = Real.log (2 * x) / (Real.pi * T) * (4 * x / (x - (n : ℝ))) := by
                  field_simp [Real.pi_ne_zero, hT.ne', hx0.ne', (sub_pos.mpr hnx).ne']
          linarith
        · have hn1 : N + 1 ≤ n := by omega
          have hstep : bound n ≤ nearR n := by
            simp only [bound, nearR, hn, hn1, hle2N, and_self, ↓reduceIte]
            have hxn : x < (n : ℝ) := by
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
              dsimp [x]; linarith
            have hpow1 : (x / (n : ℝ)) ^ σ ≤ 1 :=
              Real.rpow_le_one hratio_pos.le ((div_le_one hn_pos).mpr hxn.le) hσ0.le
            have hlog_ge : ((n : ℝ) - x) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
              have h1 := Real.log_le_sub_one_of_pos hratio_pos
              have h2 : ((n : ℝ) - x) / (2 * x) ≤ ((n : ℝ) - x) / (n : ℝ) :=
                div_le_div_of_nonneg_left (sub_nonneg.mpr hxn.le) hn_pos hfar.2.le
              have h3 : ((n : ℝ) - x) / (n : ℝ) = 1 - x / (n : ℝ) := by field_simp [hn_pos.ne']
              rw [h3] at h2
              exact (h2.trans (by linarith)).trans (neg_le_abs _)
            have hpos_num : 0 < ((n : ℝ) - x) / (2 * x) := div_pos (sub_pos.mpr hxn) (by positivity)
            calc Real.log (n : ℝ) * ((x / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
                ≤ Real.log (2 * x) * (1 / (Real.pi * T * (((n : ℝ) - x) / (2 * x)))) := by gcongr
              _ = Real.log (2 * x) / (Real.pi * T) * (2 * x / ((n : ℝ) - x)) := by
                  field_simp [Real.pi_ne_zero, hT.ne', hx0.ne', (sub_pos.mpr hxn).ne']
          linarith
    · have hn0 : n = 0 := by omega
      subst hn0; simp [bound, farBound, nearL, nearR]
  have hsum_far : Summable farBound := by
    refine Summable.of_nonneg_of_le (fun n => by
      dsimp [farBound]; split_ifs with h
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (mul_nonneg (Real.log_nonneg (by exact_mod_cast h.1)) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
      · exact le_rfl) (fun n => ?_) (hsum_log_rpow.mul_left ((1 / (Real.pi * T)) * (2 * x ^ σ)))
    dsimp [farBound]
    by_cases hn : 1 ≤ n
    · simp only [hn, true_and, ↓reduceIte]
      split_ifs
      · exact le_of_eq (by ring)
      · exact mul_nonneg (by positivity)
          (mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    · simp [hn]
  have hsum_nearL : Summable nearL :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      dsimp [nearL]; split_ifs with h
      · exfalso; rcases hn with h1 | h2 <;> omega
      · rfl
  have hsum_nearR : Summable nearR :=
    summable_of_ne_finset_zero (s := Finset.Icc (N + 1) (2 * N)) fun n hn => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      dsimp [nearR]; split_ifs with h
      · exfalso; rcases hn with h1 | h2 <;> omega
      · rfl
  have hsum_bound : Summable bound :=
    Summable.of_nonneg_of_le (fun n => by
      dsimp [bound]; split_ifs with h
      · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)
      · exact le_rfl) hbound_le_split ((hsum_far.add hsum_nearL).add hsum_nearR)
  have hsum_err : Summable err := Summable.of_norm_bounded hsum_bound herr_le
  have hsum_fin : Summable (fun n : ℕ => if 1 ≤ n ∧ n ≤ N then a n else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => by
      rw [Finset.mem_Icc] at hn; simp [hn]
  have hsum_perron : Summable (fun n : ℕ => if 1 ≤ n then a n * perronIntegral (x / n) σ T else 0) := by
    have heq : (fun n : ℕ => if 1 ≤ n then a n * perronIntegral (x / n) σ T else 0) =
        fun n => (if 1 ≤ n ∧ n ≤ N then a n else 0) - err n := by
      ext n; by_cases hn : 1 ≤ n
      · by_cases hnN : n ≤ N
        · simp [err, hn, hnN]; ring
        · simp [err, hn, hnN]
      · simp [err, hn]
    rw [heq]; exact hsum_fin.sub hsum_err
  have hdiff_eq : (∑ n ∈ Finset.Icc 1 N, a n) -
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          F ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, err n := by
    rw [hfin_tsum, hinterchange, ← hsum_fin.tsum_sub hsum_perron]
    congr 1; ext n; by_cases hn : 1 ≤ n
    · by_cases hnN : n ≤ N
      · simp [err, hn, hnN]; ring
      · simp [err, hn, hnN]
    · simp [err, hn]
  rw [hdiff_eq]
  have htsum_far_le : (∑' n : ℕ, farBound n) ≤
      (1 / (Real.pi * T)) * (12 * x ^ σ / (σ - 1) ^ 2) := by
    have hle1 : (∑' n : ℕ, farBound n) ≤
        ∑' n : ℕ, ((1 / (Real.pi * T)) * (2 * x ^ σ)) *
          (if 1 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) := by
      refine hsum_far.tsum_le_tsum (fun n => ?_) (hsum_log_rpow.mul_left _)
      dsimp [farBound]
      by_cases hn : 1 ≤ n
      · simp only [hn, true_and, ↓reduceIte]
        split_ifs
        · exact le_of_eq (by ring)
        · exact mul_nonneg (by positivity)
            (mul_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · simp [hn]
    rw [tsum_mul_left] at hle1
    calc ∑' n : ℕ, farBound n
        ≤ (1 / (Real.pi * T)) * (2 * x ^ σ) * (6 / (σ - 1) ^ 2) :=
          hle1.trans (mul_le_mul_of_nonneg_left htsum_log_rpow (by positivity))
      _ = (1 / (Real.pi * T)) * (12 * x ^ σ / (σ - 1) ^ 2) := by ring
  have htsum_nearL_le : (∑' n : ℕ, nearL n) ≤
      (1 / (Real.pi * T)) * (16 * x ^ σ * (Real.log (2 * x)) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      dsimp [nearL]; split_ifs with h
      · exfalso; rcases hn with h1 | h2 <;> omega
      · rfl)]
    have hle1 : (∑ n ∈ Finset.Icc 1 N, nearL n) ≤
        ∑ n ∈ Finset.Icc 1 N, (Real.log (2 * x) / (Real.pi * T)) * (4 * x / (x - (n : ℝ))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hnx : 0 < x - (n : ℝ) := by
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
        dsimp [x]; linarith
      dsimp [nearL]; split_ifs
      · exact le_rfl
      · positivity
    have hreidx : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (x - (n : ℝ))) =
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      refine Finset.sum_nbij' (fun n => N - n) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; dsimp [x]; congr 1; rw [Nat.cast_sub hn.2]; ring
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N, (Real.log (2 * x) / (Real.pi * T)) * (4 * x / (x - (n : ℝ)))) =
        (Real.log (2 * x) / (Real.pi * T)) * (4 * x) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (x - (n : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith)
    calc ∑ n ∈ Finset.Icc 1 N, nearL n
        ≤ (Real.log (2 * x) / (Real.pi * T)) * (4 * x) *
            ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
          rw [← hreidx, ← hsum_eq]; exact hle1
      _ ≤ (Real.log (2 * x) / (Real.pi * T)) * (4 * x) * (2 + 2 * Real.log (N : ℝ)) := by
          gcongr; exact sum_inv_add_half_le' hN
      _ ≤ (Real.log (2 * x) / (Real.pi * T)) * (4 * x ^ σ) * (4 * Real.log (2 * x)) := by
          have h4log : 2 + 2 * Real.log (N : ℝ) ≤ 4 * Real.log (2 * x) := by linarith
          gcongr
      _ = (1 / (Real.pi * T)) * (16 * x ^ σ * (Real.log (2 * x)) ^ 2) := by ring
  have htsum_nearR_le : (∑' n : ℕ, nearR n) ≤
      (1 / (Real.pi * T)) * (8 * x ^ σ * (Real.log (2 * x)) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.Icc (N + 1) (2 * N)) (fun n hn => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      dsimp [nearR]; split_ifs with h
      · exfalso; rcases hn with h1 | h2 <;> omega
      · rfl)]
    have hreidx : (∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - x)) =
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      refine Finset.sum_nbij' (fun n => n - (N + 1)) (fun k => k + (N + 1)) ?_ ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro n hn
        rw [Finset.mem_Icc] at hn; dsimp [x]; congr 1
        have hsub : ((n - (N + 1) : ℕ) : ℝ) = (n : ℝ) - ((N : ℝ) + 1) := by
          rw [Nat.cast_sub hn.1]; push_cast; ring
        rw [hsub]; ring
    have hsum_eq : (∑ n ∈ Finset.Icc (N + 1) (2 * N), nearR n) =
        (Real.log (2 * x) / (Real.pi * T)) * (2 * x) *
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn; simp only [nearR, hn, and_self, ↓reduceIte]; ring
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith)
    calc ∑ n ∈ Finset.Icc (N + 1) (2 * N), nearR n
        = (Real.log (2 * x) / (Real.pi * T)) * (2 * x) *
            ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by rw [hsum_eq, hreidx]
      _ ≤ (Real.log (2 * x) / (Real.pi * T)) * (2 * x) * (2 + 2 * Real.log (N : ℝ)) := by
          gcongr; exact sum_inv_add_half_le' hN
      _ ≤ (Real.log (2 * x) / (Real.pi * T)) * (2 * x ^ σ) * (4 * Real.log (2 * x)) := by
          have h4log : 2 + 2 * Real.log (N : ℝ) ≤ 4 * Real.log (2 * x) := by linarith
          gcongr
      _ = (1 / (Real.pi * T)) * (8 * x ^ σ * (Real.log (2 * x)) ^ 2) := by ring
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc ‖∑' n : ℕ, err n‖
      ≤ ∑' n : ℕ, ‖err n‖ := norm_tsum_le_tsum_norm hsum_err.norm
    _ ≤ ∑' n : ℕ, bound n := hsum_err.norm.tsum_le_tsum herr_le hsum_bound
    _ ≤ ∑' n : ℕ, (farBound n + nearL n + nearR n) :=
        hsum_bound.tsum_le_tsum hbound_le_split ((hsum_far.add hsum_nearL).add hsum_nearR)
    _ = (∑' n : ℕ, farBound n) + (∑' n : ℕ, nearL n) + (∑' n : ℕ, nearR n) := by
        rw [(hsum_far.add hsum_nearL).tsum_add hsum_nearR, hsum_far.tsum_add hsum_nearL]
    _ ≤ (1 / (Real.pi * T)) * (12 * x ^ σ / (σ - 1) ^ 2) +
          (1 / (Real.pi * T)) * (16 * x ^ σ * (Real.log (2 * x)) ^ 2) +
          (1 / (Real.pi * T)) * (8 * x ^ σ * (Real.log (2 * x)) ^ 2) := by linarith
    _ = (x ^ σ / T) * ((12 / Real.pi) * (1 / (σ - 1) ^ 2) + (24 / Real.pi) * (Real.log (2 * x)) ^ 2) := by
        field_simp [Real.pi_ne_zero, hT.ne']
        ring
    _ ≤ (x ^ σ / T) * (16 * (1 / (σ - 1) ^ 2) + 16 * (Real.log (2 * x)) ^ 2) := by
        have h12 : 12 / Real.pi ≤ 16 := by rw [div_le_iff₀ Real.pi_pos]; linarith
        have h24 : 24 / Real.pi ≤ 16 := by rw [div_le_iff₀ Real.pi_pos]; linarith
        gcongr
    _ = 16 * (x ^ σ / T) * (1 / (σ - 1) ^ 2 + (Real.log (2 * x)) ^ 2) := by ring

/-- Extended logarithmic-derivative bound under `QRH σ₀`: holds both wherever `qrh_logDeriv_bound`
applies AND along the entire left vertical line `s.re = (1 + σ₀) / 2` (even for `χ = 1, |s.im| < 3`). -/
private lemma qrh_logDeriv_bound_contour {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      (1 + σ₀) / 2 ≤ s.re → (χ = 1 → 3 ≤ |s.im| ∨ s.re = (1 + σ₀) / 2) →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C * Real.log ((Q : ℝ) * (|s.im| + 3)) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₀_lt : σ₀ < σ₁ := by dsimp [σ₁]; linarith [hQRH.2.1]
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_lt1 : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := qrh_logDeriv_bound hQRH
  -- Compact bound for `ζ'(s)/ζ(s)` on `{σ₁} × [-3, 3]`.
  let K : Set ℂ := Set.Icc σ₁ σ₁ ×ℂ Set.Icc (-3 : ℝ) 3
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_cont : ContinuousOn (fun s : ℂ => deriv riemannZeta s / riemannZeta s) K := by
    have hsub : K ⊆ ({1}ᶜ : Set ℂ) := fun s hs h1 => by
      have := hs.1.2; subst h1; simp at this; linarith
    have hderiv_cont : ContinuousOn (deriv riemannZeta) ({1}ᶜ : Set ℂ) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn
    refine (hderiv_cont.mono hsub).div (differentiableOn_riemannZeta.continuousOn.mono hsub)
      fun s hs => hQRH.2.2.1 s (hσ₀_lt.trans_le hs.1.1) (hsub hs)
  obtain ⟨C_K, hC_K⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  have h2pow : (2 : ℝ) ^ (-σ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_E : ℝ := 1 / (1 - (2 : ℝ) ^ (-σ₁))
  have hC_E_pos : 0 < C_E := one_div_pos.mpr (by linarith)
  set C : ℝ := max C₁ (max C_K 0 + C_E)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun Q _ χ s hs_re hcond => ?_⟩
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hX3 : (3 : ℝ) ≤ (Q : ℝ) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
  have hlogX_gt1 : 1 < Real.log ((Q : ℝ) * (|s.im| + 3)) :=
    one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) hX3)
  by_cases hcase : χ = 1 → 3 ≤ |s.im|
  · have hb := hC₁ Q χ s hs_re fun h => Or.inl (hcase h)
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · push Not at hcase
    obtain ⟨hχ1, him_lt⟩ := hcase
    have hs_eq : s.re = σ₁ := (hcond hχ1).resolve_left (not_le.mpr him_lt)
    have hs_ne1 : s ≠ 1 := fun h1 => by subst h1; simp at hs_eq; linarith
    obtain ⟨hL_eq, _⟩ := primitiveCharacter_of_eq_one hχ1
    have hprim_ne : DirichletCharacter.LFunction χ.primitiveCharacter s ≠ 0 := by
      rw [hL_eq]; exact hQRH.2.2.1 s (by linarith) hs_ne1
    have hdiff := norm_logDeriv_LFunction_sub_primitive_le χ hσ₁_pos hs_re hprim_ne (Or.inr hs_ne1)
    rw [hL_eq] at hdiff
    have hsK : s ∈ K := ⟨⟨hs_eq.ge, hs_eq.le⟩, abs_le.mp him_lt.le⟩
    have hKb : ‖deriv riemannZeta s / riemannZeta s‖ ≤ max C_K 0 :=
      (hC_K s hsK).trans (le_max_left _ _)
    have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log ((Q : ℝ) * (|s.im| + 3)) :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
    have hC_ge : max C_K 0 + C_E ≤ C := le_max_right _ _
    calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
            deriv riemannZeta s / riemannZeta s‖ +
          ‖deriv riemannZeta s / riemannZeta s‖ := norm_le_norm_sub_add _ _
      _ ≤ C_E * Real.log (Q : ℝ) + max C_K 0 := add_le_add hdiff hKb
      _ ≤ C_E * Real.log ((Q : ℝ) * (|s.im| + 3)) +
            max C_K 0 * Real.log ((Q : ℝ) * (|s.im| + 3)) := by
          have h1 : C_E * Real.log (Q : ℝ) ≤ C_E * Real.log ((Q : ℝ) * (|s.im| + 3)) :=
            mul_le_mul_of_nonneg_left hlogQ_le hC_E_pos.le
          have h2 : max C_K 0 ≤ max C_K 0 * Real.log ((Q : ℝ) * (|s.im| + 3)) :=
            le_mul_of_one_le_right (le_max_right _ _) hlogX_gt1.le
          linarith
      _ = (max C_K 0 + C_E) * Real.log ((Q : ℝ) * (|s.im| + 3)) := by ring
      _ ≤ C * Real.log ((Q : ℝ) * (|s.im| + 3)) :=
          mul_le_mul_of_nonneg_right hC_ge (by linarith)

/-- Contour shift identity for `(-L'/L(s, χ)) * x₀ ^ s / s` from `σ > 1` to `σ₁ = (1 + σ₀) / 2`
under `QRH σ₀`: picks up residue `x₀` at `s = 1` when `χ = 1`, and `0` when `χ ≠ 1`. -/
private lemma vonMangoldt_contour_shift_eq {σ₀ : ℝ} (hQRH : QRH σ₀)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {x₀ σ T : ℝ} (hx₀_pos : 0 < x₀) (hσ1 : 1 < σ) (hT_pos : 0 < T) :
    let σ₁ : ℝ := (1 + σ₀) / 2
    let g : ℂ → ℂ := fun s =>
      (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
        ((x₀ : ℂ) ^ s) / s
    (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (if χ = 1 then (x₀ : ℂ) else 0) +
      (1 / (2 * (Real.pi : ℂ))) *
        ((∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
          (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I))) := by
  intro σ₁ g
  have hσ₀_pos : 0 < σ₀ := by linarith [hQRH.1]
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  have hσ₀_lt_σ₁ : σ₀ < σ₁ := by dsimp [σ₁]; linarith [hQRH.2.1]
  have hσ₁_le_σ : σ₁ ≤ σ := (hσ₁_lt.trans hσ1).le
  have hpow_diff : DifferentiableOn ℂ (fun z : ℂ => (x₀ : ℂ) ^ z) {z : ℂ | 0 < z.re} := by
    have hpow : (fun z : ℂ => (x₀ : ℂ) ^ z) = fun z => Complex.exp ((Real.log x₀ : ℂ) * z) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx₀_pos.ne'),
        Complex.ofReal_log hx₀_pos.le]
    rw [hpow]
    exact ((differentiable_id.const_mul _).cexp).differentiableOn
  by_cases hχ1 : χ = 1
  · simp only [hχ1, ↓reduceIte]
    let H : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
    let E : ℂ → ℂ := fun z => ∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-z))
    let φ : ℂ → ℂ := fun z => (x₀ : ℂ) ^ z / z
    let h : ℂ → ℂ := fun z => dslope φ 1 z - (deriv H z / H z + deriv E z / E z) * φ z
    have hU_open : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hU_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hφ_diff : DifferentiableOn ℂ φ {z : ℂ | 0 < z.re} :=
      hpow_diff.div differentiableOn_id fun z hz h0 => by subst h0; simp at hz
    have hdslope_diff : DifferentiableOn ℂ (dslope φ 1) {z : ℂ | 0 < z.re} :=
      (differentiableOn_dslope (hU_pos.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))).mpr hφ_diff
    have hH_diff : Differentiable ℂ H := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
    have hH_ne : ∀ z ∈ {z : ℂ | σ₀ < z.re}, H z ≠ 0 := by
      intro z hz
      by_cases hz1 : z = 1
      · subst hz1; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
      · simp only [H, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1,
          DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        exact mul_ne_zero (sub_ne_zero.mpr hz1) (hQRH.2.2.1 z hz hz1)
    have hE_diff : Differentiable ℂ E := fun z =>
      DifferentiableAt.fun_finsetProd fun p hp =>
        (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)))
    have hE_ne : ∀ z ∈ {z : ℂ | σ₀ < z.re}, E z ≠ 0 := by
      intro z hz
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hne := imprimitive_euler_factor_ne_zero (1 : DirichletCharacter ℂ Q) hσ₀_pos hz.le hp
      obtain ⟨_, hp_eq⟩ := primitiveCharacter_of_eq_one (Q := Q) (χ := 1) rfl
      rwa [hp_eq p, one_mul] at hne
    have hh_diff_U : DifferentiableOn ℂ h {z : ℂ | σ₀ < z.re} := by
      have hsub : {z : ℂ | σ₀ < z.re} ⊆ {z : ℂ | 0 < z.re} := fun z hz => hσ₀_pos.trans hz
      have hH' : DifferentiableOn ℂ (deriv H) {z : ℂ | σ₀ < z.re} :=
        hH_diff.differentiableOn.deriv hU_open
      have hE' : DifferentiableOn ℂ (deriv E) {z : ℂ | σ₀ < z.re} :=
        hE_diff.differentiableOn.deriv hU_open
      exact (hdslope_diff.mono hsub).sub
        (((hH'.div hH_diff.differentiableOn hH_ne).add
          (hE'.div hE_diff.differentiableOn hE_ne)).mul (hφ_diff.mono hsub))
    have hrect_sub : Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T ⊆ {z : ℂ | σ₀ < z.re} :=
      fun z hz => hσ₀_lt_σ₁.trans_le hz.1.1
    have hg_eq : ∀ s ∈ Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T, s ≠ 1 → g s - (x₀ : ℂ) / (s - 1) = h s := by
      intro s hs hs1
      have hs_re : σ₀ < s.re := hrect_sub hs
      have hL_ev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] fun z => H z * E z / (z - 1) := by
        filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
        have hfac := LFunction_eq_primitive_mul_euler χ (Or.inr hz)
        obtain ⟨hL_eq, hp_eq⟩ := primitiveCharacter_of_eq_one hχ1
        rw [hL_eq] at hfac
        have hE_eq : ∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) = E z :=
          Finset.prod_congr rfl fun p _ => by rw [hp_eq p, one_mul]
        rw [hE_eq] at hfac
        have hHz : H z = (z - 1) * riemannZeta z := by
          simp [H, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz,
            DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        rw [hfac, hHz]
        field_simp [sub_ne_zero.mpr hz]
      have hld_eq : deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
          deriv H s / H s + deriv E s / E s - 1 / (s - 1) := by
        have h1 : logDeriv (DirichletCharacter.LFunction χ) s =
            logDeriv (fun z => H z * E z / (z - 1)) s := (logDeriv_congr_nhds hL_ev).eq_of_nhds
        have hHE_ne : H s * E s ≠ 0 := mul_ne_zero (hH_ne s hs_re) (hE_ne s hs_re)
        have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        have h2 : logDeriv (fun z => H z * E z / (z - 1)) s =
            logDeriv (fun z => H z * E z) s - logDeriv (fun z => z - 1) s :=
          logDeriv_div (f := fun z => H z * E z) (g := fun z => z - 1) s hHE_ne hs_sub_ne
            (hH_diff.differentiableAt.mul hE_diff.differentiableAt)
            (differentiableAt_id.sub (differentiableAt_const 1))
        have h3 : logDeriv (fun z => H z * E z) s = logDeriv H s + logDeriv E s :=
          logDeriv_fun_mul s (hH_ne s hs_re) (hE_ne s hs_re)
            hH_diff.differentiableAt hE_diff.differentiableAt
        have h4 : logDeriv (fun z => z - 1) s = 1 / (s - 1) := by
          rw [logDeriv_apply, deriv_sub_const, deriv_id'']
        rw [h2, h3, h4] at h1
        simpa [logDeriv_apply] using h1
      have hφ1 : φ 1 = (x₀ : ℂ) := by simp [φ]
      have hdslope_s : dslope φ 1 s = (φ s - (x₀ : ℂ)) / (s - 1) := by
        rw [dslope_of_ne _ hs1, slope_def_field, hφ1]
      have hg_s : g s = (-(deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s)) * φ s := by
        dsimp [g, φ]; ring
      rw [hg_s, hld_eq]
      dsimp [h]
      rw [hdslope_s]
      have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hs_sub_ne]
      ring
    exact contour_shift_simple_pole_one hσ₁_lt hσ1 hT_pos (hh_diff_U.mono hrect_sub) hg_eq
  · simp only [hχ1, ↓reduceIte, zero_add]
    have hg_diff : DifferentiableOn ℂ g (Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T) := by
      have hU_open : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
        DirichletCharacter.differentiable_LFunction hχ1
      have hL'_diff : DifferentiableOn ℂ (deriv (DirichletCharacter.LFunction χ)) {z : ℂ | σ₀ < z.re} :=
        hL_diff.differentiableOn.deriv hU_open
      have hL_ne : ∀ z ∈ {z : ℂ | σ₀ < z.re}, DirichletCharacter.LFunction χ z ≠ 0 :=
        fun z hz => hQRH.LFunction_ne_zero χ hz (fun h => absurd h hχ1)
      have hrect_sub : Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T ⊆ {z : ℂ | σ₀ < z.re} :=
        fun z hz => hσ₀_lt_σ₁.trans_le hz.1.1
      have hrect_pos : Set.Icc σ₁ σ ×ℂ Set.Icc (-T) T ⊆ {z : ℂ | 0 < z.re} :=
        fun z hz => hσ₁_pos.trans_le hz.1.1
      refine (((hL'_diff.neg.div hL_diff.differentiableOn hL_ne).mono hrect_sub).mul
        (hpow_diff.mono hrect_pos)).div differentiableOn_id fun s hs h0 => ?_
      have := hs.1.1; rw [h0, Complex.zero_re] at this; linarith
    rw [contour_shift_holomorphic hσ₁_le_σ hT_pos.le hg_diff]

/-- Bound on the shifted contour remainder integrals (left vertical edge at `σ₁` and horizontal
edges at `±T`) in the Perron formula for `∑_{n ≤ x} Λ(n) χ(n)`. -/
private lemma vonMangoldt_contour_rem_bound {σ₀ C_ld : ℝ} (hσ₀_lo : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hC_ld_pos : 0 < C_ld)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hC_ld : ∀ s : ℂ, (1 + σ₀) / 2 ≤ s.re → (χ = 1 → 3 ≤ |s.im| ∨ s.re = (1 + σ₀) / 2) →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C_ld * Real.log ((Q : ℝ) * (|s.im| + 3)))
    {x x₀ σ T L : ℝ}
    (hx_pos : 0 < x) (hx₀_ge1 : 1 ≤ x₀)
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hT_ge3 : 3 ≤ T) (hx₀_le_T : x₀ ≤ T)
    (hL_gt1 : 1 < L) (hx₀σ_le : x₀ ^ σ ≤ Real.exp 1 * x₀)
    (hlogQT_le : Real.log ((Q : ℝ) * (T + 3)) ≤ 3 * L)
    (hlog1T_le : Real.log (1 + T / ((1 + σ₀) / 2)) ≤ 2 * L)
    (hxσ₁_ge1 : 1 ≤ x ^ ((1 + σ₀) / 2))
    (hx₀σ₁_le : x₀ ^ ((1 + σ₀) / 2) ≤ 2 * x ^ ((1 + σ₀) / 2)) :
    let σ₁ : ℝ := (1 + σ₀) / 2
    let g : ℂ → ℂ := fun s =>
      (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
        ((x₀ : ℂ) ^ s) / s
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ((∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)))‖ ≤
      (2 / Real.pi) * C_ld * (12 + 3 * Real.exp 1) * x ^ σ₁ * L ^ 2 := by
  intro σ₁ g
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hx₀_pos : 0 < x₀ := by linarith
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith
  have hσ₁_le_σ : σ₁ ≤ σ := by linarith
  have hleft_le : ‖∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * C_ld * (3 * L) * x₀ ^ σ₁ * Real.log (1 + T / σ₁) := by
    have hdom_int : IntervalIntegrable
        (fun t : ℝ => 2 * (C_ld * (3 * L)) * x₀ ^ σ₁ * ((1 : ℝ) / (σ₁ + |t|))) volume (-T) T := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (continuous_const.div (continuous_const.add continuous_abs) ?_)
      intro t; linarith [abs_nonneg t]
    have hpt : ∀ t ∈ Set.Ioc (-T) T,
        ‖g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          2 * (C_ld * (3 * L)) * x₀ ^ σ₁ * ((1 : ℝ) / (σ₁ + |t|)) := by
      intro t ht
      have ht_abs : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      dsimp [g]
      rw [norm_div, norm_mul, neg_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos]
      have hre : ((σ₁ : ℂ) + (t : ℂ) * Complex.I).re = σ₁ := by simp
      have him : ((σ₁ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [hre]
      have hld := hC_ld ((σ₁ : ℂ) + (t : ℂ) * Complex.I)
        (by rw [hre]) (fun _ => Or.inr (by rw [hre]))
      rw [him] at hld
      have hld' : ‖deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + (t : ℂ) * Complex.I) /
            DirichletCharacter.LFunction χ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_ld * (3 * L) := by
        refine hld.trans (mul_le_mul_of_nonneg_left ?_ hC_ld_pos.le)
        exact (Real.log_le_log (by positivity) (by gcongr)).trans hlogQT_le
      have hnorm_ge : (σ₁ + |t|) / 2 ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have h1 : σ₁ ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa [abs_of_pos hσ₁_pos] using Complex.abs_re_le_norm ((σ₁ : ℂ) + (t : ℂ) * Complex.I)
        have h2 : |t| ≤ ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa using Complex.abs_im_le_norm ((σ₁ : ℂ) + (t : ℂ) * Complex.I)
        linarith
      have hden_pos : 0 < (σ₁ + |t|) / 2 := by linarith [abs_nonneg t]
      calc ‖deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + (t : ℂ) * Complex.I) /
              DirichletCharacter.LFunction χ ((σ₁ : ℂ) + (t : ℂ) * Complex.I)‖ * x₀ ^ σ₁ /
            ‖(σ₁ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ (C_ld * (3 * L)) * x₀ ^ σ₁ / ((σ₁ + |t|) / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hld' (Real.rpow_nonneg hx₀_pos.le _)) hden_pos hnorm_ge
        _ = 2 * (C_ld * (3 * L)) * x₀ ^ σ₁ * ((1 : ℝ) / (σ₁ + |t|)) := by
            have hne : σ₁ + |t| ≠ 0 := by linarith [abs_nonneg t]
            field_simp [hne]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
      (ae_of_all _ hpt) hdom_int
    rw [intervalIntegral.integral_const_mul, integral_inv_add_abs_eq hσ₁_pos hT_pos.le] at hbd
    linarith
  have hhoriz_le : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ u in σ₁..σ, g ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * C_ld * (3 * L) * Real.exp 1 := by
    intro sgn hsgn
    have him_abs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
    have hpt : ∀ u ∈ Set.uIoc σ₁ σ,
        ‖g ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤ C_ld * (3 * L) * Real.exp 1 := by
      intro u hu
      rw [Set.uIoc_of_le hσ₁_le_σ] at hu
      dsimp [g]
      rw [norm_div, norm_mul, neg_div, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx₀_pos]
      have hre : ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).re = u := by simp
      have him : ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im = sgn * T := by simp
      rw [hre]
      have hld := hC_ld ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
        (by rw [hre]; exact hu.1.le) (fun _ => Or.inl (by rw [him, him_abs]; exact hT_ge3))
      rw [him, him_abs] at hld
      have hld' : ‖deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) /
            DirichletCharacter.LFunction χ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          C_ld * (3 * L) := hld.trans (mul_le_mul_of_nonneg_left hlogQT_le hC_ld_pos.le)
      have hpow_le : x₀ ^ u ≤ Real.exp 1 * T := by
        calc x₀ ^ u ≤ x₀ ^ σ := Real.rpow_le_rpow_of_exponent_le hx₀_ge1 hu.2
          _ ≤ Real.exp 1 * x₀ := hx₀σ_le
          _ ≤ Real.exp 1 * T := by gcongr
      have hnorm_ge : T ≤ ‖(u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
        simpa [him_abs] using this
      calc ‖deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) /
              DirichletCharacter.LFunction χ ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ * x₀ ^ u /
            ‖(u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖
          ≤ (C_ld * (3 * L)) * (Real.exp 1 * T) / T :=
            div_le_div₀ (by positivity)
              (mul_le_mul hld' hpow_le (Real.rpow_nonneg hx₀_pos.le _) (by positivity)) hT_pos hnorm_ge
        _ = C_ld * (3 * L) * Real.exp 1 := by field_simp [hT_pos.ne']
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |σ - σ₁| ≤ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hσ₁_le_σ)]; linarith
    calc ‖∫ u in σ₁..σ, g ((u : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
        ≤ C_ld * (3 * L) * Real.exp 1 * |σ - σ₁| := hbd
      _ ≤ C_ld * (3 * L) * Real.exp 1 * 2 := by gcongr
      _ = 2 * C_ld * (3 * L) * Real.exp 1 := by ring
  have htop_le : ‖∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      2 * C_ld * (3 * L) * Real.exp 1 := by simpa using hhoriz_le 1 (by norm_num)
  have hbot_le : ‖∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)‖ ≤
      2 * C_ld * (3 * L) * Real.exp 1 := by
    have h := hhoriz_le (-1) (by norm_num); simpa [sub_eq_add_neg] using h
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have htri :
      ‖(∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I))‖ ≤
      4 * C_ld * (3 * L) * x₀ ^ σ₁ * Real.log (1 + T / σ₁) + 4 * C_ld * (3 * L) * Real.exp 1 := by
    have h1 := norm_sub_le
      ((∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)))
      ((1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)))
    have h2 := norm_add_le
      (∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I))
      ((1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)))
    rw [norm_mul, norm_div, norm_one, Complex.norm_I, div_one, one_mul] at h1 h2
    linarith
  have hpart1 : 4 * C_ld * (3 * L) * x₀ ^ σ₁ * Real.log (1 + T / σ₁) ≤
      4 * C_ld * 12 * x ^ σ₁ * L ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (1 + T / σ₁) :=
      Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hT_pos.le hσ₁_pos.le))
    have hstep1 : x₀ ^ σ₁ * Real.log (1 + T / σ₁) ≤ (2 * x ^ σ₁) * (2 * L) :=
      mul_le_mul hx₀σ₁_le hlog1T_le hlog_nn (by positivity)
    calc 4 * C_ld * (3 * L) * x₀ ^ σ₁ * Real.log (1 + T / σ₁)
        = (4 * C_ld * (3 * L)) * (x₀ ^ σ₁ * Real.log (1 + T / σ₁)) := by ring
      _ ≤ (4 * C_ld * (3 * L)) * ((2 * x ^ σ₁) * (2 * L)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = 4 * C_ld * 12 * x ^ σ₁ * L ^ 2 := by ring
  have hpart2 : 4 * C_ld * (3 * L) * Real.exp 1 ≤ 4 * C_ld * (3 * Real.exp 1) * x ^ σ₁ * L ^ 2 := by
    have hL_le_sq : L ≤ L ^ 2 := by nlinarith
    have h1 : 4 * C_ld * (3 * L) * Real.exp 1 ≤ 4 * C_ld * (3 * L ^ 2) * Real.exp 1 := by
      have hpos : 0 ≤ 4 * C_ld * 3 * Real.exp 1 := by positivity
      nlinarith
    calc 4 * C_ld * (3 * L) * Real.exp 1
        ≤ 4 * C_ld * (3 * L ^ 2) * Real.exp 1 := h1
      _ = (4 * C_ld * (3 * Real.exp 1) * L ^ 2) * 1 := by ring
      _ ≤ (4 * C_ld * (3 * Real.exp 1) * L ^ 2) * x ^ σ₁ :=
          mul_le_mul_of_nonneg_left hxσ₁_ge1 (by positivity)
      _ = 4 * C_ld * (3 * Real.exp 1) * x ^ σ₁ * L ^ 2 := by ring
  calc 1 / (2 * Real.pi) * _
      ≤ 1 / (2 * Real.pi) * (4 * C_ld * (12 + 3 * Real.exp 1) * x ^ σ₁ * L ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2 / Real.pi) * C_ld * (12 + 3 * Real.exp 1) * x ^ σ₁ * L ^ 2 := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

/-- **Chebyshev / von Mangoldt Character Sum under `QRH σ₀`**:
Under `QRH σ₀`, there exists `C > 0` (depending only on `σ₀`) such that for ALL `Q ≥ 1`,
ALL `χ : DirichletCharacter ℂ Q`, and ALL `x ≥ 2`:
`‖(∑ n ∈ Icc 1 ⌊x⌋₊, Λ(n) * χ(n)) - (if χ = 1 then x else 0)‖ ≤ C * x ^ ((1 + σ₀) / 2) * (log (Q * x + 2)) ^ 2`. -/
theorem qrh_vonMangoldt_char_sum {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (x : ℝ), 2 ≤ x →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤
        C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2 := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := hQRH.1
  have hσ₀_hi : σ₀ < 1 := hQRH.2.1
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith
  have hσ₀_lt_σ₁ : σ₀ < σ₁ := by dsimp [σ₁]; linarith
  obtain ⟨C_ld, hC_ld_pos, hC_ld⟩ := qrh_logDeriv_bound_contour hQRH
  set C : ℝ := 128 * Real.exp 1 + (2 / Real.pi) * C_ld * (12 + 3 * Real.exp 1) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Q _ χ x hx => ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  set x₀ : ℝ := (N : ℝ) + 1 / 2
  set T : ℝ := x₀ + 3
  set σ : ℝ := 1 + 1 / Real.log (2 * x₀)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hx_pos : 0 < x := by linarith
  have hx₀_ge : (5 / 2 : ℝ) ≤ x₀ := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    dsimp [x₀]; linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_le : x₀ ≤ 2 * x := by dsimp [x₀]; linarith
  have hT_ge3 : (3 : ℝ) ≤ T := by dsimp [T]; linarith
  have hT_pos : 0 < T := by linarith
  have hlog2x₀_gt1 : 1 < Real.log (2 * x₀) :=
    one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlog2x₀_pos : 0 < Real.log (2 * x₀) := zero_lt_one.trans hlog2x₀_gt1
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [one_div_pos.mpr hlog2x₀_pos]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log (2 * x₀) ≤ 1 := (div_le_one hlog2x₀_pos).mpr hlog2x₀_gt1.le
    linarith
  have hσ₁_le_σ : σ₁ ≤ σ := (hσ₁_lt.trans hσ1).le
  have hx₀σ_le : x₀ ^ σ ≤ Real.exp 1 * x₀ := by
    have hsplit : x₀ ^ σ = x₀ * x₀ ^ (1 / Real.log (2 * x₀)) := by
      dsimp [σ]; rw [Real.rpow_add hx₀_pos, Real.rpow_one]
    rw [hsplit, Real.rpow_def_of_pos hx₀_pos, mul_comm (Real.exp 1) x₀]
    gcongr
    rw [mul_one_div, div_le_one hlog2x₀_pos]
    exact Real.log_le_log hx₀_pos (by linarith)
  -- Common log comparisons to `L := Real.log (Q * x + 2)`.
  set L : ℝ := Real.log ((Q : ℝ) * x + 2)
  have hQx2_ge4 : (4 : ℝ) ≤ (Q : ℝ) * x + 2 := by nlinarith only [hQ1, hx]
  have hL_gt1 : 1 < L := one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) (by linarith only [hQx2_ge4]))
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlog2x₀_le : Real.log (2 * x₀) ≤ 2 * L := by
    have hle : 2 * x₀ ≤ ((Q : ℝ) * x + 2) ^ 2 := by
      have h1 : 2 * x₀ ≤ 2 * x + 1 := by dsimp [x₀]; linarith only [hN_le_x]
      have hQx : x ≤ (Q : ℝ) * x := le_mul_of_one_le_left hx_pos.le hQ1
      nlinarith only [h1, hQx, hx, sq_nonneg ((Q : ℝ) * x)]
    calc Real.log (2 * x₀) ≤ Real.log (((Q : ℝ) * x + 2) ^ 2) := Real.log_le_log (by linarith only [hx₀_pos]) hle
      _ = 2 * L := by rw [Real.log_pow]; dsimp [L]
  have hlogQT_le : Real.log ((Q : ℝ) * (T + 3)) ≤ 3 * L := by
    have hT_le : T + 3 ≤ 5 * x := by dsimp [T, x₀]; linarith only [hN_le_x, hx]
    have hle : (Q : ℝ) * (T + 3) ≤ ((Q : ℝ) * x + 2) ^ 3 := by
      have h1 : (Q : ℝ) * (T + 3) ≤ 5 * ((Q : ℝ) * x + 2) := by
        nlinarith only [hT_le, hQ1]
      have h5 : (5 : ℝ) ≤ ((Q : ℝ) * x + 2) ^ 2 := by nlinarith only [hQx2_ge4]
      calc (Q : ℝ) * (T + 3) ≤ 5 * ((Q : ℝ) * x + 2) := h1
        _ ≤ ((Q : ℝ) * x + 2) ^ 2 * ((Q : ℝ) * x + 2) :=
            mul_le_mul_of_nonneg_right h5 (by linarith only [hQx2_ge4])
        _ = ((Q : ℝ) * x + 2) ^ 3 := by ring
    calc Real.log ((Q : ℝ) * (T + 3)) ≤ Real.log (((Q : ℝ) * x + 2) ^ 3) :=
          Real.log_le_log (by positivity) hle
      _ = 3 * L := by rw [Real.log_pow]; dsimp [L]
  have hlog1T_le : Real.log (1 + T / σ₁) ≤ 2 * L := by
    have hσ₁_ge : (3 / 4 : ℝ) ≤ σ₁ := by dsimp [σ₁]; linarith only [hσ₀_lo]
    have hle : 1 + T / σ₁ ≤ ((Q : ℝ) * x + 2) ^ 2 := by
      have hdiv : T / σ₁ ≤ T / (3 / 4) := div_le_div_of_nonneg_left hT_pos.le (by norm_num) hσ₁_ge
      have hT_le : T ≤ x + 4 := by dsimp [T, x₀]; linarith only [hN_le_x]
      have hQx : x ≤ (Q : ℝ) * x := le_mul_of_one_le_left hx_pos.le hQ1
      nlinarith only [hdiv, hT_le, hQx, hx, sq_nonneg ((Q : ℝ) * x - 2)]
    calc Real.log (1 + T / σ₁) ≤ Real.log (((Q : ℝ) * x + 2) ^ 2) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * L := by rw [Real.log_pow]; dsimp [L]
  have hxσ₁_ge1 : (1 : ℝ) ≤ x ^ σ₁ := Real.one_le_rpow (by linarith) hσ₁_pos.le
  have hx₀σ₁_le : x₀ ^ σ₁ ≤ 2 * x ^ σ₁ := by
    calc x₀ ^ σ₁ ≤ (2 * x) ^ σ₁ := Real.rpow_le_rpow hx₀_pos.le hx₀_le hσ₁_pos.le
      _ = (2 : ℝ) ^ σ₁ * x ^ σ₁ := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * x ^ σ₁ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁_lt.le) (by positivity)
      _ = 2 * x ^ σ₁ := by rw [Real.rpow_one]
  -- Step 1: Truncated Perron formula for `a n = Λ(n) * χ(n)`.
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  have ha_le : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ Real.log (n : ℝ) := by
    intro n hn
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ArithmeticFunction.vonMangoldt n * ‖χ n‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 :=
          mul_le_mul_of_nonneg_left (χ.norm_le_one n) ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt n := mul_one _
      _ ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
  have hperron := truncated_perron_log_bounded ha_le hσ1 hσ2 hT_pos hN1
  dsimp only at hperron
  have hperron_rhs :
      16 * (x₀ ^ σ / T) * (1 / (σ - 1) ^ 2 + (Real.log (2 * x₀)) ^ 2) ≤
        128 * Real.exp 1 * L ^ 2 := by
    have hσm1 : 1 / (σ - 1) ^ 2 = (Real.log (2 * x₀)) ^ 2 := by
      dsimp [σ]; rw [add_sub_cancel_left, one_div_pow, one_div_one_div]
    have hdiv : x₀ ^ σ / T ≤ Real.exp 1 := by
      rw [div_le_iff₀ hT_pos]
      have : x₀ ≤ T := by dsimp [T]; linarith
      calc x₀ ^ σ ≤ Real.exp 1 * x₀ := hx₀σ_le
        _ ≤ Real.exp 1 * T := by gcongr
    rw [hσm1]
    calc 16 * (x₀ ^ σ / T) * ((Real.log (2 * x₀)) ^ 2 + (Real.log (2 * x₀)) ^ 2)
        ≤ 16 * Real.exp 1 * ((2 * L) ^ 2 + (2 * L) ^ 2) := by
          have hsq : (Real.log (2 * x₀)) ^ 2 ≤ (2 * L) ^ 2 :=
            pow_le_pow_left₀ hlog2x₀_pos.le hlog2x₀_le 2
          gcongr
      _ = 128 * Real.exp 1 * L ^ 2 := by ring
  let g : ℂ → ℂ := fun s =>
    (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
      ((x₀ : ℂ) ^ s) / s
  have hInt_eq :
      (∫ t in (-T)..T,
        (∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) else 0) *
          ((x₀ : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [g, a]
    rw [LSeries_vonMangoldt_char χ (by simpa using hσ1)]
  rw [hInt_eq] at hperron
  -- Step 2: Contour shift from `σ` to `σ₁` (pole of residue `x₀` if `χ = 1`, holomorphic if `χ ≠ 1`).
  have hshift_eq := vonMangoldt_contour_shift_eq hQRH χ hx₀_pos hσ1 hT_pos
  dsimp only at hshift_eq
  -- Step 3: Bound the shifted contour remainder integrals using `vonMangoldt_contour_rem_bound`.
  have hrem_le := vonMangoldt_contour_rem_bound hσ₀_lo hσ₀_hi hC_ld_pos χ (hC_ld Q χ)
    hx_pos (by linarith) hσ1 hσ2 hT_ge3 (by dsimp [T]; linarith) hL_gt1 hx₀σ_le hlogQT_le
    hlog1T_le hxσ₁_ge1 hx₀σ₁_le
  dsimp only at hrem_le
  -- Step 4: Combine Perron error, contour integrals, and `|x₀ - x| ≤ 1/2`.
  have hmain_diff : ‖(if χ = 1 then (x₀ : ℂ) else 0) - (if χ = 1 then (x : ℂ) else 0)‖ ≤
      1 * x ^ σ₁ * L ^ 2 := by
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL_gt1.le
    have h1le : (1 : ℝ) ≤ 1 * x ^ σ₁ * L ^ 2 := by
      rw [one_mul]
      exact one_le_mul_of_one_le_of_one_le hxσ₁_ge1 hL2_ge1
    by_cases hχ1 : χ = 1
    · simp only [hχ1, ↓reduceIte, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have habs : |x₀ - x| ≤ 1 / 2 := abs_le.mpr
        ⟨by dsimp [x₀]; linarith only [hx_lt_N1], by dsimp [x₀]; linarith only [hN_le_x]⟩
      linarith only [habs, h1le]
    · simp only [hχ1, ↓reduceIte, sub_self, norm_zero]
      linarith only [h1le]
  have hsplit_final :
      (∑ n ∈ Finset.Icc 1 N, a n) - (if χ = 1 then (x : ℂ) else 0) =
        ((∑ n ∈ Finset.Icc 1 N, a n) -
          (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        ((1 / (2 * (Real.pi : ℂ))) *
          ((∫ t in (-T)..T, g ((σ₁ : ℂ) + (t : ℂ) * Complex.I)) +
            (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) + (T : ℂ) * Complex.I)) -
            (1 / Complex.I) * (∫ u in σ₁..σ, g ((u : ℂ) - (T : ℂ) * Complex.I)))) +
        ((if χ = 1 then (x₀ : ℂ) else 0) - (if χ = 1 then (x : ℂ) else 0)) := by
    rw [hshift_eq]; ring
  rw [hsplit_final]
  have hperron' : ‖(∑ n ∈ Finset.Icc 1 N, a n) -
        (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      128 * Real.exp 1 * x ^ σ₁ * L ^ 2 := by
    calc _ ≤ 128 * Real.exp 1 * L ^ 2 := hperron.trans hperron_rhs
      _ = (128 * Real.exp 1 * L ^ 2) * 1 := by ring
      _ ≤ (128 * Real.exp 1 * L ^ 2) * x ^ σ₁ :=
          mul_le_mul_of_nonneg_left hxσ₁_ge1 (by positivity)
      _ = 128 * Real.exp 1 * x ^ σ₁ * L ^ 2 := by ring
  calc ‖_ + _ + _‖
      ≤ ‖_ + _‖ + ‖(if χ = 1 then (x₀ : ℂ) else 0) - (if χ = 1 then (x : ℂ) else 0)‖ :=
        norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖(if χ = 1 then (x₀ : ℂ) else 0) - (if χ = 1 then (x : ℂ) else 0)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (128 * Real.exp 1 * x ^ σ₁ * L ^ 2 +
          (2 / Real.pi) * C_ld * (12 + 3 * Real.exp 1) * x ^ σ₁ * L ^ 2) +
          1 * x ^ σ₁ * L ^ 2 := add_le_add (add_le_add hperron' hrem_le) hmain_diff
    _ = C * x ^ σ₁ * L ^ 2 := by dsimp [C]; ring

/-- Prime-power defect bound: the sum of `Λ(n)` over non-prime `n ∈ Icc 1 ⌊x⌋₊` is at most
`2 * x ^ (1/2) * Real.log (2 * x)` for `x ≥ 2`. -/
private lemma sum_nonprime_vonMangoldt_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Real.sqrt x * Real.log (2 * x) := by
  set N : ℕ := ⌊x⌋₊
  set z : ℕ := Nat.sqrt N
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hle_sum :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ Finset.range (N + 1), (1 - roughInd z n) * ArithmeticFunction.vonMangoldt n := by
    have hsub : (Finset.Icc 1 N).filter (fun n => ¬ n.Prime) ⊆ Finset.range (N + 1) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_range.mpr (by omega)
    calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime),
            (1 - roughInd z n) * ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn
          by_cases hpp : IsPrimePow n
          · obtain ⟨p, k, hp, hk, rfl⟩ := hpp
            have hp_nat : p.Prime := Nat.prime_iff.mpr hp
            have hk2 : 2 ≤ k := by
              by_contra hlt
              have hk1 : k = 1 := by omega
              subst hk1; simp at hn; exact hn.2 hp_nat
            have hp2_le : p * p ≤ N := by
              calc p * p = p ^ 2 := (sq p).symm
                _ ≤ p ^ k := Nat.pow_le_pow_right hp_nat.pos hk2
                _ ≤ N := hn.1.2
            have hpz : p ≤ z := Nat.le_sqrt.mpr hp2_le
            have hnot : ¬ isRough z (p ^ k) := by
              intro hr
              have := hr.2 p hp_nat (dvd_pow_self p (by omega))
              omega
            simp [roughInd, hnot]
          · simp [ArithmeticFunction.vonMangoldt_apply, hpp]
      _ ≤ ∑ n ∈ Finset.range (N + 1), (1 - roughInd z n) * ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
          have hr : roughInd z n ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
          exact mul_nonneg (by linarith) ArithmeticFunction.vonMangoldt_nonneg
  have hnonrough := sum_nonrough_vonMangoldt_le (z := z) (N := N + 1) (by omega)
  have hz_le : (z : ℝ) ≤ Real.sqrt x := by
    have hz2 : (z : ℝ) ^ 2 ≤ x := by
      have h1 : z * z ≤ N := Nat.sqrt_le N
      have h2 : (z : ℝ) ^ 2 ≤ (N : ℝ) := by rw [sq]; exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by linarith))
    calc (z : ℝ) = Real.sqrt ((z : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg z)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hz2
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    push_cast; linarith
  have hlog_le : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) :=
    Real.log_le_log (by positivity) hN1_le
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ Finset.range (N + 1), (1 - roughInd z n) * ArithmeticFunction.vonMangoldt n := hle_sum
    _ ≤ (z : ℝ) * Real.log ((N + 1 : ℕ) : ℝ) := hnonrough
    _ ≤ Real.sqrt x * Real.log (2 * x) :=
        mul_le_mul hz_le hlog_le (Real.log_nonneg (by norm_cast; omega)) (Real.sqrt_nonneg x)

/-- **Prime Character Sum under `QRH σ₀`**:
Under `QRH σ₀`, there exists `C > 0` (depending only on `σ₀`) such that for ALL `Q ≥ 1`,
ALL `χ : DirichletCharacter ℂ Q`, and ALL `x ≥ 2`:
`‖(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) - (if χ = 1 then ∫ t in 2..x, 1 / log t else 0)‖ ≤ C * x ^ ((1 + σ₀) / 2) * (log (Q * x + 2)) ^ 2`. -/
theorem qrh_prime_char_sum {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (x : ℝ), 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) -
        (if χ = 1 then ((∫ t in (2 : ℝ)..x, 1 / Real.log t : ℝ) : ℂ) else 0)‖ ≤
        C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2 := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_ge_half : (1 / 2 : ℝ) ≤ σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := qrh_vonMangoldt_char_sum hQRH
  set C₁ : ℝ := C₀ + 2
  have hC₁_pos : 0 < C₁ := by positivity
  -- First derive the Chebyshev `θ(t, χ)` bound for all `t ≥ 2`.
  have htheta : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (t : ℝ), 2 ≤ t →
      ‖(∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p) -
        (if χ = 1 then (t : ℂ) else 0)‖ ≤
        C₁ * t ^ σ₁ * (Real.log ((Q : ℝ) * t + 2)) ^ 2 := by
    intro Q _ χ t ht
    have hψ := hC₀ Q χ t ht
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hL_gt1 : 1 < Real.log ((Q : ℝ) * t + 2) :=
      one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) (by nlinarith))
    have hdiff_eq :
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
          (∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p) =
        ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => ¬ n.Prime),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ n := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊t⌋₊) Nat.Prime
        (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)).symm
      have hprime_eq :
          ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n =
          ∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p := by
        refine Finset.sum_congr ?_ fun p hp => ?_
        · ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.two_le, hle⟩, hp⟩
          · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩
        · have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
      rw [hsplit, hprime_eq, add_sub_cancel_left]
    have hdefect : ‖(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
        (∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p)‖ ≤
        2 * t ^ σ₁ * (Real.log ((Q : ℝ) * t + 2)) ^ 2 := by
      rw [hdiff_eq]
      have hnorm :
          ‖∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => ¬ n.Prime),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
          ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => ¬ n.Prime),
                ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun n => ¬ n.Prime),
                ArithmeticFunction.vonMangoldt n := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
      have hsqrt_le : Real.sqrt t ≤ t ^ σ₁ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hσ₁_ge_half
      have hlog_le : Real.log (2 * t) ≤ 2 * (Real.log ((Q : ℝ) * t + 2)) ^ 2 := by
        have hQt : t ≤ (Q : ℝ) * t := le_mul_of_one_le_left (by linarith) hQ1
        have h1 : Real.log (2 * t) ≤ Real.log (((Q : ℝ) * t + 2) ^ 2) :=
          Real.log_le_log (by linarith) (by nlinarith)
        rw [Real.log_pow] at h1
        have : Real.log ((Q : ℝ) * t + 2) ≤ (Real.log ((Q : ℝ) * t + 2)) ^ 2 := by nlinarith
        push_cast at h1; linarith
      calc _ ≤ Real.sqrt t * Real.log (2 * t) := hnorm.trans (sum_nonprime_vonMangoldt_le ht)
        _ ≤ t ^ σ₁ * (2 * (Real.log ((Q : ℝ) * t + 2)) ^ 2) :=
            mul_le_mul hsqrt_le hlog_le (Real.log_nonneg (by linarith)) (by positivity)
        _ = 2 * t ^ σ₁ * (Real.log ((Q : ℝ) * t + 2)) ^ 2 := by ring
    have htri : (∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p) -
          (if χ = 1 then (t : ℂ) else 0) =
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
          (if χ = 1 then (t : ℂ) else 0)) -
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
          (∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p)) := by ring
    rw [htri]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ C₀ * t ^ σ₁ * (Real.log ((Q : ℝ) * t + 2)) ^ 2 +
            2 * t ^ σ₁ * (Real.log ((Q : ℝ) * t + 2)) ^ 2 := add_le_add hψ hdefect
      _ = C₁ * t ^ σ₁ * (Real.log ((Q : ℝ) * t + 2)) ^ 2 := by dsimp [C₁]; ring
  -- Now apply Abel partial summation to pass from `θ(x, χ)` to `π(x, χ)`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (2 * C₁ + 3) / Real.log 2
  have hC_pos : 0 < C := div_pos (by positivity) hlog2_pos
  refine ⟨C, hC_pos, fun Q _ χ x hx => ?_⟩
  set N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  set L : ℝ := Real.log ((Q : ℝ) * x + 2)
  have hL_gt1 : 1 < L := one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) (by nlinarith))
  have hxσ₁_ge1 : (1 : ℝ) ≤ x ^ σ₁ := Real.one_le_rpow (by linarith) hσ₁_pos.le
  set M : ℝ := C₁ * x ^ σ₁ * L ^ 2
  have hM_pos : 0 < M := by positivity
  let a : ℕ → ℂ := fun n => if n.Prime then (Real.log (n : ℝ) : ℂ) * χ n else 0
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
  have hS_eq : ∀ n : ℕ, S n =
      ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * χ p := by
    intro n
    simp only [S, a, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.two_le, hle⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩
  let f : ℝ → ℂ := fun t => ((Real.log t)⁻¹ : ℂ)
  let f' : ℝ → ℂ := fun t => (-((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)
  have hf : ∀ t ∈ Set.Icc ((2 : ℕ) : ℝ) (N : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by push_cast at ht; linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hdR : HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t := by
      have hd := (Real.hasDerivAt_log ht0).inv hlog0
      convert hd using 1; field_simp [ht0, hlog0]
    simpa [f, f'] using hdR.ofReal_comp
  have hf' : ContinuousOn f' (Set.Icc ((2 : ℕ) : ℝ) (N : ℝ)) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by push_cast at ht; linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
    have hcontR : ContinuousAt (fun u : ℝ => -(u * (Real.log u) ^ 2)⁻¹) t := by
      fun_prop (disch := assumption)
    have hcontC : ContinuousAt f' t := by
      have heq : f' = fun u : ℝ => Complex.ofReal (-(u * (Real.log u) ^ 2)⁻¹) := by
        ext u; dsimp [f']; push_cast; rfl
      rw [heq]
      exact Complex.continuous_ofReal.continuousAt.comp hcontR
    exact hcontC.continuousWithinAt
  have habel := abel_summation_complex hN2 a hf hf'
  -- Express `∑_{p ∈ [2, N]} χ p = S N / log N + ∫_2^N S ⌊t⌋₊ / (t * log^2 t)`.
  have hsum_prime :
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ p) =
        S N * f (N : ℝ) + ∫ t in (2 : ℝ)..(N : ℝ), S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hsplit2 : (Finset.Icc 2 N).filter Nat.Prime =
        insert 2 ((Finset.Ioc 2 N).filter Nat.Prime) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, hN⟩, hp⟩
        rcases eq_or_lt_of_le h2 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hgt, hN⟩, hp⟩
      · rintro (rfl | ⟨⟨hgt, hN⟩, hp⟩)
        · exact ⟨⟨le_rfl, hN2⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hN⟩, hp⟩
    have h2_not : (2 : ℕ) ∉ (Finset.Ioc 2 N).filter Nat.Prime := by simp
    have hIoc_eq : ∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, χ p =
        ∑ n ∈ Finset.Ioc 2 N, a n * f (n : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime
      · have hlog0 : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        simp only [a, f, hp, ↓reduceIte]
        field_simp [hlog0]
      · simp [a, hp]
    have hS2 : S 2 * f ((2 : ℕ) : ℝ) = χ 2 := by
      rw [hS_eq 2]
      have h2set : (Finset.Icc 2 2).filter Nat.Prime = {2} := by decide
      rw [h2set, Finset.sum_singleton]
      have hlog0 : (Real.log (2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2_pos.ne'
      simp only [f, Nat.cast_ofNat]
      field_simp [hlog0]
    have hneg_int : -(∫ t in ((2 : ℕ) : ℝ)..(N : ℝ), S ⌊t⌋₊ * f' t) =
        ∫ t in (2 : ℝ)..(N : ℝ), S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [f']
      push_cast; ring
    rw [hsplit2, Finset.sum_insert h2_not, hIoc_eq, habel, hS2]
    linear_combination hneg_int
  -- Integrability of `S ⌊t⌋₊ / (t * log^2 t)` on `[2, N]`.
  have hint_S : IntervalIntegrable
      (fun t : ℝ => S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) volume 2 (N : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2N]
    let c : ℕ → ℂ := fun k => if k = 0 then 0 else a k
    have hSc : ∀ t : ℝ, S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ) =
        (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
      intro t
      have h1 : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S ⌊t⌋₊ := by
        have hsplit : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [c, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun k hk => by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [hk0]
      rw [h1, mul_comm]
    simp_rw [hSc]
    refine integrableOn_mul_sum_Icc c (by norm_num : (0 : ℝ) ≤ 2) ?_
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
    exact (Complex.continuous_ofReal.continuousAt.comp (by fun_prop (disch := assumption))).continuousWithinAt
  have hint_g2 : IntervalIntegrable (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) volume 2 (N : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h2N fun t ht => ?_
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hInt_g2 : (∫ t in (2 : ℝ)..(N : ℝ), (t * (Real.log t) ^ 2)⁻¹) ≤ 1 / Real.log 2 := by
    have hftc : (∫ t in (2 : ℝ)..(N : ℝ), (t * (Real.log t) ^ 2)⁻¹) =
        (-(Real.log (N : ℝ))⁻¹) - (-(Real.log 2)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(Real.log t)⁻¹) (fun t ht => ?_) hint_g2
      rw [Set.uIcc_of_le h2N] at ht
      have ht1 : (1 : ℝ) < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hd := ((Real.hasDerivAt_log ht0).inv hlog0).neg
      convert hd using 1; field_simp [ht0, hlog0]
    rw [hftc, one_div]
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    linarith [inv_pos.mpr hlogN_pos]
  -- Pointwise error bound `‖E(t)‖ ≤ M` for `t ∈ [2, N]`.
  have hE_le : ∀ t : ℝ, 2 ≤ t → t ≤ (N : ℝ) →
      ‖S ⌊t⌋₊ - (if χ = 1 then (t : ℂ) else 0)‖ ≤ M := by
    intro t ht2 htN
    rw [hS_eq ⌊t⌋₊]
    have ht_le_x : t ≤ x := htN.trans hN_le_x
    have h1 := htheta Q χ t ht2
    refine h1.trans ?_
    dsimp [M]
    have hlog_le : Real.log ((Q : ℝ) * t + 2) ≤ L :=
      Real.log_le_log (by positivity) (by gcongr)
    have hlog_nn : 0 ≤ Real.log ((Q : ℝ) * t + 2) := Real.log_nonneg (by nlinarith)
    have hpow : t ^ σ₁ ≤ x ^ σ₁ := Real.rpow_le_rpow (by linarith) ht_le_x hσ₁_pos.le
    gcongr
  -- Main-term identity for `∫_2^N 1 / log t = N / log N - 2 / log 2 + ∫_2^N t / (t * log^2 t)`.
  have hli_ibp : (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t) =
      (N : ℝ) / Real.log (N : ℝ) - 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..(N : ℝ), t * (t * (Real.log t) ^ 2)⁻¹ := by
    have hint1 : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc h2N fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hint2 : IntervalIntegrable (fun t : ℝ => t * (t * (Real.log t) ^ 2)⁻¹) volume 2 (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc h2N fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hden : t * (Real.log t) ^ 2 ≠ 0 :=
        mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hftc : (∫ t in (2 : ℝ)..(N : ℝ), (1 / Real.log t - t * (t * (Real.log t) ^ 2)⁻¹)) =
        (N : ℝ) / Real.log (N : ℝ) - 2 / Real.log 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => t / Real.log t) (fun t ht => ?_) (hint1.sub hint2)
      rw [Set.uIcc_of_le h2N] at ht
      have ht1 : (1 : ℝ) < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      refine ((hasDerivAt_id' t).fun_div (Real.hasDerivAt_log ht0) hlog0).congr_deriv ?_
      field_simp [ht0, hlog0]
    rw [intervalIntegral.integral_sub hint1 hint2] at hftc
    linarith
  have hli_tail : |∫ t in (N : ℝ)..x, 1 / Real.log t| ≤ 1 / Real.log 2 := by
    have hpt : ∀ t ∈ Set.uIoc (N : ℝ) x, ‖(1 : ℝ) / Real.log t‖ ≤ 1 / Real.log 2 := by
      intro t ht
      rw [Set.uIoc_of_le hN_le_x] at ht
      have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith [ht.1])
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (hlog2_pos.trans_le hlogt_ge))]
      exact one_div_le_one_div_of_le hlog2_pos hlogt_ge
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hbd
    have hlen : |x - (N : ℝ)| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hN_le_x)]; linarith
    calc |∫ t in (N : ℝ)..x, 1 / Real.log t| ≤ (1 / Real.log 2) * |x - (N : ℝ)| := hbd
      _ ≤ (1 / Real.log 2) * 1 := by gcongr
      _ = 1 / Real.log 2 := mul_one _
  have hli_split : (∫ t in (2 : ℝ)..x, 1 / Real.log t) =
      (∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t) + ∫ t in (N : ℝ)..x, 1 / Real.log t := by
    have hint : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
        IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
      intro a b ha hab
      refine ContinuousOn.intervalIntegrable_of_Icc hab fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint 2 (N : ℝ) le_rfl h2N) (hint (N : ℝ) x h2N hN_le_x)).symm
  -- Combine into unified error decomposition for both `χ = 1` and `χ ≠ 1`.
  have hint_main : IntervalIntegrable
      (fun t : ℝ => (if χ = 1 then (t : ℂ) else 0) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ))
      volume 2 (N : ℝ) := by
    by_cases hχ1 : χ = 1
    · simp only [hχ1, ↓reduceIte]
      refine ContinuousOn.intervalIntegrable_of_Icc h2N fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hden : t * (Real.log t) ^ 2 ≠ 0 :=
        mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
      exact (Complex.continuous_ofReal.continuousAt.mul
        (Complex.continuous_ofReal.continuousAt.comp (by fun_prop (disch := assumption)))).continuousWithinAt
    · simp [hχ1]
  have hint_err_le :
      ‖∫ t in (2 : ℝ)..(N : ℝ),
        (S ⌊t⌋₊ - (if χ = 1 then (t : ℂ) else 0)) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤
      M / Real.log 2 := by
    have hpt : ∀ t ∈ Set.Ioc (2 : ℝ) (N : ℝ),
        ‖(S ⌊t⌋₊ - (if χ = 1 then (t : ℂ) else 0)) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤
          M * (t * (Real.log t) ^ 2)⁻¹ := by
      intro t ht
      have hden_pos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos (by linarith [ht.1]) (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden_pos)]
      exact mul_le_mul_of_nonneg_right (hE_le t ht.1.le ht.2) (inv_nonneg.mpr hden_pos.le)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le h2N (ae_of_all _ hpt)
      (hint_g2.const_mul M)
    rw [intervalIntegral.integral_const_mul] at hbd
    calc _ ≤ M * (1 / Real.log 2) := hbd.trans (mul_le_mul_of_nonneg_left hInt_g2 hM_pos.le)
      _ = M / Real.log 2 := by ring
  have hhead_le :
      ‖(S N - (if χ = 1 then ((N : ℝ) : ℂ) else 0)) * f (N : ℝ)‖ ≤ M / Real.log 2 := by
    have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2N
    have hlogN_pos : 0 < Real.log (N : ℝ) := hlog2_pos.trans_le hlogN_ge
    rw [norm_mul]
    dsimp only [f]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogN_pos]
    calc ‖S N - (if χ = 1 then ((N : ℝ) : ℂ) else 0)‖ * (Real.log (N : ℝ))⁻¹
        ≤ M * (Real.log (N : ℝ))⁻¹ := by
          have hEN := hE_le (N : ℝ) h2N le_rfl
          rw [Nat.floor_natCast] at hEN
          exact mul_le_mul_of_nonneg_right hEN (inv_nonneg.mpr hlogN_pos.le)
      _ ≤ M * (Real.log 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hlog2_pos hlogN_ge) hM_pos.le
      _ = M / Real.log 2 := by rw [div_eq_mul_inv]
  rw [hsum_prime]
  by_cases hχ1 : χ = 1
  · simp only [hχ1, ↓reduceIte] at hint_main hint_err_le hhead_le ⊢
    have hliC : ((∫ t in (2 : ℝ)..(N : ℝ), 1 / Real.log t : ℝ) : ℂ) =
        ((N : ℝ) : ℂ) * f (N : ℝ) - ((2 / Real.log 2 : ℝ) : ℂ) +
          ∫ t in (2 : ℝ)..(N : ℝ), ((t : ℂ) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) := by
      rw [hli_ibp, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
        ← intervalIntegral.integral_ofReal]
      dsimp only [f]
      have hcongr : (∫ t in (2 : ℝ)..(N : ℝ), (((t * (t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ))) =
          ∫ t in (2 : ℝ)..(N : ℝ), (t : ℂ) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ) :=
        intervalIntegral.integral_congr fun t _ => by rw [Complex.ofReal_mul]
      rw [hcongr, div_eq_mul_inv]
    have hdiff_int :
        (∫ t in (2 : ℝ)..(N : ℝ), S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) -
          (∫ t in (2 : ℝ)..(N : ℝ), (t : ℂ) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) =
        ∫ t in (2 : ℝ)..(N : ℝ), (S ⌊t⌋₊ - (t : ℂ)) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_sub hint_S hint_main]
      refine intervalIntegral.integral_congr fun t _ => by ring
    have hdecomp :
        (S N * f (N : ℝ) + ∫ t in (2 : ℝ)..(N : ℝ), S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) -
          ((∫ t in (2 : ℝ)..x, 1 / Real.log t : ℝ) : ℂ) =
        (S N - ((N : ℝ) : ℂ)) * f (N : ℝ) +
          (∫ t in (2 : ℝ)..(N : ℝ), (S ⌊t⌋₊ - (t : ℂ)) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)) +
          (((2 / Real.log 2 : ℝ) : ℂ) - ((∫ t in (N : ℝ)..x, 1 / Real.log t : ℝ) : ℂ)) := by
      rw [hli_split, Complex.ofReal_add, hliC, ← hdiff_int]; ring
    rw [hdecomp]
    have hconst_le : ‖((2 / Real.log 2 : ℝ) : ℂ) - ((∫ t in (N : ℝ)..x, 1 / Real.log t : ℝ) : ℂ)‖ ≤
        (3 / Real.log 2) * x ^ σ₁ * L ^ 2 := by
      have h1 : ‖((2 / Real.log 2 : ℝ) : ℂ) - ((∫ t in (N : ℝ)..x, 1 / Real.log t : ℝ) : ℂ)‖ ≤
          3 / Real.log 2 := by
        calc _ ≤ ‖((2 / Real.log 2 : ℝ) : ℂ)‖ + ‖((∫ t in (N : ℝ)..x, 1 / Real.log t : ℝ) : ℂ)‖ :=
              norm_sub_le _ _
          _ = 2 / Real.log 2 + |∫ t in (N : ℝ)..x, 1 / Real.log t| := by
              rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (div_pos (by norm_num) hlog2_pos)]
          _ ≤ 2 / Real.log 2 + 1 / Real.log 2 := by linarith [hli_tail]
          _ = 3 / Real.log 2 := by ring
      have hge1 : (1 : ℝ) ≤ x ^ σ₁ * L ^ 2 := by nlinarith
      calc _ ≤ 3 / Real.log 2 := h1
        _ = (3 / Real.log 2) * 1 := (mul_one _).symm
        _ ≤ (3 / Real.log 2) * (x ^ σ₁ * L ^ 2) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
        _ = (3 / Real.log 2) * x ^ σ₁ * L ^ 2 := by ring
    calc ‖_ + _ + _‖
        ≤ ‖_ + _‖ + ‖((2 / Real.log 2 : ℝ) : ℂ) - ((∫ t in (N : ℝ)..x, 1 / Real.log t : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (‖(S N - ((N : ℝ) : ℂ)) * f (N : ℝ)‖ +
            ‖∫ t in (2 : ℝ)..(N : ℝ), (S ⌊t⌋₊ - (t : ℂ)) * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)‖) +
            ‖((2 / Real.log 2 : ℝ) : ℂ) - ((∫ t in (N : ℝ)..x, 1 / Real.log t : ℝ) : ℂ)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (M / Real.log 2 + M / Real.log 2) + (3 / Real.log 2) * x ^ σ₁ * L ^ 2 :=
          add_le_add (add_le_add hhead_le hint_err_le) hconst_le
      _ = C * x ^ σ₁ * L ^ 2 := by dsimp [C, M]; ring
  · simp only [hχ1, ↓reduceIte, sub_zero] at hint_err_le hhead_le ⊢
    calc ‖S N * f (N : ℝ) + ∫ t in (2 : ℝ)..(N : ℝ), S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)‖
        ≤ ‖S N * f (N : ℝ)‖ +
            ‖∫ t in (2 : ℝ)..(N : ℝ), S ⌊t⌋₊ * (((t * (Real.log t) ^ 2)⁻¹ : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ M / Real.log 2 + M / Real.log 2 := add_le_add hhead_le hint_err_le
      _ ≤ C * x ^ σ₁ * L ^ 2 := by
          have hC_ge : 2 * C₁ / Real.log 2 ≤ C := by
            dsimp [C]; exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
          have hEq : M / Real.log 2 + M / Real.log 2 = (2 * C₁ / Real.log 2) * x ^ σ₁ * L ^ 2 := by
            dsimp [M]; ring
          rw [hEq]
          gcongr

/-- **Primes in Arithmetic Progressions under `QRH σ₀`**:
Under `QRH σ₀`, there exists `C > 0` (depending only on `σ₀`) such that for ALL `Q ≥ 1`,
ALL `a` coprime to `Q`, and ALL `x ≥ 2`:
`|(∑ p ∈ (Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD Q]), 1) - (1 / φ(Q)) * ∫ t in 2..x, 1 / log t| ≤ C * x ^ ((1 + σ₀) / 2) * (log (Q * x + 2)) ^ 2`. -/
theorem qrh_prime_ap_sum {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (a : ℕ), Nat.Coprime a Q → ∀ (x : ℝ), 2 ≤ x →
      |(∑ _p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD Q]), (1 : ℝ)) -
        (1 / (Nat.totient Q : ℝ)) * (∫ t in (2 : ℝ)..x, 1 / Real.log t)| ≤
        C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := qrh_prime_char_sum hQRH
  refine ⟨C, hC_pos, fun Q _ a hcop x hx => ?_⟩
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hφ_pos : 0 < Q.totient := Nat.totient_pos.mpr hQ_pos
  have hφ_posR : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast hφ_pos
  have hφ_neC : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ_pos.ne'
  have ha_unit : IsUnit ((a : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime a Q).mpr hcop
  -- Character orthogonality identity.
  have horth : ∀ p : ℕ,
      (∑ χ : DirichletCharacter ℂ Q, χ ((a : ZMod Q)⁻¹) * χ (p : ZMod Q)) =
        if p ≡ a [MOD Q] then (Q.totient : ℂ) else 0 := by
    intro p
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (p : ZMod Q)]
    have hiff : (a : ZMod Q) = (p : ZMod Q) ↔ p ≡ a [MOD Q] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    simp [hiff]
  have hAP_eq :
      ((∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD Q]), (1 : ℝ) : ℝ) : ℂ) =
      (1 / (Q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ Q,
          χ ((a : ZMod Q)⁻¹) * (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) := by
    have hswap :
        ∑ χ : DirichletCharacter ℂ Q,
          χ ((a : ZMod Q)⁻¹) * (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) =
        ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
          ∑ χ : DirichletCharacter ℂ Q, χ ((a : ZMod Q)⁻¹) * χ (p : ZMod Q) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    simp_rw [horth]
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    field_simp [hφ_neC]
  have hmain_eq :
      (((1 / (Q.totient : ℝ)) * (∫ t in (2 : ℝ)..x, 1 / Real.log t) : ℝ) : ℂ) =
      (1 / (Q.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ Q,
          χ ((a : ZMod Q)⁻¹) * (if χ = 1 then ((∫ t in (2 : ℝ)..x, 1 / Real.log t : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ Q)]
    · have hinv_unit : IsUnit ((a : ZMod Q)⁻¹) := by
        obtain ⟨u, hu⟩ := ha_unit
        rw [← hu]
        have : ((u : ZMod Q)⁻¹) = ((u⁻¹ : (ZMod Q)ˣ) : ZMod Q) := by simp
        rw [this]
        exact (u⁻¹).isUnit
      have h1_val : (1 : DirichletCharacter ℂ Q) ((a : ZMod Q)⁻¹) = 1 :=
        MulChar.one_apply hinv_unit
      simp [h1_val]
    · intro χ _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have habs_eq :
      |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD Q]), (1 : ℝ)) -
        (1 / (Q.totient : ℝ)) * (∫ t in (2 : ℝ)..x, 1 / Real.log t)| =
      ‖((∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD Q]), (1 : ℝ) : ℝ) : ℂ) -
        (((1 / (Q.totient : ℝ)) * (∫ t in (2 : ℝ)..x, 1 / Real.log t) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_eq, hAP_eq, hmain_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one,
    Complex.norm_natCast]
  have hcard : (Fintype.card (DirichletCharacter ℂ Q) : ℝ) = (Q.totient : ℝ) := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  calc (1 / (Q.totient : ℝ)) *
        ‖∑ χ : DirichletCharacter ℂ Q,
          (χ ((a : ZMod Q)⁻¹) * (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) -
           χ ((a : ZMod Q)⁻¹) * (if χ = 1 then ((∫ t in (2 : ℝ)..x, 1 / Real.log t : ℝ) : ℂ) else 0))‖
      ≤ (1 / (Q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ Q,
            ‖χ ((a : ZMod Q)⁻¹) *
              ((∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) -
                (if χ = 1 then ((∫ t in (2 : ℝ)..x, 1 / Real.log t : ℝ) : ℂ) else 0))‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun χ _ => by rw [mul_sub]
    _ ≤ (1 / (Q.totient : ℝ)) *
          ∑ _χ : DirichletCharacter ℂ Q,
            (C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2) := by
        gcongr with χ _
        rw [norm_mul]
        calc ‖χ ((a : ZMod Q)⁻¹)‖ *
              ‖(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, χ p) -
                (if χ = 1 then ((∫ t in (2 : ℝ)..x, 1 / Real.log t : ℝ) : ℂ) else 0)‖
            ≤ 1 * (C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2) :=
              mul_le_mul (χ.norm_le_one _) (hC Q χ x hx) (norm_nonneg _) zero_le_one
          _ = C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2 := one_mul _
    _ = (1 / (Q.totient : ℝ)) * ((Fintype.card (DirichletCharacter ℂ Q) : ℝ) *
          (C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = C * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2 := by
        rw [hcard]; field_simp [hφ_posR.ne']

/-- **Harmonic Prime Window Sum under `QRH σ₀`**:
Under `QRH σ₀`, letting `σ₁ = (1 + σ₀) / 2`, there exists `C > 0` (depending only on `σ₀`)
such that for ALL `2 ≤ A < B`:
`|(∑ p ∈ (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, 1 / p) - log (log B / log A)| ≤ C * (A ^ (σ₁ - 1) * (log (2 * A)) ^ 2 + 1 / A)`. -/
theorem qrh_harmonic_prime_window {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ (A B : ℝ), 2 ≤ A → A < B →
      |(∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log B / Real.log A)| ≤
        C * (A ^ ((1 + σ₀) / 2 - 1) * (Real.log (2 * A)) ^ 2 + 1 / A) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  set γ : ℝ := (1 - σ₁) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  set α : ℝ := γ / 2
  have hα_pos : 0 < α := half_pos hγ_pos
  obtain ⟨C_π, hC_π_pos, hC_π⟩ := qrh_prime_char_sum hQRH
  set K_log : ℝ := (1 + 1 / α) ^ 2
  have hK_log_pos : 0 < K_log := by positivity
  set C_err : ℝ := (2 + 1 / γ) * C_π * K_log * (2 : ℝ) ^ (1 - σ₁)
  set C_bdry : ℝ := 4 / Real.log 2
  set C : ℝ := max C_err C_bdry
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (by norm_num) hlog2_pos) (le_max_right _ _)
  refine ⟨C, hC_pos, fun A B hA2 hAB => ?_⟩
  set A₀ : ℕ := ⌊A⌋₊
  set B₀ : ℕ := ⌊B⌋₊
  have hA₀_ge2 : 2 ≤ A₀ := Nat.le_floor hA2
  have hA₀_le_B₀ : A₀ ≤ B₀ := Nat.floor_mono hAB.le
  have hA₀R_ge2 : (2 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀_ge2
  have hA₀R_le_B₀R : (A₀ : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hA₀_le_B₀
  have hA₀_le_A : (A₀ : ℝ) ≤ A := Nat.floor_le (by linarith)
  have hA_lt_A₀1 : A < (A₀ : ℝ) + 1 := Nat.lt_floor_add_one A
  have hB₀_le_B : (B₀ : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hB_lt_B₀1 : B < (B₀ : ℝ) + 1 := Nat.lt_floor_add_one B
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hA₀_pos : (0 : ℝ) < (A₀ : ℝ) := by linarith
  have hB₀_pos : (0 : ℝ) < (B₀ : ℝ) := by linarith
  have hA_div2_le_A₀ : A / 2 ≤ (A₀ : ℝ) := by linarith
  -- Define `a`, `S` (= `π`), `li`, and `E = π - li`.
  let a : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
  let li : ℝ → ℝ := fun t => ∫ u in (2 : ℝ)..t, 1 / Real.log u
  have hS_eq : ∀ n : ℕ, S n = ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1 : ℝ) := by
    intro n
    simp only [S, a, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.two_le, hle⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨⟨hp.one_le, hle⟩, hp⟩
  -- Error bound `|S ⌊t⌋₊ - li t| ≤ C_π * t ^ σ₁ * (Real.log (2 * t)) ^ 2` for `t ≥ 2`.
  have hE_bound : ∀ t : ℝ, 2 ≤ t → |S ⌊t⌋₊ - li t| ≤ C_π * t ^ σ₁ * (Real.log (2 * t)) ^ 2 := by
    intro t ht
    have h1 := hC_π 1 (1 : DirichletCharacter ℂ 1) t ht
    have hsumC : (∑ p ∈ (Finset.Icc 2 ⌊t⌋₊).filter Nat.Prime, (1 : DirichletCharacter ℂ 1) p) =
        ((S ⌊t⌋₊ : ℝ) : ℂ) := by
      rw [hS_eq ⌊t⌋₊, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : (p : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
      simp [h1]
    rw [hsumC] at h1
    simp only [↓reduceIte, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Nat.cast_one, one_mul] at h1
    refine h1.trans ?_
    have hlog_le : Real.log (t + 2) ≤ Real.log (2 * t) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    gcongr
  -- Log-growth comparison: for `t ≥ A₀`, `(log (2t))^2 ≤ K_log * (log (2 A₀))^2 * (t / A₀)^γ`.
  have hlog_ratio : ∀ t : ℝ, (A₀ : ℝ) ≤ t →
      (Real.log (2 * t)) ^ 2 ≤ K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * (t / (A₀ : ℝ)) ^ γ := by
    intro t ht
    have hu1 : (1 : ℝ) ≤ t / (A₀ : ℝ) := (one_le_div hA₀_pos).mpr ht
    have hlog2A₀_gt1 : 1 < Real.log (2 * (A₀ : ℝ)) :=
      one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) (by linarith))
    have hu_α_ge1 : (1 : ℝ) ≤ (t / (A₀ : ℝ)) ^ α := Real.one_le_rpow hu1 hα_pos.le
    have hlog_split : Real.log (2 * t) = Real.log (2 * (A₀ : ℝ)) + Real.log (t / (A₀ : ℝ)) := by
      rw [← Real.log_mul (by linarith) (div_pos (by linarith) hA₀_pos).ne']
      congr 1; field_simp [hA₀_pos.ne']
    have hlog_u := real_log_le_inv_mul_rpow hu1 hα_pos
    have hlin : Real.log (2 * t) ≤ (1 + 1 / α) * Real.log (2 * (A₀ : ℝ)) * (t / (A₀ : ℝ)) ^ α := by
      calc Real.log (2 * t) = Real.log (2 * (A₀ : ℝ)) + Real.log (t / (A₀ : ℝ)) := hlog_split
        _ ≤ Real.log (2 * (A₀ : ℝ)) * 1 + Real.log (2 * (A₀ : ℝ)) * ((1 / α) * (t / (A₀ : ℝ)) ^ α) := by
            have h1 : Real.log (t / (A₀ : ℝ)) ≤ Real.log (2 * (A₀ : ℝ)) * ((1 / α) * (t / (A₀ : ℝ)) ^ α) :=
              hlog_u.trans (le_mul_of_one_le_left (by positivity) hlog2A₀_gt1.le)
            linarith
        _ ≤ Real.log (2 * (A₀ : ℝ)) * (t / (A₀ : ℝ)) ^ α +
              Real.log (2 * (A₀ : ℝ)) * ((1 / α) * (t / (A₀ : ℝ)) ^ α) := by
            gcongr
        _ = (1 + 1 / α) * Real.log (2 * (A₀ : ℝ)) * (t / (A₀ : ℝ)) ^ α := by ring
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlin 2
    calc (Real.log (2 * t)) ^ 2
        ≤ ((1 + 1 / α) * Real.log (2 * (A₀ : ℝ)) * (t / (A₀ : ℝ)) ^ α) ^ 2 := hsq
      _ = K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * ((t / (A₀ : ℝ)) ^ α) ^ 2 := by
          dsimp [K_log]; ring
      _ = K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * (t / (A₀ : ℝ)) ^ γ := by
          congr 1
          rw [← Real.rpow_natCast ((t / (A₀ : ℝ)) ^ α) 2, ← Real.rpow_mul (by positivity)]
          congr 1; dsimp [α]; ring
  -- Step 1: Apply Abel partial summation on `[A₀, B₀]` with `f(t) = t⁻¹`.
  have habel := abel_summation_real hA₀_le_B₀ a (f := fun t : ℝ => t⁻¹) (f' := fun t : ℝ => -(t ^ 2)⁻¹)
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ((hasDerivAt_id' t).fun_inv ht0).congr_deriv ?_
      simp [div_eq_mul_inv])
    (fun t ht => by
      have hsq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)))
  have hLHS_eq :
      ∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        S B₀ / (B₀ : ℝ) - S A₀ / (A₀ : ℝ) + ∫ t in (A₀ : ℝ)..(B₀ : ℝ), S ⌊t⌋₊ / t ^ 2 := by
    have h1 : ∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ n ∈ Finset.Ioc A₀ B₀, a n * (n : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => by dsimp [a]; split_ifs <;> simp [one_div]
    have h2 : -(∫ t in (A₀ : ℝ)..(B₀ : ℝ), S ⌊t⌋₊ * -(t ^ 2)⁻¹) =
        ∫ t in (A₀ : ℝ)..(B₀ : ℝ), S ⌊t⌋₊ / t ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [h1, habel, div_eq_mul_inv, div_eq_mul_inv]
    linarith
  -- Step 2: Integration by parts for `li`: `li B₀ / B₀ - li A₀ / A₀ + ∫_{A₀}^{B₀} li t / t^2 = log(log B₀ / log A₀)`.
  have hli_deriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt li (1 / Real.log t) t := by
    intro t ht
    have hint : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume 2 t := by
      refine ContinuousOn.intervalIntegrable_of_Icc ht fun u hu => ?_
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hlog0 : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hcont : ContinuousAt (fun u : ℝ => 1 / Real.log u) t := by
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      fun_prop (disch := assumption)
    have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => 1 / Real.log u) (𝓝 t) volume :=
      (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hli_cont : ContinuousOn li (Set.Icc (A₀ : ℝ) (B₀ : ℝ)) :=
    fun t ht => (hli_deriv t (hA₀R_ge2.trans ht.1)).continuousAt.continuousWithinAt
  have hint_li : IntervalIntegrable (fun t : ℝ => li t / t ^ 2) volume (A₀ : ℝ) (B₀ : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hA₀R_le_B₀R ?_
    exact hli_cont.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])
  have hint_1tlog : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) volume u v := by
    intro u v hu huv
    refine ContinuousOn.intervalIntegrable_of_Icc huv fun t ht => ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hInt_1tlog : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      (∫ t in u..v, 1 / (t * Real.log t)) = Real.log (Real.log v / Real.log u) := by
    intro u v hu huv
    have hlog_u : 0 < Real.log u := Real.log_pos (by linarith)
    have hlog_v : 0 < Real.log v := Real.log_pos (by linarith)
    rw [Real.log_div hlog_v.ne' hlog_u.ne']
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.log (Real.log t)) (fun t ht => ?_) (hint_1tlog u v hu huv)
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd := (Real.hasDerivAt_log ht0).log hlog0
    convert hd using 1; field_simp [ht0, hlog0]
  have hli_main :
      li (B₀ : ℝ) / (B₀ : ℝ) - li (A₀ : ℝ) / (A₀ : ℝ) + ∫ t in (A₀ : ℝ)..(B₀ : ℝ), li t / t ^ 2 =
        Real.log (Real.log (B₀ : ℝ) / Real.log (A₀ : ℝ)) := by
    have hftc : (∫ t in (A₀ : ℝ)..(B₀ : ℝ), (1 / (t * Real.log t) - li t / t ^ 2)) =
        li (B₀ : ℝ) / (B₀ : ℝ) - li (A₀ : ℝ) / (A₀ : ℝ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => li t / t)
        (fun t ht => ?_) ((hint_1tlog _ _ hA₀R_ge2 hA₀R_le_B₀R).sub hint_li)
      rw [Set.uIcc_of_le hA₀R_le_B₀R] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      refine ((hli_deriv t (hA₀R_ge2.trans ht.1)).fun_div (hasDerivAt_id' t) ht0).congr_deriv ?_
      rw [sub_div, mul_one]
      congr 1
      field_simp [ht0, hlog0]
    rw [intervalIntegral.integral_sub (hint_1tlog _ _ hA₀R_ge2 hA₀R_le_B₀R) hint_li,
      hInt_1tlog _ _ hA₀R_ge2 hA₀R_le_B₀R] at hftc
    linarith
  -- Step 3: Integrability of `S ⌊t⌋₊ / t ^ 2` on `[A₀, B₀]`.
  have hint_S : IntervalIntegrable (fun t : ℝ => S ⌊t⌋₊ / t ^ 2) volume (A₀ : ℝ) (B₀ : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hA₀R_le_B₀R]
    let c : ℕ → ℝ := fun k => if k = 0 then 0 else a k
    have hSc : ∀ t : ℝ, S ⌊t⌋₊ / t ^ 2 = (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
      intro t
      have h1 : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S ⌊t⌋₊ := by
        have hsplit : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [c, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun k hk => by
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [hk0]
      rw [h1, div_eq_mul_inv, mul_comm]
    simp_rw [hSc]
    refine integrableOn_mul_sum_Icc c hA₀_pos.le ?_
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have hsq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  -- Step 4: Bound boundary error terms `|E(B₀)| / B₀` and `|E(A₀)| / A₀`, plus `∫ |E(t)| / t^2`.
  have hE_div_t : ∀ t : ℝ, (A₀ : ℝ) ≤ t →
      |S ⌊t⌋₊ - li t| / t ≤ C_π * K_log * (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := hA₀_pos.trans_le ht
    have h1 := hE_bound t (hA₀R_ge2.trans ht)
    have h2 := hlog_ratio t ht
    have hpow_le : t ^ σ₁ / t * (t / (A₀ : ℝ)) ^ γ ≤ (A₀ : ℝ) ^ (σ₁ - 1) := by
      rw [Real.div_rpow ht_pos.le hA₀_pos.le]
      have hts : t ^ σ₁ / t = t ^ (σ₁ - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos, sub_eq_add_neg]
      rw [hts]
      have hcomb : t ^ (σ₁ - 1) * (t ^ γ / (A₀ : ℝ) ^ γ) = t ^ (-γ) * (A₀ : ℝ) ^ (-γ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hA₀_pos.le, ← mul_assoc, ← Real.rpow_add ht_pos]
        congr 2; dsimp [γ]; ring
      rw [hcomb]
      calc t ^ (-γ) * (A₀ : ℝ) ^ (-γ)
          ≤ (A₀ : ℝ) ^ (-γ) * (A₀ : ℝ) ^ (-γ) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hA₀_pos ht (neg_nonpos.mpr hγ_pos.le))
              (Real.rpow_nonneg hA₀_pos.le _)
        _ = (A₀ : ℝ) ^ (-γ + -γ) := (Real.rpow_add hA₀_pos _ _).symm
        _ = (A₀ : ℝ) ^ (σ₁ - 1) := by congr 1; dsimp [γ]; ring
    calc |S ⌊t⌋₊ - li t| / t
        ≤ (C_π * t ^ σ₁ * (Real.log (2 * t)) ^ 2) / t := div_le_div_of_nonneg_right h1 ht_pos.le
      _ ≤ (C_π * t ^ σ₁ * (K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * (t / (A₀ : ℝ)) ^ γ)) / t := by
          gcongr
      _ = C_π * K_log * (t ^ σ₁ / t * (t / (A₀ : ℝ)) ^ γ) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
          ring
      _ ≤ C_π * K_log * (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by gcongr
  have hE_B₀ : |S B₀ - li (B₀ : ℝ)| / (B₀ : ℝ) ≤
      C_π * K_log * (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
    simpa [Nat.floor_natCast] using hE_div_t (B₀ : ℝ) hA₀R_le_B₀R
  have hE_A₀ : |S A₀ - li (A₀ : ℝ)| / (A₀ : ℝ) ≤
      C_π * K_log * (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
    simpa [Nat.floor_natCast] using hE_div_t (A₀ : ℝ) le_rfl
  have hE_int : |∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2| ≤
      (1 / γ) * C_π * K_log * (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
    set M_I : ℝ := C_π * K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * (A₀ : ℝ) ^ (-γ)
    have hM_I_nn : 0 ≤ M_I := by positivity
    have hint_dom : IntervalIntegrable (fun t : ℝ => M_I * t ^ (-1 - γ)) volume (A₀ : ℝ) (B₀ : ℝ) := by
      refine (ContinuousOn.intervalIntegrable_of_Icc hA₀R_le_B₀R ?_).const_mul M_I
      refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
      linarith [ht.1]
    have hpt : ∀ t ∈ Set.Ioc (A₀ : ℝ) (B₀ : ℝ),
        ‖(S ⌊t⌋₊ - li t) / t ^ 2‖ ≤ M_I * t ^ (-1 - γ) := by
      intro t ht
      have ht_pos : 0 < t := hA₀_pos.trans ht.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos 2)]
      have h1 := hE_bound t (hA₀R_ge2.trans ht.1.le)
      have h2 := hlog_ratio t ht.1.le
      have hexp : t ^ σ₁ * (t / (A₀ : ℝ)) ^ γ / t ^ 2 = (A₀ : ℝ) ^ (-γ) * t ^ (-1 - γ) := by
        rw [Real.div_rpow ht_pos.le hA₀_pos.le,
          show t ^ 2 = t ^ (2 : ℝ) by norm_cast]
        rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hA₀_pos.le, ← Real.rpow_neg ht_pos.le]
        have hmul : t ^ σ₁ * (t ^ γ * (A₀ : ℝ) ^ (-γ)) * t ^ (-(2 : ℝ)) =
            (A₀ : ℝ) ^ (-γ) * (t ^ σ₁ * t ^ γ * t ^ (-(2 : ℝ))) := by ring
        rw [hmul, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        congr 2; dsimp [γ]; ring
      calc |S ⌊t⌋₊ - li t| / t ^ 2
          ≤ (C_π * t ^ σ₁ * (Real.log (2 * t)) ^ 2) / t ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg t)
        _ ≤ (C_π * t ^ σ₁ * (K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * (t / (A₀ : ℝ)) ^ γ)) / t ^ 2 := by
            gcongr
        _ = C_π * K_log * (Real.log (2 * (A₀ : ℝ))) ^ 2 * (t ^ σ₁ * (t / (A₀ : ℝ)) ^ γ / t ^ 2) := by
            ring
        _ = M_I * t ^ (-1 - γ) := by rw [hexp]; dsimp [M_I]; ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le hA₀R_le_B₀R (ae_of_all _ hpt) hint_dom
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hbd
    have hint_eval : (∫ t in (A₀ : ℝ)..(B₀ : ℝ), t ^ (-1 - γ)) ≤ (1 / γ) * (A₀ : ℝ) ^ (-γ) := by
      have hne : -1 - γ ≠ -1 := by linarith
      have h0not : (0 : ℝ) ∉ Set.uIcc (A₀ : ℝ) (B₀ : ℝ) := by
        rw [Set.uIcc_of_le hA₀R_le_B₀R]; intro h0; linarith [h0.1]
      rw [integral_rpow (Or.inr ⟨hne, h0not⟩)]
      have hden : -1 - γ + 1 = -γ := by ring
      rw [hden, div_neg, sub_div, neg_sub]
      have hB_pos_pow : 0 < (B₀ : ℝ) ^ (-γ) / γ := div_pos (Real.rpow_pos_of_pos hB₀_pos _) hγ_pos
      have : (A₀ : ℝ) ^ (-γ) / γ = (1 / γ) * (A₀ : ℝ) ^ (-γ) := by ring
      linarith
    have hpow_comb : (A₀ : ℝ) ^ (-γ) * (A₀ : ℝ) ^ (-γ) = (A₀ : ℝ) ^ (σ₁ - 1) := by
      rw [← Real.rpow_add hA₀_pos]; congr 1; dsimp [γ]; ring
    calc |∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2|
        ≤ M_I * ((1 / γ) * (A₀ : ℝ) ^ (-γ)) :=
          hbd.trans (mul_le_mul_of_nonneg_left hint_eval hM_I_nn)
      _ = (1 / γ) * C_π * K_log * ((A₀ : ℝ) ^ (-γ) * (A₀ : ℝ) ^ (-γ)) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
          dsimp [M_I]; ring
      _ = (1 / γ) * C_π * K_log * (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 := by
          rw [hpow_comb]
  -- Step 5: Floor rounding error `|log(log B / log A) - log(log B₀ / log A₀)| ≤ (4 / log 2) / A`.
  have hbdry_err :
      |Real.log (Real.log B / Real.log A) - Real.log (Real.log (B₀ : ℝ) / Real.log (A₀ : ℝ))| ≤
        (4 / Real.log 2) * (1 / A) := by
    have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
    have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
    have hlogA₀ : 0 < Real.log (A₀ : ℝ) := Real.log_pos (by linarith)
    have hlogB₀ : 0 < Real.log (B₀ : ℝ) := Real.log_pos (by linarith)
    have hdiff_eq :
        Real.log (Real.log B / Real.log A) - Real.log (Real.log (B₀ : ℝ) / Real.log (A₀ : ℝ)) =
        Real.log (Real.log B / Real.log (B₀ : ℝ)) - Real.log (Real.log A / Real.log (A₀ : ℝ)) := by
      rw [Real.log_div hlogB.ne' hlogA.ne', Real.log_div hlogB₀.ne' hlogA₀.ne',
        Real.log_div hlogB.ne' hlogB₀.ne', Real.log_div hlogA.ne' hlogA₀.ne']
      ring
    rw [hdiff_eq, ← hInt_1tlog (B₀ : ℝ) B (hA₀R_ge2.trans hA₀R_le_B₀R) hB₀_le_B,
      ← hInt_1tlog (A₀ : ℝ) A hA₀R_ge2 hA₀_le_A]
    have hsmall : ∀ (u v : ℝ), (A₀ : ℝ) ≤ u → u ≤ v → v < u + 1 →
        |∫ t in u..v, 1 / (t * Real.log t)| ≤ (2 / Real.log 2) * (1 / A) := by
      intro u v hu huv hv1
      have hpt : ∀ t ∈ Set.uIoc u v, ‖(1 : ℝ) / (t * Real.log t)‖ ≤ 1 / ((A₀ : ℝ) * Real.log 2) := by
        intro t ht
        rw [Set.uIoc_of_le huv] at ht
        have ht_ge : (A₀ : ℝ) ≤ t := hu.trans ht.1.le
        have hlogt_ge : Real.log 2 ≤ Real.log t :=
          Real.log_le_log (by norm_num) (hA₀R_ge2.trans ht_ge)
        have hden_pos : 0 < t * Real.log t :=
          mul_pos (hA₀_pos.trans_le ht_ge) (hlog2_pos.trans_le hlogt_ge)
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hden_pos)]
        exact one_div_le_one_div_of_le (mul_pos hA₀_pos hlog2_pos)
          (mul_le_mul ht_ge hlogt_ge hlog2_pos.le (hA₀_pos.trans_le ht_ge).le)
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs] at hbd
      have hlen : |v - u| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
      have hA₀_inv : 1 / ((A₀ : ℝ) * Real.log 2) ≤ (2 / Real.log 2) * (1 / A) := by
        have h1 : 1 / ((A₀ : ℝ) * Real.log 2) ≤ 1 / ((A / 2) * Real.log 2) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hA_div2_le_A₀ hlog2_pos.le)
        have h2 : 1 / ((A / 2) * Real.log 2) = (2 / Real.log 2) * (1 / A) := by
          field_simp [hA_pos.ne', hlog2_pos.ne']
        linarith
      calc |∫ t in u..v, 1 / (t * Real.log t)| ≤ (1 / ((A₀ : ℝ) * Real.log 2)) * |v - u| := hbd
        _ ≤ (1 / ((A₀ : ℝ) * Real.log 2)) * 1 := by gcongr
        _ = 1 / ((A₀ : ℝ) * Real.log 2) := mul_one _
        _ ≤ (2 / Real.log 2) * (1 / A) := hA₀_inv
    calc |(_ : ℝ) - _| ≤ |∫ t in (B₀ : ℝ)..B, 1 / (t * Real.log t)| +
            |∫ t in (A₀ : ℝ)..A, 1 / (t * Real.log t)| := abs_sub _ _
      _ ≤ (2 / Real.log 2) * (1 / A) + (2 / Real.log 2) * (1 / A) :=
          add_le_add (hsmall _ _ hA₀R_le_B₀R hB₀_le_B hB_lt_B₀1)
            (hsmall _ _ le_rfl hA₀_le_A hA_lt_A₀1)
      _ = (4 / Real.log 2) * (1 / A) := by ring
  -- Step 6: Combine all pieces and convert `A₀` to `A`.
  have hdiff_int :
      (∫ t in (A₀ : ℝ)..(B₀ : ℝ), S ⌊t⌋₊ / t ^ 2) - (∫ t in (A₀ : ℝ)..(B₀ : ℝ), li t / t ^ 2) =
      ∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2 := by
    rw [← intervalIntegral.integral_sub hint_S hint_li]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have htotal_eq :
      (∑ p ∈ (Finset.Ioc A₀ B₀).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log B / Real.log A) =
      ((S B₀ - li (B₀ : ℝ)) / (B₀ : ℝ) - (S A₀ - li (A₀ : ℝ)) / (A₀ : ℝ) +
        ∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2) -
      (Real.log (Real.log B / Real.log A) - Real.log (Real.log (B₀ : ℝ) / Real.log (A₀ : ℝ))) := by
    rw [hLHS_eq, ← hli_main, ← hdiff_int]; ring
  have hA₀_to_A : (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2 ≤
      (2 : ℝ) ^ (1 - σ₁) * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) := by
    have hpow : (A₀ : ℝ) ^ (σ₁ - 1) ≤ (2 : ℝ) ^ (1 - σ₁) * A ^ (σ₁ - 1) := by
      calc (A₀ : ℝ) ^ (σ₁ - 1) ≤ (A / 2) ^ (σ₁ - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hA_div2_le_A₀ (by linarith)
        _ = A ^ (σ₁ - 1) / (2 : ℝ) ^ (σ₁ - 1) := Real.div_rpow hA_pos.le (by norm_num) _
        _ = (2 : ℝ) ^ (1 - σ₁) * A ^ (σ₁ - 1) := by
            rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (by norm_num)]
            congr 2; ring
    have hlog : (Real.log (2 * (A₀ : ℝ))) ^ 2 ≤ (Real.log (2 * A)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log (by linarith) (by linarith)) 2
    calc (A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2
        ≤ ((2 : ℝ) ^ (1 - σ₁) * A ^ (σ₁ - 1)) * (Real.log (2 * A)) ^ 2 :=
          mul_le_mul hpow hlog (sq_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (1 - σ₁) * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) := by ring
  rw [htotal_eq]
  have hmain_part :
      |(S B₀ - li (B₀ : ℝ)) / (B₀ : ℝ) - (S A₀ - li (A₀ : ℝ)) / (A₀ : ℝ) +
        ∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2| ≤
      C_err * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) := by
    have htri :
        |(S B₀ - li (B₀ : ℝ)) / (B₀ : ℝ) - (S A₀ - li (A₀ : ℝ)) / (A₀ : ℝ) +
          ∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2| ≤
        |S B₀ - li (B₀ : ℝ)| / (B₀ : ℝ) + |S A₀ - li (A₀ : ℝ)| / (A₀ : ℝ) +
          |∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2| := by
      have h1 := abs_add_le ((S B₀ - li (B₀ : ℝ)) / (B₀ : ℝ) - (S A₀ - li (A₀ : ℝ)) / (A₀ : ℝ))
        (∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2)
      have h2 := abs_sub ((S B₀ - li (B₀ : ℝ)) / (B₀ : ℝ)) ((S A₀ - li (A₀ : ℝ)) / (A₀ : ℝ))
      rw [abs_div, abs_of_pos hB₀_pos, abs_div, abs_of_pos hA₀_pos] at h2
      linarith
    calc _ ≤ (2 + 1 / γ) * C_π * K_log * ((A₀ : ℝ) ^ (σ₁ - 1) * (Real.log (2 * (A₀ : ℝ))) ^ 2) := by
          linarith [htri, hE_B₀, hE_A₀, hE_int]
      _ ≤ (2 + 1 / γ) * C_π * K_log *
            ((2 : ℝ) ^ (1 - σ₁) * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hA₀_to_A (by positivity)
      _ = C_err * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) := by dsimp [C_err]; ring
  calc |(_ : ℝ) - _|
      ≤ |(S B₀ - li (B₀ : ℝ)) / (B₀ : ℝ) - (S A₀ - li (A₀ : ℝ)) / (A₀ : ℝ) +
          ∫ t in (A₀ : ℝ)..(B₀ : ℝ), (S ⌊t⌋₊ - li t) / t ^ 2| +
        |Real.log (Real.log B / Real.log A) - Real.log (Real.log (B₀ : ℝ) / Real.log (A₀ : ℝ))| :=
        abs_sub _ _
    _ ≤ C_err * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) + C_bdry * (1 / A) :=
        add_le_add hmain_part hbdry_err
    _ ≤ C * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) + C * (1 / A) := by
        have h1 : C_err ≤ C := le_max_left _ _
        have h2 : C_bdry ≤ C := le_max_right _ _
        gcongr
    _ = C * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2 + 1 / A) := by ring

end PrimeSums

end GoldbachE9
