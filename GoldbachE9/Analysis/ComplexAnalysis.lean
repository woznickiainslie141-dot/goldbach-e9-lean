import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Complex Analysis Tools: Borel-Carathéodory, Hadamard Three-Circles, Perron Formula, and Mellin Inversion

This module formalizes four core complex-analytic tools needed for zero-free region / QRH bounds,
major arc estimates, and Type I / Mellin contour analysis:

1. **Borel-Carathéodory Theorem** (`borel_caratheodory`, `borel_caratheodory_deriv`, and sharp variants):
   Bounds on `‖f z - f z₀‖`, `‖f z‖`, and `‖deriv f z‖` on `Metric.closedBall z₀ r` in terms of
   `sup_{ζ ∈ closedBall z₀ R} Re f(ζ)`.
2. **Hadamard Three-Circles Theorem** (`hadamard_three_circles_annulus`, `hadamard_three_circles`):
   Log-convexity of circle maxima on an annulus and on a closed ball, proved via
   `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`.
3. **Truncated Perron Formula** (`perronIntegral`, `truncated_perron_single`,
   `truncated_perron_dirichlet`, `truncated_perron_finite_sum`):
   Explicit contour-shift bounds for the truncated Perron kernel `(2πi)⁻¹ ∫_{σ-iT}^{σ+iT} y^s / s ds`
   and the resulting truncated Perron formula for Dirichlet series and finite Dirichlet polynomials
   at half-integers `x = N + 1/2`.
4. **Smooth Mellin Inversion & Rapid Decay** (`mellinHat`, `mellinHat_rapid_decay`,
   `smooth_mellin_inversion_exact`, `smooth_mellin_inversion`):
   Rapid decay of the Mellin transform of compactly supported smooth functions on `(0, ∞)` and
   quantitative truncated Mellin inversion via Mathlib's Fourier inversion theorem.
-/

open scoped Real ComplexConjugate Topology FourierTransform Interval
open Complex Real MeasureTheory Filter Set Metric Finset

namespace GoldbachE9

/-! ## Section 1: Borel-Carathéodory Theorem -/

section BorelCaratheodory

private lemma norm_le_norm_two_mul_sub {M : ℝ} {z : ℂ} (hM : 0 < M) (hre : z.re ≤ M) :
    ‖z‖ ≤ ‖(2 : ℂ) * M - z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  suffices z.re * z.re ≤ (2 * M - z.re) * (2 * M - z.re) by
    simpa [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- Helper: if `h` is differentiable on `ball c ρ` (`0 < ρ`), `h c = 0`, and `(h ζ).re ≤ A` on
`ball c ρ`, then `‖deriv h c‖ ≤ 2 * A / ρ`. -/
private lemma norm_deriv_center_le_of_re_le {h : ℂ → ℂ} {c : ℂ} {ρ A : ℝ}
    (hρ : 0 < ρ) (hh : DifferentiableOn ℂ h (ball c ρ)) (hh0 : h c = 0)
    (hre : ∀ ζ ∈ ball c ρ, (h ζ).re ≤ A) :
    ‖deriv h c‖ ≤ 2 * A / ρ := by
  have hA0 : 0 ≤ A := by
    have := hre c (mem_ball_self hρ)
    simpa [hh0] using this
  -- Establish `‖deriv h c‖ ≤ 2 * (A + ε) / ρ` for every `ε > 0`, then send `ε → 0⁺`.
  suffices hε : ∀ ε : ℝ, 0 < ε → ‖deriv h c‖ ≤ 2 * (A + ε) / ρ by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hε' := hε (δ * ρ / 2) (by positivity)
    have hcalc : 2 * (A + δ * ρ / 2) / ρ = 2 * A / ρ + δ := by
      field_simp [hρ.ne']
    linarith
  intro ε hε
  set M' : ℝ := A + ε
  have hM' : 0 < M' := by positivity
  have hre' : ∀ ζ ∈ ball c ρ, (h ζ).re ≤ M' := fun ζ hζ => (hre ζ hζ).trans (by linarith)
  have hdenom : ∀ ζ ∈ ball c ρ, (2 : ℂ) * M' - h ζ ≠ 0 := by
    intro ζ hζ h0
    have hEq : h ζ = (2 : ℂ) * M' := (sub_eq_zero.mp h0).symm
    have h1 := hre' ζ hζ
    rw [hEq] at h1
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero] at h1
    linarith
  let w : ℂ → ℂ := fun ζ => h ζ / ((2 : ℂ) * M' - h ζ)
  have hw_diff : DifferentiableOn ℂ w (ball c ρ) :=
    hh.div (hh.const_sub _) hdenom
  have hw0 : w c = 0 := by simp [w, hh0]
  have hw_maps : MapsTo w (ball c ρ) (closedBall (w c) 1) := by
    intro ζ hζ
    rw [hw0, mem_closedBall_zero_iff]
    dsimp [w]
    rw [norm_div]
    exact div_le_one_of_le₀ (norm_le_norm_two_mul_sub hM' (hre' ζ hζ)) (norm_nonneg _)
  have hw_deriv_le : ‖deriv w c‖ ≤ 1 / ρ :=
    Complex.norm_deriv_le_div_of_mapsTo_ball hw_diff hw_maps hρ
  have hhd : HasDerivAt h (deriv h c) c :=
    hh.hasDerivAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hden_d : HasDerivAt (fun ζ => (2 : ℂ) * M' - h ζ) (-deriv h c) c :=
    hhd.const_sub _
  have hden_ne : (2 : ℂ) * M' - h c ≠ 0 := hdenom c (mem_ball_self hρ)
  have hwd : HasDerivAt w (deriv h c / ((2 : ℂ) * M')) c := by
    have hdiv := hhd.div hden_d hden_ne
    convert hdiv using 1
    rw [hh0, sub_zero, zero_mul, sub_zero, sq]
    have h2M : (2 : ℂ) * M' ≠ 0 := by
      exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hM'.ne')
    field_simp [h2M]
  have hw_eq : deriv w c = deriv h c / ((2 : ℂ) * M') := hwd.deriv
  rw [hw_eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hM'] at hw_deriv_le
  rw [div_le_iff₀ (by positivity)] at hw_deriv_le
  calc ‖deriv h c‖ ≤ 1 / ρ * (2 * M') := hw_deriv_le
    _ = 2 * M' / ρ := by ring

/-- **Borel-Carathéodory theorem (difference form)**:
If `f` is analytic on `Metric.closedBall z₀ R` (`0 < R`) and `(f ζ).re ≤ M` on `closedBall z₀ R`,
then for every `0 ≤ r < R` and every `z ∈ closedBall z₀ r`,
`‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re)`. -/
theorem borel_caratheodory_sub {f : ℂ → ℂ} {z₀ : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hf : AnalyticOn ℂ f (closedBall z₀ R))
    (hM : ∀ ζ ∈ closedBall z₀ R, (f ζ).re ≤ M)
    (hr0 : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hM0 : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hM z₀ (mem_closedBall_self hR.le))
  set w : ℂ := z - z₀
  have hw_le : ‖w‖ ≤ r := by simpa [w, dist_eq_norm] using mem_closedBall.mp hz
  have hw_ball : w ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact hw_le.trans_lt hrR
  let g : ℂ → ℂ := fun u => f (z₀ + u) - f z₀
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) := by
    have hf_diff : DifferentiableOn ℂ f (ball z₀ R) :=
      hf.differentiableOn.mono ball_subset_closedBall
    have hmaps : MapsTo (fun u : ℂ => z₀ + u) (ball (0 : ℂ) R) (ball z₀ R) := by
      intro u hu
      simpa [mem_ball_iff_norm] using hu
    exact (hf_diff.comp (differentiable_id.const_add z₀).differentiableOn hmaps).sub_const _
  have hg0 : g 0 = 0 := by simp [g]
  have hre_g : ∀ u ∈ ball (0 : ℂ) R, (g u).re ≤ M - (f z₀).re := by
    intro u hu
    have hu' : z₀ + u ∈ closedBall z₀ R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hu).le
    simpa [g] using sub_le_sub_right (hM (z₀ + u) hu') (f z₀).re
  have hgz : g w = f z - f z₀ := by simp [g, w]
  -- Prove for `M' = (M - (f z₀).re) + ε` with arbitrary `ε > 0`, then send `ε → 0⁺`.
  suffices hε : ∀ ε : ℝ, 0 < ε → ‖g w‖ ≤ (2 * r / (R - r)) * ((M - (f z₀).re) + ε) by
    rw [← hgz]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    by_cases hr_zero : r = 0
    · subst hr_zero
      have hw0 : w = 0 := norm_le_zero_iff.mp hw_le
      simp only [hw0, hg0, norm_zero, mul_zero, zero_div, zero_mul, zero_add]
      exact hδ.le
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hRr : 0 < R - r := sub_pos.mpr hrR
      have hε' := hε (δ * (R - r) / (2 * r)) (by positivity)
      have hcalc : (2 * r / (R - r)) * ((M - (f z₀).re) + δ * (R - r) / (2 * r)) =
          (2 * r / (R - r)) * (M - (f z₀).re) + δ := by
        field_simp [hRr.ne', hr_pos.ne']
      linarith
  intro ε hε
  set M' : ℝ := (M - (f z₀).re) + ε
  have hM' : 0 < M' := by positivity
  have hmaps_g : MapsTo g (ball (0 : ℂ) R) {u | u.re ≤ M'} := fun u hu =>
    (hre_g u hu).trans (by linarith)
  have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps_g hR hw_ball hg0
  have hRw : 0 < R - ‖w‖ := sub_pos.mpr (hw_le.trans_lt hrR)
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hmono : ‖w‖ / (R - ‖w‖) ≤ r / (R - r) := by
    rw [div_le_div_iff₀ hRw hRr]
    nlinarith [norm_nonneg w]
  calc ‖g w‖ ≤ 2 * M' * ‖w‖ / (R - ‖w‖) := hbc
    _ = 2 * M' * (‖w‖ / (R - ‖w‖)) := by ring
    _ ≤ 2 * M' * (r / (R - r)) := by gcongr
    _ = (2 * r / (R - r)) * M' := by ring

/-- **Borel-Carathéodory theorem**:
If `f` is analytic on `Metric.closedBall z₀ R` (`0 < R`) and `(f ζ).re ≤ M` on `closedBall z₀ R`,
then for every `0 < r < R` and every `z ∈ closedBall z₀ r`,
`‖f z‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) + ((R + r) / (R - r)) * ‖f z₀‖`. -/
theorem borel_caratheodory {f : ℂ → ℂ} {z₀ : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hf : AnalyticOn ℂ f (closedBall z₀ R))
    (hM : ∀ ζ ∈ closedBall z₀ R, (f ζ).re ≤ M)
    (hr0 : 0 < r) (hrR : r < R) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖f z‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) + ((R + r) / (R - r)) * ‖f z₀‖ := by
  have hsub := borel_caratheodory_sub hR hf hM hr0.le hrR hz
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have h1le : 1 ≤ (R + r) / (R - r) := by
    rw [le_div_iff₀ hRr]
    linarith
  calc ‖f z‖ ≤ ‖f z - f z₀‖ + ‖f z₀‖ := norm_le_norm_sub_add _ _
    _ ≤ (2 * r / (R - r)) * (M - (f z₀).re) + 1 * ‖f z₀‖ := by linarith
    _ ≤ (2 * r / (R - r)) * (M - (f z₀).re) + ((R + r) / (R - r)) * ‖f z₀‖ := by gcongr

/-- **Borel-Carathéodory theorem (zero at center)**:
If `f z₀ = 0`, then `‖f z‖ ≤ (2 * r / (R - r)) * M`. -/
theorem borel_caratheodory_zero {f : ℂ → ℂ} {z₀ : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hf : AnalyticOn ℂ f (closedBall z₀ R))
    (hM : ∀ ζ ∈ closedBall z₀ R, (f ζ).re ≤ M) (hf0 : f z₀ = 0)
    (hr0 : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖f z‖ ≤ (2 * r / (R - r)) * M := by
  have hsub := borel_caratheodory_sub hR hf hM hr0 hrR hz
  simpa [hf0] using hsub

/-- **Sharp Borel-Carathéodory derivative bound**:
For `0 ≤ r < R` and `z ∈ closedBall z₀ r`,
`‖deriv f z‖ ≤ (2 * (R + r) / (R - r) ^ 2) * (M - (f z₀).re)`. -/
theorem borel_caratheodory_deriv_sharp {f : ℂ → ℂ} {z₀ : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hf : AnalyticOn ℂ f (closedBall z₀ R))
    (hM : ∀ ζ ∈ closedBall z₀ R, (f ζ).re ≤ M)
    (hr0 : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖deriv f z‖ ≤ (2 * (R + r) / (R - r) ^ 2) * (M - (f z₀).re) := by
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hball_sub : ball z (R - r) ⊆ ball z₀ R := by
    intro ζ hζ
    rw [mem_ball] at hζ ⊢
    calc dist ζ z₀ ≤ dist ζ z + dist z z₀ := dist_triangle _ _ _
      _ < (R - r) + r := add_lt_add_of_lt_of_le hζ (mem_closedBall.mp hz)
      _ = R := by ring
  let h : ℂ → ℂ := fun ζ => f ζ - f z
  have hh_diff : DifferentiableOn ℂ h (ball z (R - r)) :=
    ((hf.differentiableOn.mono ball_subset_closedBall).mono hball_sub).sub_const _
  have hh0 : h z = 0 := sub_self _
  have hre_h : ∀ ζ ∈ ball z (R - r), (h ζ).re ≤ M - (f z).re := by
    intro ζ hζ
    have hζR : ζ ∈ closedBall z₀ R := ball_subset_closedBall (hball_sub hζ)
    simpa [h] using sub_le_sub_right (hM ζ hζR) (f z).re
  have hderiv_eq : deriv h z = deriv f z := by
    change deriv (fun ζ => f ζ - f z) z = deriv f z
    exact deriv_sub_const (f z)
  have hstep1 : ‖deriv f z‖ ≤ 2 * (M - (f z).re) / (R - r) := by
    rw [← hderiv_eq]
    exact norm_deriv_center_le_of_re_le hRr hh_diff hh0 hre_h
  have hsub := borel_caratheodory_sub hR hf hM hr0 hrR hz
  have hMdiff : M - (f z).re ≤ ((R + r) / (R - r)) * (M - (f z₀).re) := by
    have hre_le : -(f z - f z₀).re ≤ ‖f z - f z₀‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h1 : M - (f z).re = (M - (f z₀).re) - (f z - f z₀).re := by simp
    have h2 : (M - (f z₀).re) + (2 * r / (R - r)) * (M - (f z₀).re) =
        ((R + r) / (R - r)) * (M - (f z₀).re) := by
      field_simp [hRr.ne']
      ring
    linarith
  calc ‖deriv f z‖ ≤ 2 * (M - (f z).re) / (R - r) := hstep1
    _ ≤ 2 * (((R + r) / (R - r)) * (M - (f z₀).re)) / (R - r) := by gcongr
    _ = (2 * (R + r) / (R - r) ^ 2) * (M - (f z₀).re) := by
      field_simp [hRr.ne']

/-- **Borel-Carathéodory derivative theorem**:
For `0 < r < R` and `z ∈ closedBall z₀ r`,
`‖deriv f z‖ ≤ (4 * R / (R - r) ^ 2) * (M - (f z₀).re) + (2 / (R - r)) * ‖f z₀‖`. -/
theorem borel_caratheodory_deriv {f : ℂ → ℂ} {z₀ : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hf : AnalyticOn ℂ f (closedBall z₀ R))
    (hM : ∀ ζ ∈ closedBall z₀ R, (f ζ).re ≤ M)
    (hr0 : 0 < r) (hrR : r < R) {z : ℂ} (hz : z ∈ closedBall z₀ r) :
    ‖deriv f z‖ ≤ (4 * R / (R - r) ^ 2) * (M - (f z₀).re) + (2 / (R - r)) * ‖f z₀‖ := by
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hM0 : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hM z₀ (mem_closedBall_self hR.le))
  have hsharp := borel_caratheodory_deriv_sharp hR hf hM hr0.le hrR hz
  have hcoeff : 2 * (R + r) / (R - r) ^ 2 ≤ 4 * R / (R - r) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hterm2 : 0 ≤ (2 / (R - r)) * ‖f z₀‖ := by positivity
  calc ‖deriv f z‖ ≤ (2 * (R + r) / (R - r) ^ 2) * (M - (f z₀).re) := hsharp
    _ ≤ (4 * R / (R - r) ^ 2) * (M - (f z₀).re) := by gcongr
    _ ≤ (4 * R / (R - r) ^ 2) * (M - (f z₀).re) + (2 / (R - r)) * ‖f z₀‖ := by linarith

end BorelCaratheodory

/-! ## Section 2: Hadamard Three-Circles Theorem -/

section HadamardThreeCircles

/-- **Hadamard Three-Circles Theorem (annulus form)**:
If `f` is continuous on the closed annulus `{z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₃}` and
differentiable on the open annulus `{z | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₃}` with `0 < r₁ < r₂ < r₃`,
and `‖f z‖ ≤ M₁` on `‖z - z₀‖ = r₁` and `‖f z‖ ≤ M₃` on `‖z - z₀‖ = r₃` (`M₁, M₃ > 0`),
then for all `z` with `‖z - z₀‖ = r₂`,
`‖f z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ` where `θ = Real.log (r₂ / r₁) / Real.log (r₃ / r₁)`. -/
theorem hadamard_three_circles_annulus {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (_hM₁ : 0 < M₁) (_hM₃ : 0 < M₃)
    (hcont : ContinuousOn f {z | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₃})
    (hdiff : DifferentiableOn ℂ f {z | r₁ < ‖z - z₀‖ ∧ ‖z - z₀‖ < r₃})
    (hb₁ : ∀ z, ‖z - z₀‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z, ‖z - z₀‖ = r₃ → ‖f z‖ ≤ M₃)
    {z : ℂ} (hz : ‖z - z₀‖ = r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hr₃ : 0 < r₃ := hr₂.trans hr₂₃
  set l : ℝ := Real.log r₁
  set u : ℝ := Real.log r₃
  have hlu : l < u := Real.log_lt_log hr₁ (hr₁₂.trans hr₂₃)
  let φ : ℂ → ℂ := fun w => z₀ + Complex.exp w
  let g : ℂ → ℂ := fun w => f (φ w)
  have hφ_norm : ∀ w : ℂ, ‖φ w - z₀‖ = Real.exp w.re := fun w => by
    simp [φ, Complex.norm_exp]
  have hmaps_cl : MapsTo φ (Complex.HadamardThreeLines.verticalClosedStrip l u)
      {ζ | r₁ ≤ ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ ≤ r₃} := by
    intro w hw
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hw
    simp only [Set.mem_ofPred_eq, hφ_norm]
    exact ⟨by simpa [l, Real.exp_log hr₁] using Real.exp_le_exp.mpr hw.1,
      by simpa [u, Real.exp_log hr₃] using Real.exp_le_exp.mpr hw.2⟩
  have hmaps_op : MapsTo φ (Complex.HadamardThreeLines.verticalStrip l u)
      {ζ | r₁ < ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ < r₃} := by
    intro w hw
    simp only [Complex.HadamardThreeLines.verticalStrip, Set.mem_preimage, Set.mem_Ioo] at hw
    simp only [Set.mem_ofPred_eq, hφ_norm]
    exact ⟨by simpa [l, Real.exp_log hr₁] using Real.exp_lt_exp.mpr hw.1,
      by simpa [u, Real.exp_log hr₃] using Real.exp_lt_exp.mpr hw.2⟩
  have hφ_diff : Differentiable ℂ φ := Complex.differentiable_exp.const_add z₀
  have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip l u) ⊆
      Complex.HadamardThreeLines.verticalClosedStrip l u := by
    refine closure_minimal (preimage_mono Ioo_subset_Icc_self) ?_
    exact isClosed_Icc.preimage Complex.continuous_re
  have hg_dc : DiffContOnCl ℂ g (Complex.HadamardThreeLines.verticalStrip l u) :=
    ⟨hdiff.comp hφ_diff.differentiableOn hmaps_op,
      (hcont.comp hφ_diff.continuous.continuousOn hmaps_cl).mono hcl_sub⟩
  have hg_bdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip l u) := by
    have hA_closed : IsClosed {ζ : ℂ | r₁ ≤ ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ ≤ r₃} :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have hA_sub : {ζ : ℂ | r₁ ≤ ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ ≤ r₃} ⊆ closedBall z₀ r₃ := fun ζ hζ => by
      simpa [mem_closedBall, dist_eq_norm] using hζ.2
    have hA_compact : IsCompact {ζ : ℂ | r₁ ≤ ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ ≤ r₃} :=
      (isCompact_closedBall z₀ r₃).of_isClosed_subset hA_closed hA_sub
    have hB : BddAbove ((norm ∘ f) '' {ζ | r₁ ≤ ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ ≤ r₃}) :=
      (hA_compact.image_of_continuousOn hcont.norm).bddAbove
    refine hB.mono ?_
    rintro y ⟨w, hw, rfl⟩
    exact ⟨φ w, hmaps_cl hw, rfl⟩
  have hleft : ∀ w ∈ Complex.re ⁻¹' {l}, ‖g w‖ ≤ M₁ := by
    intro w hw
    have hw' : w.re = Real.log r₁ := hw
    apply hb₁ (φ w)
    rw [hφ_norm, hw', Real.exp_log hr₁]
  have hright : ∀ w ∈ Complex.re ⁻¹' {u}, ‖g w‖ ≤ M₃ := by
    intro w hw
    have hw' : w.re = Real.log r₃ := hw
    apply hb₃ (φ w)
    rw [hφ_norm, hw', Real.exp_log hr₃]
  have hz_ne : z - z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    linarith
  set w₀ : ℂ := Complex.log (z - z₀)
  have hw₀_re : w₀.re = Real.log r₂ := by
    simp [w₀, Complex.log_re, hz]
  have hw₀_mem : w₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip l u := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc]
    rw [hw₀_re]
    exact ⟨Real.log_le_log hr₁ hr₁₂.le, Real.log_le_log hr₂ hr₂₃.le⟩
  have hgw₀ : g w₀ = f z := by
    simp [g, φ, w₀, Complex.exp_log hz_ne]
  have hθ : (w₀.re - l) / (u - l) = Real.log (r₂ / r₁) / Real.log (r₃ / r₁) := by
    rw [hw₀_re, Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr₃.ne' hr₁.ne']
  have hmain := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hlu hw₀_mem hg_dc hg_bdd hleft hright
  rwa [hgw₀, hθ] at hmain

/-- **Hadamard Three-Circles Theorem (closed ball form)**:
If `f` is analytic on `Metric.closedBall z₀ r₃` with `0 < r₁ < r₂ < r₃`, `M₁ > 0`, `M₃ > 0`,
`‖f z‖ ≤ M₁` on `‖z - z₀‖ = r₁`, and `‖f z‖ ≤ M₃` on `‖z - z₀‖ = r₃`, then for every
`z ∈ Metric.closedBall z₀ r₂`,
`‖f z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ` where `θ = Real.log (r₂ / r₁) / Real.log (r₃ / r₁)`. -/
theorem hadamard_three_circles {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hf : AnalyticOn ℂ f (closedBall z₀ r₃))
    (hb₁ : ∀ z, ‖z - z₀‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z, ‖z - z₀‖ = r₃ → ‖f z‖ ≤ M₃)
    {z : ℂ} (hz : z ∈ closedBall z₀ r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hcont : ContinuousOn f {ζ | r₁ ≤ ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ ≤ r₃} :=
    hf.continuousOn.mono fun ζ hζ => by simpa [mem_closedBall, dist_eq_norm] using hζ.2
  have hdiff : DifferentiableOn ℂ f {ζ | r₁ < ‖ζ - z₀‖ ∧ ‖ζ - z₀‖ < r₃} :=
    hf.differentiableOn.mono fun ζ hζ => by simpa [mem_closedBall, dist_eq_norm] using hζ.2.le
  set C : ℝ := M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
    M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁))
  have hball_dc : DiffContOnCl ℂ f (ball z₀ r₂) :=
    (hf.differentiableOn.mono (closedBall_subset_closedBall hr₂₃.le)).diffContOnCl_ball subset_rfl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hball_dc ?_ ?_
  · intro ζ hζ
    have hζs : ζ ∈ sphere z₀ r₂ := frontier_ball_subset_sphere hζ
    exact hadamard_three_circles_annulus hr₁ hr₁₂ hr₂₃ hM₁ hM₃ hcont hdiff hb₁ hb₃
      (mem_sphere_iff_norm.mp hζs)
  · rwa [closure_ball z₀ hr₂.ne']

end HadamardThreeCircles

/-! ## Section 3: Truncated Perron Formula -/

section TruncatedPerron

/-- The truncated Perron integral `(2πi)⁻¹ ∫_{σ - iT}^{σ + iT} y^s / s ds`. -/
noncomputable def perronIntegral (y σ T : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (Complex.I * ∫ t in (-T)..T,
      ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I))

lemma perronIntegral_eq (y σ T : ℝ) :
    perronIntegral y σ T =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) / ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  unfold perronIntegral
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero, hpi]

/-- For `y > 0`, `(y : ℂ) ^ s = Complex.exp ((Real.log y : ℂ) * s)`. -/
private lemma ofReal_cpow_eq_exp_log {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp ((Real.log y : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), Complex.ofReal_log hy.le]

/-- For `y > 0`, `‖(y : ℂ) ^ s‖ = y ^ s.re`. -/
private lemma norm_ofReal_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ‖(y : ℂ) ^ s‖ = y ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]

/-- Elementary bound `‖Complex.exp (I * θ) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hcont : Continuous (fun u : ℝ => Complex.I * Complex.exp (Complex.I * (u : ℂ))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  simp only [ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ uIoc (0 : ℝ) θ, ‖Complex.I * Complex.exp (Complex.I * (u : ℂ))‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Explicit real integral `∫ t in (-T)..T, (x + t * I)⁻¹` for `x ≠ 0`. -/
private lemma integral_inv_add_mul_I {x T : ℝ} (hx : x ≠ 0) :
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

/-- Explicit horizontal integral `∫ x in a..b, (x + y * I)⁻¹` for `y ≠ 0`. -/
private lemma integral_inv_add_const_mul_I {a b y : ℝ} (hy : y ≠ 0) :
    (∫ x in a..b, ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      (((Real.log (y ^ 2 + b ^ 2) - Real.log (y ^ 2 + a ^ 2)) / 2 : ℝ) : ℂ) -
        ((Real.arctan (b / y) - Real.arctan (a / y) : ℝ) : ℂ) * Complex.I := by
  have hsplit : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      ((x / (y ^ 2 + x ^ 2) : ℝ) : ℂ) - ((y / (y ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro x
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
  have hc1 : Continuous (fun x : ℝ => ((x / (y ^ 2 + x ^ 2) : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) fun x => ?_)
    positivity
  have hc2 : Continuous (fun x : ℝ => ((y / (y ^ 2 + x ^ 2) : ℝ) : ℂ) * Complex.I) := by
    refine (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun x => ?_)).mul
      continuous_const
    positivity
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, integral_id_div_sq_add_sq hy, integral_div_sq_add_sq]

/-- The boundary integral of `s ↦ 1 / s` around the rectangle `[-R, σ] × [-T, T]` (`R, σ, T > 0`)
equals `2 * π * I`. -/
private lemma rectangle_integral_inv_eq {R σ T : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hT : 0 < T) :
    (∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
      (∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, (1 : ℂ) / ((-R : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  simp only [one_div]
  have hbot := integral_inv_add_const_mul_I (a := -R) (b := σ) (neg_ne_zero.mpr hT.ne')
  have htop := integral_inv_add_const_mul_I (a := -R) (b := σ) hT.ne'
  have hright := integral_inv_add_mul_I (x := σ) (T := T) hσ.ne'
  have hleft := integral_inv_add_mul_I (x := -R) (T := T) (neg_ne_zero.mpr hR.ne')
  rw [show (-T : ℂ) = ((-T : ℝ) : ℂ) by simp, show (-R : ℂ) = ((-R : ℝ) : ℂ) by simp]
  rw [hbot, htop, hright, hleft]
  simp only [neg_sq, div_neg, neg_div, Real.arctan_neg, neg_neg, sub_neg_eq_add]
  have h1 : Real.arctan (σ / T) + Real.arctan (T / σ) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hσ hT)
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan (R / T) + Real.arctan (T / R) = Real.pi / 2 := by
    have hinv := Real.arctan_inv_of_pos (div_pos hR hT)
    rw [inv_div] at hinv
    linarith
  apply Complex.ext
  · simp
  · simp
    linarith

/-- For `y > 0`, `R > 0`, `σ > 0`, `T > 0`, the boundary integral of `s ↦ y^s / s` around the
rectangle `[-R, σ] × [-T, T]` equals `2 * π * I`. -/
private lemma rectangle_integral_cpow_div_eq {y R σ T : ℝ}
    (hy : 0 < y) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 < T) :
    (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
      (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I := by
  set L : ℂ := (Real.log y : ℂ)
  let h : ℂ → ℂ := fun s => Complex.exp (L * s)
  let g : ℂ → ℂ := dslope h 0
  have hh_diff : Differentiable ℂ h := (differentiable_id.const_mul L).cexp
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (differentiableOn_dslope univ_mem).mpr hh_diff.differentiableOn
  have hrect_g := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((-R : ℂ) + (-T : ℂ) * Complex.I) ((σ : ℂ) + (T : ℂ) * Complex.I) hg_diff.differentiableOn
  simp only [add_re, ofReal_re, mul_re, neg_re, I_re, mul_zero, neg_im, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect_g
  have hg_eq : ∀ s : ℂ, s ≠ 0 → (y : ℂ) ^ s / s = g s + 1 / s := by
    intro s hs
    have hgs : g s = (Complex.exp (L * s) - 1) / s := by
      simp [g, dslope_of_ne _ hs, slope_def_field, h]
    rw [hgs, ofReal_cpow_eq_exp_log hy]
    field_simp [hs]
    rw [mul_comm s L]
    ring
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T : ℂ) * Complex.I ≠ 0 := fun x h0 => by
    have := congr_arg Complex.im h0
    simp at this
    exact hT.ne' this
  have hne_top : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * Complex.I ≠ 0 := fun x h0 => by
    have := congr_arg Complex.im h0
    simp at this
    exact hT.ne' this
  have hne_right : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by
    have := congr_arg Complex.re h0
    simp at this
    exact hσ.ne' this
  have hne_left : ∀ t : ℝ, (-R : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by
    have := congr_arg Complex.re h0
    simp at this
    exact hR.ne' this
  have hint_g : ∀ c : ℝ, Continuous (fun x : ℝ => g ((x : ℂ) + (c : ℂ) * Complex.I)) :=
    fun c => hg_diff.continuous.comp (by fun_prop)
  have hint_gv : ∀ c : ℝ, Continuous (fun t : ℝ => g ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    fun c => hg_diff.continuous.comp (by fun_prop)
  have hint_inv_h : ∀ {c : ℝ}, c ≠ 0 →
      Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (c : ℂ) * Complex.I)) := by
    intro c hc
    refine continuous_const.div (by fun_prop) fun x h0 => ?_
    have := congr_arg Complex.im h0
    simp at this
    exact hc this
  have hint_inv_v : ∀ {c : ℝ}, c ≠ 0 →
      Continuous (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    intro c hc
    refine continuous_const.div (by fun_prop) fun t h0 => ?_
    have := congr_arg Complex.re h0
    simp at this
    exact hc this
  have hbot : (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) =
      (∫ x in (-R)..σ, g ((x : ℂ) + (-T : ℂ) * Complex.I)) +
        (∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (-T : ℂ) * Complex.I)) := by
    simp_rw [fun x => hg_eq _ (hne_bot x)]
    rw [intervalIntegral.integral_add
      (by simpa using (hint_g (-T)).intervalIntegrable (-R) σ)
      (by simpa using (hint_inv_h (neg_ne_zero.mpr hT.ne')).intervalIntegrable (-R) σ)]
  have htop : (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I)) =
      (∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        (∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * Complex.I)) := by
    simp_rw [fun x => hg_eq _ (hne_top x)]
    rw [intervalIntegral.integral_add ((hint_g T).intervalIntegrable _ _)
      ((hint_inv_h hT.ne').intervalIntegrable _ _)]
  have hright : (∫ t in (-T)..T, (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp_rw [fun t => hg_eq _ (hne_right t)]
    rw [intervalIntegral.integral_add ((hint_gv σ).intervalIntegrable _ _)
      ((hint_inv_v hσ.ne').intervalIntegrable _ _)]
  have hleft : (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-T)..T, g ((-R : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t in (-T)..T, (1 : ℂ) / ((-R : ℂ) + (t : ℂ) * Complex.I)) := by
    simp_rw [fun t => hg_eq _ (hne_left t)]
    rw [intervalIntegral.integral_add
      (by simpa using (hint_gv (-R)).intervalIntegrable (-T) T)
      (by simpa using (hint_inv_v (neg_ne_zero.mpr hR.ne')).intervalIntegrable (-T) T)]
  rw [hbot, htop, hright, hleft]
  have hinv := rectangle_integral_inv_eq hR hσ hT
  have hcomb :
      ((∫ x in (-R)..σ, g ((x : ℂ) + (-T : ℂ) * Complex.I)) +
        ∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
      ((∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        ∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * ((∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        ∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * ((∫ t in (-T)..T, g ((-R : ℂ) + (t : ℂ) * Complex.I)) +
        ∫ t in (-T)..T, (1 : ℂ) / ((-R : ℂ) + (t : ℂ) * Complex.I)) =
      ((∫ x in (-R)..σ, g ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, g ((-R : ℂ) + (t : ℂ) * Complex.I))) +
      ((∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (∫ x in (-R)..σ, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, (1 : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, (1 : ℂ) / ((-R : ℂ) + (t : ℂ) * Complex.I))) := by
    ring
  rw [hcomb, hinv]
  have hrect_g' :
      (∫ x in (-R)..σ, g ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (∫ x in (-R)..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, g ((-R : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
    simpa [neg_mul] using hrect_g
  rw [hrect_g', zero_add]

/-- Exact formula for `perronIntegral 1 σ T`. -/
lemma perronIntegral_one_eq {σ T : ℝ} (hσ : 0 < σ) :
    perronIntegral 1 σ T = ((Real.arctan (T / σ) / Real.pi : ℝ) : ℂ) := by
  rw [perronIntegral_eq]
  simp only [ofReal_one, Complex.one_cpow, one_div]
  rw [integral_inv_add_mul_I hσ.ne']
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Truncated Perron bound for `y = 1`: `‖perronIntegral 1 σ T‖ ≤ 1 / 2`. -/
theorem truncated_perron_single_one_half {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral 1 σ T‖ ≤ 1 / 2 := by
  rw [perronIntegral_one_eq hσ, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < Real.arctan (T / σ) / Real.pi :=
    div_pos (Real.arctan_pos.mpr (div_pos hT hσ)) Real.pi_pos
  rw [abs_of_pos hpos, div_le_iff₀ Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two (T / σ)]

/-- Truncated Perron bound for `y = 1`: `‖perronIntegral 1 σ T‖ ≤ 1`. -/
theorem truncated_perron_single_one {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral 1 σ T‖ ≤ 1 :=
  (truncated_perron_single_one_half hσ hT).trans (by norm_num)

/-- Universal bound valid for ALL `y > 0`, `σ > 0`, `T > 0` (useful when `T * |log y| ≤ 1`):
`‖perronIntegral y σ T‖ ≤ y ^ σ * (1 / 2 + T * |Real.log y| / Real.pi)`. -/
lemma norm_perronIntegral_le_linear {y σ T : ℝ} (hy : 0 < y) (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T‖ ≤ y ^ σ * (1 / 2 + T * |Real.log y| / Real.pi) := by
  rw [perronIntegral_eq]
  have hsplit : ∀ t : ℝ,
      (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((y ^ σ : ℝ) : ℂ) * (((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) +
        ((y ^ σ : ℝ) : ℂ) * ((Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
          ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t
    have hcpow : (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ((y ^ σ : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) := by
      rw [ofReal_cpow_eq_exp_log hy, mul_add, Complex.exp_add,
        show (Real.log y : ℂ) * (σ : ℂ) = ((Real.log y * σ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Real.rpow_def_of_pos hy]
      congr 2
      push_cast
      ring
    rw [hcpow]
    ring
  simp_rw [hsplit]
  have hne : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by
    have := congr_arg Complex.re h0
    simp at this
    exact hσ.ne' this
  have hc1 : Continuous (fun t : ℝ => ((y ^ σ : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)
  have hc2 : Continuous (fun t : ℝ => ((y ^ σ : ℝ) : ℂ) *
      ((Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
        ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    continuous_const.mul ((by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1).div (by fun_prop) hne)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
  have hterm1 : ‖(1 / (2 * (Real.pi : ℂ))) * (((y ^ σ : ℝ) : ℂ) *
      ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹)‖ ≤ y ^ σ * (1 / 2) := by
    rw [integral_inv_add_mul_I hσ.ne', norm_mul, norm_mul, Complex.norm_div, norm_one,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.rpow_pos_of_pos hy σ),
      abs_of_pos (Real.arctan_pos.mpr (div_pos hT hσ))]
    have hlt : Real.arctan (T / σ) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hdiv : 1 / (2 * Real.pi) * (y ^ σ * (2 * Real.arctan (T / σ))) =
        y ^ σ * (Real.arctan (T / σ) / Real.pi) := by
      field_simp [Real.pi_ne_zero]
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy.le _)
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hterm2 : ‖(1 / (2 * (Real.pi : ℂ))) * (((y ^ σ : ℝ) : ℂ) *
      ∫ t in (-T)..T, (Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
        ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ y ^ σ * (T * |Real.log y| / Real.pi) := by
    rw [norm_mul, norm_mul, Complex.norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.rpow_pos_of_pos hy σ)]
    have hint_le : ‖∫ t in (-T)..T, (Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |Real.log y| * (2 * T) := by
      have hbound : ∀ t ∈ uIoc (-T) T,
          ‖(Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ |Real.log y| := by
        intro t _
        rw [norm_div]
        by_cases ht : t = 0
        · simp [ht]
        · have ht_pos : 0 < |t| := abs_pos.mpr ht
          have him : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
            simpa using Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
          calc ‖Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1‖ /
                ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
              ≤ |t * Real.log y| / |t| := by
                exact div_le_div₀ (abs_nonneg _) (norm_exp_I_mul_sub_one_le _) ht_pos him
            _ = (|t| * |Real.log y|) / |t| := by rw [abs_mul]
            _ = |Real.log y| := mul_div_cancel_left₀ _ ht_pos.ne'
      have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa [sub_neg_eq_add, two_mul, abs_of_pos (by linarith : 0 < T + T)] using this
    calc 1 / (2 * Real.pi) * (y ^ σ * ‖∫ t in (-T)..T,
          (Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ 1 / (2 * Real.pi) * (y ^ σ * (|Real.log y| * (2 * T))) := by gcongr
      _ = y ^ σ * (T * |Real.log y| / Real.pi) := by field_simp [Real.pi_ne_zero]
  calc ‖(1 / (2 * (Real.pi : ℂ))) * (((y ^ σ : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((σ : ℂ) + (t : ℂ) * Complex.I)⁻¹) +
        (1 / (2 * (Real.pi : ℂ))) * (((y ^ σ : ℝ) : ℂ) *
          ∫ t in (-T)..T, (Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
            ((σ : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ y ^ σ * (1 / 2) + y ^ σ * (T * |Real.log y| / Real.pi) :=
        (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = y ^ σ * (1 / 2 + T * |Real.log y| / Real.pi) := by ring

/-- **Truncated Perron bound for `1 < y`**:
`‖perronIntegral y σ T - 1‖ ≤ y ^ σ / (Real.pi * T * Real.log y)`. -/
theorem truncated_perron_single_gt_one {y σ T : ℝ}
    (hy : 1 < y) (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T - 1‖ ≤ y ^ σ / (Real.pi * T * Real.log y) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hlog : 0 < Real.log y := Real.log_pos hy
  -- For every `R > 0`, shift the vertical contour left to `-R` picking up residue `1` at `0`.
  have hR_bound : ∀ R : ℝ, 0 < R →
      ‖perronIntegral y σ T - 1‖ ≤
        y ^ σ / (Real.pi * T * Real.log y) + (T / Real.pi) * (y ^ (-R) / R) := by
    intro R hR
    have hrect := rectangle_integral_cpow_div_eq hy0 hR hσ hT
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hdiff : perronIntegral y σ T - 1 =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (-(∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) /
              ((x : ℂ) + (-T : ℂ) * Complex.I)) +
           (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) /
              ((x : ℂ) + (T : ℂ) * Complex.I)) +
           Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) /
              ((-R : ℂ) + (t : ℂ) * Complex.I))) := by
      unfold perronIntegral
      calc (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (Complex.I * ∫ t in (-T)..T,
              (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) - 1
          = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              ((Complex.I * ∫ t in (-T)..T,
                (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
                2 * (Real.pi : ℂ) * Complex.I) := by
            field_simp [h2piI]
        _ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (-(∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) /
                  ((x : ℂ) + (-T : ℂ) * Complex.I)) +
               (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) /
                  ((x : ℂ) + (T : ℂ) * Complex.I)) +
               Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) /
                  ((-R : ℂ) + (t : ℂ) * Complex.I))) := by
            congr 1
            rw [← hrect]
            ring
    rw [hdiff, norm_mul, Complex.norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hhoriz : ∀ c : ℝ, |c| = T →
        ‖∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (c : ℂ) * Complex.I) /
          ((x : ℂ) + (c : ℂ) * Complex.I)‖ ≤ y ^ σ / (T * Real.log y) := by
      intro c hc
      have hle : -R ≤ σ := by linarith
      have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (Real.log y * x) / T) volume (-R) σ :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T).intervalIntegrable _ _
      have hnorm_le : ∀ x ∈ Ioc (-R) σ,
          ‖(y : ℂ) ^ ((x : ℂ) + (c : ℂ) * Complex.I) / ((x : ℂ) + (c : ℂ) * Complex.I)‖ ≤
            Real.exp (Real.log y * x) / T := by
        intro x _
        rw [norm_div, norm_ofReal_cpow hy0]
        have hre : ((x : ℂ) + (c : ℂ) * Complex.I).re = x := by simp
        rw [hre, Real.rpow_def_of_pos hy0]
        have him : T ≤ ‖(x : ℂ) + (c : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (c : ℂ) * Complex.I)
          simpa [hc] using this
        exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hT him
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ hnorm_le) hint_exp
      have hexp_int : (∫ x in (-R)..σ, Real.exp (Real.log y * x) / T) =
          (Real.exp (Real.log y * σ) - Real.exp (Real.log y * (-R))) / (T * Real.log y) := by
        rw [intervalIntegral.integral_div]
        have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) hlog.ne'
          (a := -R) (b := σ)
        simp only [smul_eq_mul, integral_exp] at hcomp
        rw [hcomp]
        field_simp [hlog.ne', hT.ne']
      calc ‖∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (c : ℂ) * Complex.I) /
              ((x : ℂ) + (c : ℂ) * Complex.I)‖
          ≤ ∫ x in (-R)..σ, Real.exp (Real.log y * x) / T := hint_bound
        _ = (Real.exp (Real.log y * σ) - Real.exp (Real.log y * (-R))) / (T * Real.log y) := hexp_int
        _ ≤ Real.exp (Real.log y * σ) / (T * Real.log y) := by
            gcongr
            linarith [Real.exp_pos (Real.log y * (-R))]
        _ = y ^ σ / (T * Real.log y) := by rw [Real.rpow_def_of_pos hy0]
    have hbot_le := hhoriz (-T) (by simp [abs_of_pos hT])
    have htop_le := hhoriz T (abs_of_pos hT)
    have hleft_le : ‖Complex.I * ∫ t in (-T)..T,
        (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * T * (y ^ (-R) / R) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbound : ∀ t ∈ uIoc (-T) T,
          ‖(y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            y ^ (-R) / R := by
        intro t _
        rw [norm_div, norm_ofReal_cpow hy0]
        have hre : ((-R : ℂ) + (t : ℂ) * Complex.I).re = -R := by simp
        rw [hre]
        have hre_norm : R ≤ ‖(-R : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((-R : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hR] using this
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) hR hre_norm
      have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have hlen : |T - (-T)| = 2 * T := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at this
      linarith
    have htri : ‖-(∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) /
            ((x : ℂ) + (-T : ℂ) * Complex.I)) +
          (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) /
            ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) /
            ((-R : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        y ^ σ / (T * Real.log y) + y ^ σ / (T * Real.log y) + 2 * T * (y ^ (-R) / R) := by
      calc _ ≤ ‖-(∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) /
                ((x : ℂ) + (-T : ℂ) * Complex.I)) +
              (∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) /
                ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
            ‖Complex.I * ∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) /
              ((-R : ℂ) + (t : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ ≤ (‖-(∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) /
                ((x : ℂ) + (-T : ℂ) * Complex.I))‖ +
            ‖∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) /
              ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            2 * T * (y ^ (-R) / R) := add_le_add (norm_add_le _ _) hleft_le
        _ ≤ y ^ σ / (T * Real.log y) + y ^ σ / (T * Real.log y) + 2 * T * (y ^ (-R) / R) := by
            rw [norm_neg]
            have hbot_le' : ‖∫ x in (-R)..σ, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) /
                ((x : ℂ) + (-T : ℂ) * Complex.I)‖ ≤ y ^ σ / (T * Real.log y) := by
              simpa using hbot_le
            linarith
    calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) *
          (y ^ σ / (T * Real.log y) + y ^ σ / (T * Real.log y) + 2 * T * (y ^ (-R) / R)) := by
          gcongr
      _ = y ^ σ / (Real.pi * T * Real.log y) + (T / Real.pi) * (y ^ (-R) / R) := by
          field_simp [Real.pi_ne_zero, hT.ne', hlog.ne']
          ring
  -- Send `R → ∞`: `y ^ (-R) / R → 0`.
  have htend : Tendsto (fun R : ℝ =>
      y ^ σ / (Real.pi * T * Real.log y) + (T / Real.pi) * (y ^ (-R) / R)) atTop
      (𝓝 (y ^ σ / (Real.pi * T * Real.log y))) := by
    have hpow : Tendsto (fun R : ℝ => y ^ (-R)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun R : ℝ => (y⁻¹) ^ R) atTop (𝓝 0) :=
        tendsto_rpow_atTop_of_base_lt_one y⁻¹ (by linarith [inv_pos.mpr hy0])
          (inv_lt_one_of_one_lt₀ hy)
      refine hinv.congr fun R => ?_
      rw [Real.inv_rpow hy0.le, Real.rpow_neg hy0.le]
    have hdiv : Tendsto (fun R : ℝ => y ^ (-R) / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hpow.mul tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds.add (hdiv.const_mul (T / Real.pi))
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun R hR => hR_bound R (by linarith)⟩)

/-- **Truncated Perron bound for `0 < y < 1`**:
`‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|)`. -/
theorem truncated_perron_single_lt_one {y σ T : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T‖ ≤ y ^ σ / (Real.pi * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hlog_pos : 0 < |Real.log y| := abs_pos.mpr hlog_neg.ne
  -- For every `R > σ`, shift the vertical contour right to `R` with NO pole inside.
  have hR_bound : ∀ R : ℝ, σ < R →
      ‖perronIntegral y σ T‖ ≤
        y ^ σ / (Real.pi * T * |Real.log y|) + (T / Real.pi) * (y ^ R / R) := by
    intro R hR
    have hR0 : 0 < R := hσ.trans hR
    let f : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
    have hf_diff : DifferentiableOn ℂ f ([[σ, R]] ×ℂ [[-T, T]]) := by
      intro s hs
      have hs_re : σ ≤ s.re := by
        have := hs.1
        rw [uIcc_of_le hR.le] at this
        exact this.1
      have hs_ne : s ≠ 0 := by
        intro h0
        rw [h0, zero_re] at hs_re
        linarith
      have hnum : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ z) s := by
        have : (fun z : ℂ => (y : ℂ) ^ z) = fun z => Complex.exp ((Real.log y : ℂ) * z) :=
          funext (ofReal_cpow_eq_exp_log hy0)
        rw [this]
        exact (differentiableAt_id.const_mul _).cexp
      exact (hnum.div differentiableAt_id hs_ne).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((σ : ℂ) + (-T : ℂ) * Complex.I) ((R : ℂ) + (T : ℂ) * Complex.I) (by simpa using hf_diff)
    simp only [add_re, ofReal_re, mul_re, neg_re, I_re, mul_zero, neg_im, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul, ofReal_neg] at hrect
    have hperron_eq : perronIntegral y σ T =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ x in σ..R, f ((x : ℂ) + (-T : ℂ) * Complex.I)) -
           (∫ x in σ..R, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
           Complex.I * (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * Complex.I))) := by
      unfold perronIntegral
      congr 1
      have hrect' :
          (∫ x in σ..R, f ((x : ℂ) + (-T : ℂ) * Complex.I)) -
            (∫ x in σ..R, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
            Complex.I * (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.I * (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
        simpa [neg_mul] using hrect
      exact (sub_eq_zero.mp hrect').symm
    rw [hperron_eq, norm_mul, Complex.norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hhoriz : ∀ c : ℝ, |c| = T →
        ‖∫ x in σ..R, f ((x : ℂ) + (c : ℂ) * Complex.I)‖ ≤ y ^ σ / (T * |Real.log y|) := by
      intro c hc
      have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (Real.log y * x) / T) volume σ R :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const T).intervalIntegrable _ _
      have hnorm_le : ∀ x ∈ Ioc σ R,
          ‖f ((x : ℂ) + (c : ℂ) * Complex.I)‖ ≤ Real.exp (Real.log y * x) / T := by
        intro x _
        dsimp [f]
        rw [norm_div, norm_ofReal_cpow hy0]
        have hre : ((x : ℂ) + (c : ℂ) * Complex.I).re = x := by simp
        rw [hre, Real.rpow_def_of_pos hy0]
        have him : T ≤ ‖(x : ℂ) + (c : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (c : ℂ) * Complex.I)
          simpa [hc] using this
        exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hT him
      have hint_bound := intervalIntegral.norm_integral_le_of_norm_le hR.le
        (ae_of_all _ hnorm_le) hint_exp
      have hexp_int : (∫ x in σ..R, Real.exp (Real.log y * x) / T) =
          (Real.exp (Real.log y * σ) - Real.exp (Real.log y * R)) / (T * |Real.log y|) := by
        rw [intervalIntegral.integral_div]
        have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.exp u) hlog_neg.ne
          (a := σ) (b := R)
        simp only [smul_eq_mul, integral_exp] at hcomp
        rw [hcomp, habs_log]
        field_simp [hlog_neg.ne, hT.ne']
        ring
      calc ‖∫ x in σ..R, f ((x : ℂ) + (c : ℂ) * Complex.I)‖
          ≤ ∫ x in σ..R, Real.exp (Real.log y * x) / T := hint_bound
        _ = (Real.exp (Real.log y * σ) - Real.exp (Real.log y * R)) / (T * |Real.log y|) := hexp_int
        _ ≤ Real.exp (Real.log y * σ) / (T * |Real.log y|) := by
            gcongr
            linarith [Real.exp_pos (Real.log y * R)]
        _ = y ^ σ / (T * |Real.log y|) := by rw [Real.rpow_def_of_pos hy0]
    have hbot_le := hhoriz (-T) (by simp [abs_of_pos hT])
    have htop_le := hhoriz T (abs_of_pos hT)
    have hright_le : ‖Complex.I * ∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * T * (y ^ R / R) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hbound : ∀ t ∈ uIoc (-T) T, ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ y ^ R / R := by
        intro t _
        dsimp [f]
        rw [norm_div, norm_ofReal_cpow hy0]
        have hre : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
        rw [hre]
        have hre_norm : R ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hR0] using this
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy0.le _) hR0 hre_norm
      have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have hlen : |T - (-T)| = 2 * T := by
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at this
      linarith
    have htri : ‖(∫ x in σ..R, f ((x : ℂ) + (-T : ℂ) * Complex.I)) -
          (∫ x in σ..R, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        y ^ σ / (T * |Real.log y|) + y ^ σ / (T * |Real.log y|) + 2 * T * (y ^ R / R) := by
      calc _ ≤ ‖(∫ x in σ..R, f ((x : ℂ) + (-T : ℂ) * Complex.I)) -
              (∫ x in σ..R, f ((x : ℂ) + (T : ℂ) * Complex.I))‖ +
            ‖Complex.I * ∫ t in (-T)..T, f ((R : ℂ) + (t : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ ≤ (‖∫ x in σ..R, f ((x : ℂ) + (-T : ℂ) * Complex.I)‖ +
            ‖∫ x in σ..R, f ((x : ℂ) + (T : ℂ) * Complex.I)‖) +
            2 * T * (y ^ R / R) := add_le_add (norm_sub_le _ _) hright_le
        _ ≤ y ^ σ / (T * |Real.log y|) + y ^ σ / (T * |Real.log y|) + 2 * T * (y ^ R / R) := by
            have hbot_le' : ‖∫ x in σ..R, f ((x : ℂ) + (-T : ℂ) * Complex.I)‖ ≤
                y ^ σ / (T * |Real.log y|) := by
              simpa using hbot_le
            linarith
    calc 1 / (2 * Real.pi) * _ ≤ 1 / (2 * Real.pi) *
          (y ^ σ / (T * |Real.log y|) + y ^ σ / (T * |Real.log y|) + 2 * T * (y ^ R / R)) := by
          gcongr
      _ = y ^ σ / (Real.pi * T * |Real.log y|) + (T / Real.pi) * (y ^ R / R) := by
          field_simp [Real.pi_ne_zero, hT.ne', hlog_pos.ne']
          ring
  have htend : Tendsto (fun R : ℝ =>
      y ^ σ / (Real.pi * T * |Real.log y|) + (T / Real.pi) * (y ^ R / R)) atTop
      (𝓝 (y ^ σ / (Real.pi * T * |Real.log y|))) := by
    have hpow : Tendsto (fun R : ℝ => y ^ R) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one y (by linarith) hy1
    have hdiv : Tendsto (fun R : ℝ => y ^ R / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hpow.mul tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds.add (hdiv.const_mul (T / Real.pi))
  exact ge_of_tendsto htend (eventually_atTop.mpr ⟨σ + 1, fun R hR => hR_bound R (by linarith)⟩)

/-- **Unified truncated Perron bound for a single term** (`y ≠ 1`, `y > 0`, `σ > 0`, `T > 0`):
`‖perronIntegral y σ T - (if 1 < y then 1 else 0)‖ ≤ 2 * y ^ σ * min 1 (1 / (Real.pi * T * |Real.log y|))`. -/
theorem truncated_perron_single {y σ T : ℝ}
    (hy0 : 0 < y) (hy1 : y ≠ 1) (hσ : 0 < σ) (hT : 0 < T) :
    ‖perronIntegral y σ T - (if 1 < y then (1 : ℂ) else 0)‖ ≤
      2 * y ^ σ * min 1 (1 / (Real.pi * T * |Real.log y|)) := by
  have hyσ : 0 < y ^ σ := Real.rpow_pos_of_pos hy0 σ
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hhalf_pi : (1 : ℝ) / 2 + 1 / Real.pi ≤ 1 := by
    have : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi3
    linarith
  rcases lt_or_gt_of_ne hy1 with hlt | hgt
  · -- Case `0 < y < 1`
    have hnot : ¬ (1 < y) := not_lt.mpr hlt.le
    simp only [hnot, ↓reduceIte, sub_zero]
    have hmain := truncated_perron_single_lt_one hy0 hlt hσ hT
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · by_cases hsmall : T * |Real.log y| ≤ 1
      · calc ‖perronIntegral y σ T‖
            ≤ y ^ σ * (1 / 2 + T * |Real.log y| / Real.pi) :=
              norm_perronIntegral_le_linear hy0 hσ hT
          _ ≤ y ^ σ * (1 / 2 + 1 / Real.pi) := by gcongr
          _ ≤ y ^ σ * 1 := by gcongr
          _ ≤ 2 * y ^ σ * 1 := by linarith
      · push Not at hsmall
        have hden : 1 < Real.pi * T * |Real.log y| := by
          have : 1 < Real.pi * (T * |Real.log y|) := by nlinarith
          linarith
        calc ‖perronIntegral y σ T‖
            ≤ y ^ σ / (Real.pi * T * |Real.log y|) := hmain
          _ ≤ y ^ σ / 1 := div_le_div_of_nonneg_left hyσ.le zero_lt_one hden.le
          _ ≤ 2 * y ^ σ * 1 := by linarith
    · calc ‖perronIntegral y σ T‖
          ≤ y ^ σ / (Real.pi * T * |Real.log y|) := hmain
        _ ≤ 2 * y ^ σ * (1 / (Real.pi * T * |Real.log y|)) := by
            have hpos : 0 ≤ y ^ σ / (Real.pi * T * |Real.log y|) := by positivity
            linarith [show 2 * y ^ σ * (1 / (Real.pi * T * |Real.log y|)) =
              2 * (y ^ σ / (Real.pi * T * |Real.log y|)) by ring]
  · -- Case `1 < y`
    simp only [hgt, ↓reduceIte]
    have hlog_pos : 0 < Real.log y := Real.log_pos hgt
    have habs : |Real.log y| = Real.log y := abs_of_pos hlog_pos
    have hmain := truncated_perron_single_gt_one hgt hσ hT
    have h1le : 1 ≤ y ^ σ := Real.one_le_rpow hgt.le hσ.le
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · by_cases hsmall : T * |Real.log y| ≤ 1
      · calc ‖perronIntegral y σ T - 1‖
            ≤ ‖perronIntegral y σ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ y ^ σ * (1 / 2 + T * |Real.log y| / Real.pi) + 1 := by
              simpa using add_le_add_right (norm_perronIntegral_le_linear hy0 hσ hT) 1
          _ ≤ y ^ σ * (1 / 2 + 1 / Real.pi) + 1 := by gcongr
          _ ≤ y ^ σ * 1 + y ^ σ := by nlinarith
          _ = 2 * y ^ σ * 1 := by ring
      · push Not at hsmall
        have hden : 1 < Real.pi * T * Real.log y := by
          rw [habs] at hsmall
          have : 1 < Real.pi * (T * Real.log y) := by nlinarith
          linarith
        calc ‖perronIntegral y σ T - 1‖
            ≤ y ^ σ / (Real.pi * T * Real.log y) := hmain
          _ ≤ y ^ σ / 1 := div_le_div_of_nonneg_left hyσ.le zero_lt_one hden.le
          _ ≤ 2 * y ^ σ * 1 := by linarith
    · rw [habs]
      calc ‖perronIntegral y σ T - 1‖
          ≤ y ^ σ / (Real.pi * T * Real.log y) := hmain
        _ ≤ 2 * y ^ σ * (1 / (Real.pi * T * Real.log y)) := by
            have hpos : 0 ≤ y ^ σ / (Real.pi * T * Real.log y) := by positivity
            linarith [show 2 * y ^ σ * (1 / (Real.pi * T * Real.log y)) =
              2 * (y ^ σ / (Real.pi * T * Real.log y)) by ring]

/-- Bound `∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1)` for `1 < σ`. -/
private lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    have h0 := (Real.summable_nat_rpow_inv (p := σ)).mpr hσ
    have h1 := h0.comp_injective (add_left_injective 1)
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    exact (Real.rpow_neg (by positivity) σ).symm
  have hsum_int : ∀ M : ℕ, ∑ k ∈ Finset.range M,
      ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) =
      ∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), t ^ (-σ) := by
    intro M
    induction M with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm, intervalIntegral.integral_add_adjacent_intervals]
      · refine (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_).intervalIntegrable
        rw [uIcc_of_le (by norm_cast; omega : (1 : ℝ) ≤ (m + 1 : ℕ))] at ht
        simp only [id_eq]
        linarith [ht.1]
      · refine (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_).intervalIntegrable
        rw [uIcc_of_le (by norm_cast; omega : ((m + 1 : ℕ) : ℝ) ≤ (m + 2 : ℕ))] at ht
        have : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        simp only [id_eq]
        linarith [ht.1]
  refine hsum.tsum_le_of_sum_range_le fun K => ?_
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have : 0 < 1 / (σ - 1) := div_pos zero_lt_one (sub_pos.mpr hσ)
    linarith
  | succ K =>
    -- Split off `n = 0` (`= 1`) and bound `n = 1, ..., K` by `∫ t in 1..(K+1), t ^ (-σ)`.
    have hsplit : ∑ n ∈ Finset.range (K + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) =
        1 + ∑ k ∈ Finset.range K, ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
      rw [Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, Real.one_rpow]
      rw [add_comm]
    rw [hsplit]
    gcongr
    have hstep : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) := by
      intro k
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ)) (uIcc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
        rw [uIcc_of_le hk_le] at ht
        linarith [ht.1]
      have hle_pt : ∀ t ∈ Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
          ((k + 2 : ℕ) : ℝ) ^ (-σ) ≤ t ^ (-σ) := by
        intro t ht
        have ht0 : 0 < t := hk1.trans_le ht.1
        rw [Real.rpow_neg (by positivity), Real.rpow_neg ht0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ht0 σ)
          (Real.rpow_le_rpow ht0.le ht.2 (by linarith))
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hk_le intervalIntegrable_const
        hcont.intervalIntegrable hle_pt
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at h1
      exact h1
    have hint_eval : (∫ t in (1 : ℝ)..((K + 1 : ℕ) : ℝ), t ^ (-σ)) ≤ 1 / (σ - 1) := by
      have hne : -σ ≠ -1 := by linarith
      have h0not : (0 : ℝ) ∉ uIcc (1 : ℝ) ((K + 1 : ℕ) : ℝ) := by
        rw [uIcc_of_le (by norm_cast; omega : (1 : ℝ) ≤ (K + 1 : ℕ))]
        intro h0
        linarith [h0.1]
      rw [integral_rpow (Or.inr ⟨hne, h0not⟩), Real.one_rpow]
      have hden : -σ + 1 = -(σ - 1) := by ring
      rw [hden, div_neg, sub_div, neg_sub]
      have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) ^ (-(σ - 1)) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
      have : 0 < ((K + 1 : ℕ) : ℝ) ^ (-(σ - 1)) / (σ - 1) := div_pos hKpos hσ1
      linarith
    calc ∑ k ∈ Finset.range K, ((k + 2 : ℕ) : ℝ) ^ (-σ)
        ≤ ∑ k ∈ Finset.range K, ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), t ^ (-σ) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ∫ t in (1 : ℝ)..((K + 1 : ℕ) : ℝ), t ^ (-σ) := hsum_int K
      _ ≤ 1 / (σ - 1) := hint_eval

/-- Bound `∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1 / 2) ≤ 2 + 2 * Real.log N` for `1 ≤ N`. -/
private lemma sum_inv_add_half_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2)) ≤ 2 + 2 * Real.log N := by
  cases N with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_div_one_div]
    have htail : (∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 2)) ≤
        2 * Real.log (m + 1 : ℕ) := by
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
          field_simp [hk2.ne']
          push_cast; ring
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
              (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
        _ = 2 * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ)) := by
            congr 1
            exact Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) m
        _ = 2 * Real.log (m + 1 : ℕ) := by simp
    linarith

/-- Helper: `Real.log 2 > 1 / 2`. -/
private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- Helper: `1 < Real.log 3`. -/
private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

/-- **Truncated Perron formula for absolutely convergent Dirichlet series**:
Let `a : ℕ → ℂ` satisfy `‖a n‖ ≤ B` for all `n ≥ 1` (`B ≥ 0`), and set
`F(s) := ∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ s else 0`.
For `1 < σ ≤ 2`, `0 < T`, `1 ≤ N`, and `x = (N : ℝ) + 1 / 2`:
`‖(∑ n ∈ Finset.Icc 1 N, a n) - (1 / (2 * Real.pi)) * ∫ t in (-T)..T, F (σ + t * I) * x ^ (σ + t * I) / (σ + t * I)‖`
`≤ 8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x))`. -/
theorem truncated_perron_dirichlet {a : ℕ → ℂ} {B σ T : ℝ} {N : ℕ}
    (hB : 0 ≤ B) (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B)
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) (hN : 1 ≤ N) :
    let x : ℝ := (N : ℝ) + 1 / 2
    let F : ℂ → ℂ := fun s => ∑' n : ℕ, if 1 ≤ n then a n / (n : ℂ) ^ s else 0
    ‖(∑ n ∈ Finset.Icc 1 N, a n) -
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          F ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := by
  intro x F
  have hσ0 : 0 < σ := zero_lt_one.trans hσ1
  have hx1 : (1 : ℝ) < x := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxσ_ge : x ≤ x ^ σ := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ σ := Real.rpow_le_rpow_of_exponent_le hx1.le hσ1.le
  have hlog2x_ge : (1 : ℝ) ≤ Real.log (2 * x) := by
    have h3 : (3 : ℝ) ≤ 2 * x := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp [x]
      linarith
    exact one_lt_log_three.le.trans (Real.log_le_log (by norm_num) h3)
  have hlog2x_pos : 0 < Real.log (2 * x) := zero_lt_one.trans_le hlog2x_ge
  have hσm1 : 0 < σ - 1 := sub_pos.mpr hσ1
  -- Summability of `n ↦ (n : ℝ) ^ (-σ)` for `n ≥ 1`.
  have hsum_rpow : Summable (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) := by
    have h0 := (Real.summable_nat_rpow_inv (p := σ)).mpr hσ1
    refine h0.congr fun n => ?_
    by_cases hn : 1 ≤ n
    · simp [hn, Real.rpow_neg]
    · have hn0 : n = 0 := by omega
      simp [hn0, Real.zero_rpow hσ0.ne']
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
    congr 1; ext n
    split_ifs <;> simp
  -- Prove termwise integrability on `Ioc (-T) T` and summability of `L¹` norms.
  have hg_norm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖g n t‖ ≤ (B * x ^ σ / σ) * (if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) := by
    intro n t
    by_cases hn : 1 ≤ n
    · simp only [g, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_div, norm_mul, norm_div, norm_ofReal_cpow hx0,
        show ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          (((n : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) by simp,
        norm_ofReal_cpow hn_pos]
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [hre]
      have hnorm_s : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
        simpa [abs_of_pos hσ0] using this
      calc ‖a n‖ / (n : ℝ) ^ σ * x ^ σ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ B / (n : ℝ) ^ σ * x ^ σ / σ := by
            have h1 : ‖a n‖ / (n : ℝ) ^ σ * x ^ σ ≤ B / (n : ℝ) ^ σ * x ^ σ := by
              gcongr; exact ha n hn
            exact div_le_div₀ (by positivity) h1 hσ0 hnorm_s
        _ = B * x ^ σ / σ * (n : ℝ) ^ (-σ) := by
            rw [Real.rpow_neg hn_pos.le]; ring
    · simp [g, hn]
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Ioc (-T) T) volume := by
    intro n
    by_cases hn : 1 ≤ n
    · have hcont : Continuous (g n) := by
        simp only [g, hn, ↓reduceIte]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hne_s : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h0 => by
          have := congr_arg Complex.re h0; simp at this; exact hσ0.ne' this
        have hcpow_n : ∀ t : ℝ, (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            Complex.exp ((Real.log (n : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun t => by
          simpa using ofReal_cpow_eq_exp_log hn_pos ((σ : ℂ) + (t : ℂ) * Complex.I)
        have hcpow_x : ∀ t : ℝ, (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
            Complex.exp ((Real.log x : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) := fun t =>
          ofReal_cpow_eq_exp_log hx0 ((σ : ℂ) + (t : ℂ) * Complex.I)
        simp_rw [hcpow_n, hcpow_x]
        refine ((continuous_const.div (by fun_prop) fun t => Complex.exp_ne_zero _).mul
          (by fun_prop)).div (by fun_prop) hne_s
      exact hcont.integrableOn_Ioc
    · simp only [g, hn, ↓reduceIte]
      exact integrableOn_zero
  have hsum_int_norm : Summable fun n : ℕ => ∫ t in Ioc (-T) T, ‖g n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hsum_rpow.mul_left ((2 * T) * (B * x ^ σ / σ)))
    have hle : (∫ t in Ioc (-T) T, ‖g n t‖) ≤
        ∫ _ in Ioc (-T) T, (B * x ^ σ / σ) * (if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) :=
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
          rw [ofReal_cpow_eq_exp_log (div_pos hx0 hn_pos),
            ofReal_cpow_eq_exp_log hx0,
            show ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
              (((n : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) by simp,
            ofReal_cpow_eq_exp_log hn_pos,
            Real.log_div hx0.ne' hn_pos.ne', ofReal_sub, sub_mul, Complex.exp_sub]
        rw [hdiv]
        ring
      simp_rw [hterm_eq]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      ring
    · simp [g, hn]
  -- Write the finite sum `∑ n ∈ Icc 1 N, a n` as a `tsum` and subtract termwise.
  have hfin_tsum : (∑ n ∈ Finset.Icc 1 N, a n) =
      ∑' n : ℕ, if 1 ≤ n ∧ n ≤ N then a n else 0 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      simp [hn]
    · intro n hn
      rw [Finset.mem_Icc] at hn
      simp [hn]
  -- Termwise error `err n`.
  let err : ℕ → ℂ := fun n =>
    if 1 ≤ n then
      a n * ((if n ≤ N then (1 : ℂ) else 0) - perronIntegral (x / n) σ T)
    else 0
  -- Bounding function `bound n`.
  let bound : ℕ → ℝ := fun n =>
    if 1 ≤ n then B * ((x / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|)) else 0
  have herr_le : ∀ n : ℕ, ‖err n‖ ≤ bound n := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [err, bound, hn, ↓reduceIte, norm_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hratio_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      by_cases hnN : n ≤ N
      · simp only [hnN, ↓reduceIte]
        have hgt1 : 1 < x / (n : ℝ) := by
          rw [one_lt_div hn_pos]
          have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
          dsimp [x]; linarith
        have hlog_pos : 0 < Real.log (x / (n : ℝ)) := Real.log_pos hgt1
        rw [norm_sub_rev, abs_of_pos hlog_pos]
        exact mul_le_mul (ha n hn) (truncated_perron_single_gt_one hgt1 hσ0 hT)
          (norm_nonneg _) hB
      · simp only [hnN, ↓reduceIte, zero_sub, norm_neg]
        have hlt1 : x / (n : ℝ) < 1 := by
          rw [div_lt_one hn_pos]
          have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show N + 1 ≤ n by omega)
          dsimp [x]; linarith
        exact mul_le_mul (ha n hn) (truncated_perron_single_lt_one hratio_pos hlt1 hσ0 hT)
          (norm_nonneg _) hB
    · simp [err, bound, hn]
  -- Split `bound n` into far terms (`n ≤ x/2` or `n ≥ 2x`) and near terms (`x/2 < n ≤ 2N`).
  let farBound : ℕ → ℝ := fun n =>
    if 1 ≤ n ∧ ((n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ)) then
      (B / (Real.pi * T)) * (2 * x ^ σ * (n : ℝ) ^ (-σ))
    else 0
  let nearL : ℕ → ℝ := fun n =>
    if 1 ≤ n ∧ n ≤ N ∧ x / 2 < (n : ℝ) then
      (B / (Real.pi * T)) * (4 * x / (x - (n : ℝ)))
    else 0
  let nearR : ℕ → ℝ := fun n =>
    if N + 1 ≤ n ∧ n ≤ 2 * N then
      (B / (Real.pi * T)) * (2 * x / ((n : ℝ) - x))
    else 0
  have hbound_le_split : ∀ n : ℕ, bound n ≤ farBound n + nearL n + nearR n := by
    intro n
    by_cases hn : 1 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hratio_pos : 0 < x / (n : ℝ) := div_pos hx0 hn_pos
      have hfar0 : 0 ≤ farBound n := by dsimp [farBound]; split_ifs <;> positivity
      have hnearL0 : 0 ≤ nearL n := by
        dsimp [nearL]
        split_ifs with h
        · have : (n : ℝ) < x := by
            have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.1
            dsimp [x]; linarith
          have : 0 < x - (n : ℝ) := sub_pos.mpr this
          positivity
        · exact le_rfl
      have hnearR0 : 0 ≤ nearR n := by
        dsimp [nearR]
        split_ifs with h
        · have : x < (n : ℝ) := by
            have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h.1
            dsimp [x]; linarith
          have : 0 < (n : ℝ) - x := sub_pos.mpr this
          positivity
        · exact le_rfl
      by_cases hfar : (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ)
      · -- Far case: `|log(x/n)| ≥ log 2 > 1/2`.
        have hlog_ge : (1 : ℝ) / 2 ≤ |Real.log (x / (n : ℝ))| := by
          rcases hfar with hle | hge
          · have h2 : (2 : ℝ) ≤ x / (n : ℝ) := by
              rw [le_div_iff₀ hn_pos]; linarith
            have hlog2 := half_lt_log_two.le.trans (Real.log_le_log (by norm_num) h2)
            exact hlog2.trans (le_abs_self _)
          · have h2 : (2 : ℝ) ≤ (n : ℝ) / x := by
              rw [le_div_iff₀ hx0]; linarith
            have hlog2 := half_lt_log_two.le.trans (Real.log_le_log (by norm_num) h2)
            rw [Real.log_div hn_pos.ne' hx0.ne'] at hlog2
            rw [Real.log_div hx0.ne' hn_pos.ne']
            exact hlog2.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
        have hstep : bound n ≤ farBound n := by
          simp only [bound, farBound, hn, hfar, and_self, ↓reduceIte]
          rw [Real.div_rpow hx0.le hn_pos.le, Real.rpow_neg hn_pos.le]
          have h1 : x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|) ≤
              x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * (1 / 2)) := by
            gcongr
          calc B * (x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
              ≤ B * (x ^ σ / (n : ℝ) ^ σ / (Real.pi * T * (1 / 2))) := by gcongr
            _ = B / (Real.pi * T) * (2 * x ^ σ * ((n : ℝ) ^ σ)⁻¹) := by
                field_simp [Real.pi_ne_zero, hT.ne']
        linarith
      · push Not at hfar
        have hle2N : n ≤ 2 * N := by
          have : (n : ℝ) < (2 * N + 1 : ℕ) := by
            have : (2 * x : ℝ) = (2 * N + 1 : ℕ) := by dsimp [x]; push_cast; ring
            linarith [hfar.2]
          exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
        by_cases hnN : n ≤ N
        · -- Near-left case: `x/2 < n ≤ N`.
          have hstep : bound n ≤ nearL n := by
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
              exact (by linarith : 1 - (n : ℝ) / x ≤ Real.log x - Real.log (n : ℝ)).trans
                (le_abs_self _)
            have hpos_num : 0 < (x - (n : ℝ)) / x := div_pos (sub_pos.mpr hnx) hx0
            calc B * ((x / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
                ≤ B * (4 / (Real.pi * T * ((x - (n : ℝ)) / x))) := by gcongr
              _ = B / (Real.pi * T) * (4 * x / (x - (n : ℝ))) := by
                  field_simp [Real.pi_ne_zero, hT.ne', hx0.ne', (sub_pos.mpr hnx).ne']
          linarith
        · -- Near-right case: `N + 1 ≤ n ≤ 2 * N`.
          have hn1 : N + 1 ≤ n := by omega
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
              have h4 : 1 - x / (n : ℝ) ≤ -Real.log (x / (n : ℝ)) := by linarith
              exact (h2.trans h4).trans (neg_le_abs _)
            have hpos_num : 0 < ((n : ℝ) - x) / (2 * x) := div_pos (sub_pos.mpr hxn) (by positivity)
            calc B * ((x / (n : ℝ)) ^ σ / (Real.pi * T * |Real.log (x / (n : ℝ))|))
                ≤ B * (1 / (Real.pi * T * (((n : ℝ) - x) / (2 * x)))) := by gcongr
              _ = B / (Real.pi * T) * (2 * x / ((n : ℝ) - x)) := by
                  field_simp [Real.pi_ne_zero, hT.ne', hx0.ne', (sub_pos.mpr hxn).ne']
          linarith
    · have hn0 : n = 0 := by omega
      subst hn0
      simp [bound, farBound, nearL, nearR]
  -- Summability of `farBound`, `nearL`, `nearR`, hence `bound`, hence `err`.
  have hsum_far : Summable farBound := by
    refine Summable.of_nonneg_of_le (fun n => by dsimp [farBound]; split_ifs <;> positivity)
      (fun n => ?_) (hsum_rpow.mul_left ((B / (Real.pi * T)) * (2 * x ^ σ)))
    dsimp [farBound]
    split_ifs with h1 h2
    · exact le_of_eq (by ring)
    · exfalso; exact h2 h1.1
    · positivity
    · simp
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
    Summable.of_nonneg_of_le (fun n => by dsimp [bound]; split_ifs <;> positivity)
      hbound_le_split ((hsum_far.add hsum_nearL).add hsum_nearR)
  have hsum_err : Summable err := Summable.of_norm_bounded hsum_bound herr_le
  have hsum_fin : Summable (fun n : ℕ => if 1 ≤ n ∧ n ≤ N then a n else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => by
      rw [Finset.mem_Icc] at hn; simp [hn]
  have hsum_perron : Summable (fun n : ℕ => if 1 ≤ n then a n * perronIntegral (x / n) σ T else 0) := by
    have heq : (fun n : ℕ => if 1 ≤ n then a n * perronIntegral (x / n) σ T else 0) =
        fun n => (if 1 ≤ n ∧ n ≤ N then a n else 0) - err n := by
      ext n
      by_cases hn : 1 ≤ n
      · by_cases hnN : n ≤ N
        · simp [err, hn, hnN]; ring
        · simp [err, hn, hnN]
      · simp [err, hn]
    rw [heq]
    exact hsum_fin.sub hsum_err
  -- Express total error as `∑' n, err n`.
  have hdiff_eq : (∑ n ∈ Finset.Icc 1 N, a n) -
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          F ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ∑' n : ℕ, err n := by
    rw [hfin_tsum, hinterchange, ← hsum_fin.tsum_sub hsum_perron]
    congr 1; ext n
    by_cases hn : 1 ≤ n
    · by_cases hnN : n ≤ N
      · simp [err, hn, hnN]; ring
      · simp [err, hn, hnN]
    · simp [err, hn]
  rw [hdiff_eq]
  -- Bound each of the three sums: `∑' farBound`, `∑' nearL`, `∑' nearR`.
  have htsum_far_le : (∑' n : ℕ, farBound n) ≤
      (B / (Real.pi * T)) * (4 * x ^ σ / (σ - 1)) := by
    have hle1 : (∑' n : ℕ, farBound n) ≤
        ∑' n : ℕ, ((B / (Real.pi * T)) * (2 * x ^ σ)) * (if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) := by
      refine hsum_far.tsum_le_tsum (fun n => ?_) (hsum_rpow.mul_left _)
      dsimp [farBound]
      split_ifs with h1 h2
      · exact le_of_eq (by ring)
      · exfalso; exact h2 h1.1
      · positivity
      · simp
    rw [tsum_mul_left] at hle1
    have hshift : (∑' n : ℕ, if 1 ≤ n then (n : ℝ) ^ (-σ) else 0) =
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      rw [hsum_rpow.tsum_eq_zero_add]
      simp
    rw [hshift] at hle1
    have hzeta := tsum_nat_rpow_neg_le hσ1
    have h1le : 1 ≤ 1 / (σ - 1) := by rw [le_div_iff₀ hσm1]; linarith
    have h2le : 1 + 1 / (σ - 1) ≤ 2 / (σ - 1) := by
      rw [show (2 : ℝ) / (σ - 1) = 1 / (σ - 1) + 1 / (σ - 1) by ring]
      linarith
    calc ∑' n : ℕ, farBound n
        ≤ (B / (Real.pi * T)) * (2 * x ^ σ) * (1 + 1 / (σ - 1)) :=
          hle1.trans (mul_le_mul_of_nonneg_left hzeta (by positivity))
      _ ≤ (B / (Real.pi * T)) * (2 * x ^ σ) * (2 / (σ - 1)) := by gcongr
      _ = (B / (Real.pi * T)) * (4 * x ^ σ / (σ - 1)) := by ring
  have htsum_nearL_le : (∑' n : ℕ, nearL n) ≤
      (B / (Real.pi * T)) * (16 * x ^ σ * Real.log (2 * x)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      dsimp [nearL]; split_ifs with h
      · exfalso; rcases hn with h1 | h2 <;> omega
      · rfl)]
    have hle1 : (∑ n ∈ Finset.Icc 1 N, nearL n) ≤
        ∑ n ∈ Finset.Icc 1 N, (B / (Real.pi * T)) * (4 * x / (x - (n : ℝ))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hnx : 0 < x - (n : ℝ) := by
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
        dsimp [x]; linarith
      dsimp [nearL]
      split_ifs
      · exact le_rfl
      · positivity
    have hreidx : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (x - (n : ℝ))) =
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      refine Finset.sum_nbij' (fun n => N - n) (fun k => N - k) ?_ ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        dsimp [x]
        congr 1
        rw [Nat.cast_sub hn.2]
        ring
    have hsum_eq : (∑ n ∈ Finset.Icc 1 N, (B / (Real.pi * T)) * (4 * x / (x - (n : ℝ)))) =
        (B / (Real.pi * T)) * (4 * x) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (x - (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith)
    calc ∑ n ∈ Finset.Icc 1 N, nearL n
        ≤ (B / (Real.pi * T)) * (4 * x) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
          rw [← hreidx, ← hsum_eq]; exact hle1
      _ ≤ (B / (Real.pi * T)) * (4 * x) * (2 + 2 * Real.log N) := by
          gcongr; exact sum_inv_add_half_le hN
      _ ≤ (B / (Real.pi * T)) * (4 * x ^ σ) * (4 * Real.log (2 * x)) := by
          have h4log : 2 + 2 * Real.log N ≤ 4 * Real.log (2 * x) := by linarith
          have h4x : 4 * x ≤ 4 * x ^ σ := by linarith
          gcongr
      _ = (B / (Real.pi * T)) * (16 * x ^ σ * Real.log (2 * x)) := by ring
  have htsum_nearR_le : (∑' n : ℕ, nearR n) ≤
      (B / (Real.pi * T)) * (8 * x ^ σ * Real.log (2 * x)) := by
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
      · intro k hk; omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        dsimp [x]
        congr 1
        rw [Nat.cast_sub hn.1]
        push_cast; ring
    have hsum_eq : (∑ n ∈ Finset.Icc (N + 1) (2 * N), nearR n) =
        (B / (Real.pi * T)) * (2 * x) * ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      simp only [nearR, hn.1, hn.2, and_self, ↓reduceIte]
      ring
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by exact_mod_cast hN) (by dsimp [x]; linarith)
    calc ∑ n ∈ Finset.Icc (N + 1) (2 * N), nearR n
        = (B / (Real.pi * T)) * (2 * x) * ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
          rw [hsum_eq, hreidx]
      _ ≤ (B / (Real.pi * T)) * (2 * x) * (2 + 2 * Real.log N) := by
          gcongr; exact sum_inv_add_half_le hN
      _ ≤ (B / (Real.pi * T)) * (2 * x ^ σ) * (4 * Real.log (2 * x)) := by
          have h4log : 2 + 2 * Real.log N ≤ 4 * Real.log (2 * x) := by linarith
          have h2x : 2 * x ≤ 2 * x ^ σ := by linarith
          gcongr
      _ = (B / (Real.pi * T)) * (8 * x ^ σ * Real.log (2 * x)) := by ring
  -- Combine all bounds using `24 / π ≤ 8`.
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have htotal : (∑' n : ℕ, bound n) ≤
      8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := by
    have h1 : (∑' n : ℕ, bound n) ≤
        (∑' n : ℕ, farBound n) + (∑' n : ℕ, nearL n) + (∑' n : ℕ, nearR n) := by
      rw [← hsum_far.tsum_add hsum_nearL, ← (hsum_far.add hsum_nearL).tsum_add hsum_nearR]
      exact hsum_bound.tsum_le_tsum hbound_le_split ((hsum_far.add hsum_nearL).add hsum_nearR)
    have h2 : (B / (Real.pi * T)) * (4 * x ^ σ / (σ - 1)) +
        (B / (Real.pi * T)) * (16 * x ^ σ * Real.log (2 * x)) +
        (B / (Real.pi * T)) * (8 * x ^ σ * Real.log (2 * x)) ≤
        (24 / Real.pi) * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := by
      have hrew : (B / (Real.pi * T)) * (4 * x ^ σ / (σ - 1)) +
          (B / (Real.pi * T)) * (16 * x ^ σ * Real.log (2 * x)) +
          (B / (Real.pi * T)) * (8 * x ^ σ * Real.log (2 * x)) =
          (B / (Real.pi * T)) * x ^ σ * (4 * (1 / (σ - 1)) + 24 * Real.log (2 * x)) := by ring
      rw [hrew]
      have hrew2 : (24 / Real.pi) * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) =
          (B / (Real.pi * T)) * x ^ σ * (24 * (1 / (σ - 1)) + 24 * Real.log (2 * x)) := by ring
      rw [hrew2]
      gcongr
      have : 0 < 1 / (σ - 1) := div_pos zero_lt_one hσm1
      linarith
    have h24pi : 24 / Real.pi ≤ 8 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    calc ∑' n : ℕ, bound n
        ≤ (24 / Real.pi) * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := by
          linarith [h1, htsum_far_le, htsum_nearL_le, htsum_nearR_le, h2]
      _ ≤ 8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := by
          gcongr
  calc ‖∑' n : ℕ, err n‖ ≤ ∑' n : ℕ, ‖err n‖ := norm_tsum_le_tsum_norm hsum_err.norm
    _ ≤ ∑' n : ℕ, bound n := hsum_err.norm.tsum_le_tsum herr_le hsum_bound
    _ ≤ 8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := htotal

/-- **Truncated Perron formula for finite Dirichlet polynomials**:
Let `F(s) := ∑ n ∈ Finset.Icc 1 M, a n / (n : ℂ) ^ s` with `‖a n‖ ≤ B` for `1 ≤ n ≤ M` (`B ≥ 0`).
For `1 ≤ N ≤ M`, `1 < σ ≤ 2`, `0 < T`, and `x = (N : ℝ) + 1 / 2`:
`‖(∑ n ∈ Finset.Icc 1 N, a n) - (1 / (2 * Real.pi)) * ∫ t in (-T)..T, F (σ + t * I) * x ^ (σ + t * I) / (σ + t * I)‖`
`≤ 8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x))`. -/
theorem truncated_perron_finite_sum {a : ℕ → ℂ} {B σ T : ℝ} {M N : ℕ}
    (hB : 0 ≤ B) (ha : ∀ n ∈ Finset.Icc 1 M, ‖a n‖ ≤ B)
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (hT : 0 < T) (hN : 1 ≤ N) (hNM : N ≤ M) :
    let x : ℝ := (N : ℝ) + 1 / 2
    let F : ℂ → ℂ := fun s => ∑ n ∈ Finset.Icc 1 M, a n / (n : ℂ) ^ s
    ‖(∑ n ∈ Finset.Icc 1 N, a n) -
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-T)..T,
          F ((σ : ℂ) + (t : ℂ) * Complex.I) *
            ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
            ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      8 * B * (x ^ σ / T) * (1 / (σ - 1) + Real.log (2 * x)) := by
  intro x F
  let a' : ℕ → ℂ := fun n => if n ≤ M then a n else 0
  have ha' : ∀ n : ℕ, 1 ≤ n → ‖a' n‖ ≤ B := by
    intro n hn
    dsimp [a']
    split_ifs with h
    · exact ha n (Finset.mem_Icc.mpr ⟨hn, h⟩)
    · simpa using hB
  have hmain := truncated_perron_dirichlet (a := a') hB ha' hσ1 hσ2 hT hN
  have hsum_eq : (∑ n ∈ Finset.Icc 1 N, a' n) = ∑ n ∈ Finset.Icc 1 N, a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have : n ≤ M := (Finset.mem_Icc.mp hn).2.trans hNM
    simp [a', this]
  have hF_eq : ∀ s : ℂ, (∑' n : ℕ, if 1 ≤ n then a' n / (n : ℂ) ^ s else 0) = F s := by
    intro s
    rw [tsum_eq_sum (s := Finset.Icc 1 M)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      simp [a', hn.1, hn.2]
    · intro n hn
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h1 | h2
      · have : ¬ (1 ≤ n) := by omega
        simp [this]
      · have : ¬ (n ≤ M) := by omega
        simp [a', this]
  simpa only [hsum_eq, hF_eq] using hmain

end TruncatedPerron

/-! ## Section 4: Smooth Mellin Inversion & Rapid Decay -/

section SmoothMellin

/-- The Mellin transform on the vertical line `Re s = 0` (with frequency `v ∈ ℝ`):
`mellinHat w v = ∫_{0}^{∞} w(x) x^{iv - 1} dx`.
When `Function.support w ⊆ Set.Icc a b` (`0 < a ≤ b`), this coincides with
`∫ x in a..b, (w x : ℂ) * (x : ℂ) ^ (Complex.I * (v : ℂ) - 1)`. -/
noncomputable def mellinHat (w : ℝ → ℝ) (v : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (w x : ℂ) * (x : ℂ) ^ (Complex.I * (v : ℂ) - 1)

/-- Explicit rapid-decay constant for `mellinHat w v` at order `M`. -/
noncomputable def mellinDecayConst (w : ℝ → ℝ) (M : ℕ) : ℝ :=
  2 ^ M * ((2 * Real.pi) ^ M * (∫ u : ℝ, ‖(w (Real.exp u) : ℂ)‖) +
    ∫ u : ℝ, ‖iteratedDeriv M (fun u : ℝ => (w (Real.exp u) : ℂ)) u‖)

lemma mellinDecayConst_nonneg (w : ℝ → ℝ) (M : ℕ) : 0 ≤ mellinDecayConst w M := by
  unfold mellinDecayConst
  have h1 : 0 ≤ ∫ u : ℝ, ‖(w (Real.exp u) : ℂ)‖ := integral_nonneg fun _ => norm_nonneg _
  have h2 : 0 ≤ ∫ u : ℝ, ‖iteratedDeriv M (fun u : ℝ => (w (Real.exp u) : ℂ)) u‖ :=
    integral_nonneg fun _ => norm_nonneg _
  positivity

/-- When `Function.support w ⊆ Set.Icc a b` (`0 < a ≤ b`), `mellinHat w v` equals the interval
integral `∫ x in a..b, (w x : ℂ) * (x : ℂ) ^ (Complex.I * (v : ℂ) - 1)`. -/
lemma mellinHat_eq_intervalIntegral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {w : ℝ → ℝ} (hsupp : Function.support w ⊆ Icc a b) (v : ℝ) :
    mellinHat w v = ∫ x in a..b, (w x : ℂ) * (x : ℂ) ^ (Complex.I * (v : ℂ) - 1) := by
  unfold mellinHat
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_le hx.1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun x hx => ?_
  have hwx : w x = 0 := by
    by_contra hne
    exact hx.2 (hsupp hne)
  simp [hwx]

/-- Change of variables `x = e^u`: `mellinHat w v` equals the Fourier transform of
`u ↦ (w (Real.exp u) : ℂ)` evaluated at `-v / (2 * π)`. -/
lemma mellinHat_eq_fourier {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {w : ℝ → ℝ} (hsupp : Function.support w ⊆ Icc a b) (v : ℝ) :
    mellinHat w v = 𝓕 (fun u : ℝ => (w (Real.exp u) : ℂ)) (-v / (2 * Real.pi)) := by
  have hb : 0 < b := ha.trans_le hab
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  rw [mellinHat_eq_intervalIntegral ha hab hsupp v]
  -- Apply substitution `x = Real.exp u` on `[Real.log a, Real.log b]`.
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := Real.log a) (b := Real.log b)
    (f := Real.exp) (f' := Real.exp)
    (g := fun x : ℝ => (w x : ℂ) * (x : ℂ) ^ (Complex.I * (v : ℂ) - 1))
    Real.continuous_exp.continuousOn
    (fun u _ => Real.hasDerivAt_exp u)
    (fun u _ => (Real.exp_pos u).le)
  rw [Real.exp_log ha, Real.exp_log hb] at hsubst
  rw [← hsubst]
  -- Simplify the integrand `Real.exp u • ((w (Real.exp u) : ℂ) * (Real.exp u) ^ (I * v - 1))`.
  have hint_eq : ∀ u : ℝ,
      Real.exp u • ((w (Real.exp u) : ℂ) * ((Real.exp u : ℝ) : ℂ) ^ (Complex.I * (v : ℂ) - 1)) =
        Complex.exp (((-2 * Real.pi * u * (-v / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) •
          (w (Real.exp u) : ℂ) := by
    intro u
    rw [Complex.real_smul, smul_eq_mul,
      ofReal_cpow_eq_exp_log (Real.exp_pos u), Real.log_exp]
    have hexp_eq : ((Real.exp u : ℝ) : ℂ) = Complex.exp (u : ℂ) := Complex.ofReal_exp u
    rw [hexp_eq]
    have h1 : Complex.exp (u : ℂ) * ((w (Real.exp u) : ℂ) * Complex.exp ((u : ℂ) * (Complex.I * (v : ℂ) - 1))) =
        Complex.exp ((u : ℂ) + (u : ℂ) * (Complex.I * (v : ℂ) - 1)) * (w (Real.exp u) : ℂ) := by
      rw [Complex.exp_add]; ring
    rw [h1]
    congr 2
    have hreal : -2 * Real.pi * u * (-v / (2 * Real.pi)) = u * v := by
      field_simp [Real.pi_ne_zero]
    rw [hreal]
    push_cast
    ring
  simp_rw [Function.comp_apply, hint_eq]
  rw [Real.fourier_real_eq_integral_exp_smul,
    intervalIntegral.integral_of_le hlog_le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  have hwu : w (Real.exp u) = 0 := by
    by_contra hne
    have hmem := hsupp hne
    apply hu
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp u]; exact Real.log_le_log ha hmem.1
    · rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hmem.2
  simp [hwu]

/-- Compact support is preserved by `iteratedDeriv k`. -/
private lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Auxiliary: `u ↦ (w (Real.exp u) : ℂ)` is smooth (`C^∞`) with compact support in `[log a, log b]`. -/
private lemma contDiff_and_hasCompactSupport_comp_exp {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Icc a b) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (w (Real.exp u) : ℂ)) ∧
      HasCompactSupport (fun u : ℝ => (w (Real.exp u) : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp (hw.comp Real.contDiff_exp), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := Real.log a) (b := Real.log b)) ?_
  intro u hu
  simp only [Function.mem_support, ne_eq, ofReal_eq_zero] at hu
  have hmem := hsupp hu
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp u]; exact Real.log_le_log ha hmem.1
  · rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hmem.2

/-- Elementary inequality `(1 + x) ^ M ≤ 2 ^ M * (1 + x ^ M)` for `x ≥ 0`. -/
private lemma one_add_pow_le_two_pow_mul_one_add_pow {x : ℝ} (hx : 0 ≤ x) (M : ℕ) :
    (1 + x) ^ M ≤ 2 ^ M * (1 + x ^ M) := by
  have h1 : 1 + x ≤ 2 * max 1 x := by
    rcases le_total 1 x with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  calc (1 + x) ^ M ≤ (2 * max 1 x) ^ M := pow_le_pow_left₀ (by positivity) h1 M
    _ = 2 ^ M * (max 1 x) ^ M := mul_pow _ _ _
    _ ≤ 2 ^ M * (1 + x ^ M) := by
        gcongr
        rcases le_total 1 x with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hx M]

/-- **Explicit rapid decay of `mellinHat w v`**:
For `w : ℝ → ℝ` smooth with `Function.support w ⊆ Set.Icc a b` (`0 < a < b`),
every `M : ℕ`, and every `v : ℝ`,
`‖mellinHat w v‖ ≤ mellinDecayConst w M / (1 + |v|) ^ M`. -/
theorem mellinHat_rapid_decay_explicit {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Icc a b)
    (M : ℕ) (v : ℝ) :
    ‖mellinHat w v‖ ≤ mellinDecayConst w M / (1 + |v|) ^ M := by
  let g : ℝ → ℂ := fun u => (w (Real.exp u) : ℂ)
  obtain ⟨hg_smooth, hg_supp⟩ := contDiff_and_hasCompactSupport_comp_exp ha hab.le hw hsupp
  have hg_contM : ContDiff ℝ M g := hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_int : ∀ k ≤ M, Integrable (iteratedDeriv k g) := fun k _ =>
    (hg_smooth.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hg_supp k)
  rw [mellinHat_eq_fourier ha hab.le hsupp v]
  have hbase := Real.one_add_pow_mul_norm_fourier_le hg_contM hg_int (-v / (2 * Real.pi))
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpow_le : (1 + |v|) ^ M ≤
      2 ^ M * (2 * Real.pi) ^ M * (1 + |-v / (2 * Real.pi)| ^ M) := by
    have h1 := one_add_pow_le_two_pow_mul_one_add_pow (abs_nonneg v) M
    have h2 : 1 + |v| ^ M ≤ (2 * Real.pi) ^ M * (1 + |-v / (2 * Real.pi)| ^ M) := by
      rw [abs_div, abs_neg, abs_of_pos h2pi_pos, div_pow, mul_add, mul_one,
        mul_div_cancel₀ _ (pow_ne_zero M h2pi_pos.ne')]
      gcongr
      exact one_le_pow₀ h2pi_ge1
    calc (1 + |v|) ^ M ≤ 2 ^ M * (1 + |v| ^ M) := h1
      _ ≤ 2 ^ M * ((2 * Real.pi) ^ M * (1 + |-v / (2 * Real.pi)| ^ M)) := by gcongr
      _ = 2 ^ M * (2 * Real.pi) ^ M * (1 + |-v / (2 * Real.pi)| ^ M) := by ring
  rw [le_div_iff₀ (pow_pos (by positivity) M)]
  calc ‖𝓕 g (-v / (2 * Real.pi))‖ * (1 + |v|) ^ M
      ≤ ‖𝓕 g (-v / (2 * Real.pi))‖ * (2 ^ M * (2 * Real.pi) ^ M * (1 + |-v / (2 * Real.pi)| ^ M)) := by
        gcongr
    _ = 2 ^ M * (2 * Real.pi) ^ M * ((1 + |-v / (2 * Real.pi)| ^ M) * ‖𝓕 g (-v / (2 * Real.pi))‖) := by
        ring
    _ ≤ 2 ^ M * (2 * Real.pi) ^ M *
          ((∫ u, ‖g u‖) + ((2 * Real.pi) ^ M)⁻¹ * ∫ u, ‖iteratedDeriv M g u‖) := by
        gcongr
    _ = mellinDecayConst w M := by
        unfold mellinDecayConst
        have hne : (2 * Real.pi) ^ M ≠ 0 := pow_ne_zero M h2pi_pos.ne'
        field_simp [hne]
        ring

/-- **Rapid decay of `mellinHat w v`**:
For every `M : ℕ`, there exists `C ≥ 0` such that `∀ v : ℝ, ‖mellinHat w v‖ ≤ C / (1 + |v|) ^ M`. -/
theorem mellinHat_rapid_decay {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Icc a b) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖mellinHat w v‖ ≤ C / (1 + |v|) ^ M :=
  ⟨mellinDecayConst w M, mellinDecayConst_nonneg w M,
    mellinHat_rapid_decay_explicit ha hab hw hsupp M⟩

/-- **Exact Smooth Mellin Inversion**:
For `w : ℝ → ℝ` smooth (`ContDiff ℝ (⊤ : ℕ∞)`) with `Function.support w ⊆ Set.Icc a b` (`0 < a < b`),
for every `x > 0`,
`(w x : ℂ) = (1 / (2 * Real.pi)) * ∫ v : ℝ, mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ))`. -/
theorem smooth_mellin_inversion_exact {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Icc a b)
    {x : ℝ} (hx : 0 < x) :
    (w x : ℂ) = (1 / (2 * (Real.pi : ℂ))) *
      ∫ v : ℝ, mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ)) := by
  let g : ℝ → ℂ := fun u => (w (Real.exp u) : ℂ)
  obtain ⟨hg_smooth, hg_supp⟩ := contDiff_and_hasCompactSupport_comp_exp ha hab.le hw hsupp
  have hg_int : Integrable g := hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
  -- Show `Integrable (𝓕 g)` using quadratic decay `Real.one_add_sq_mul_norm_fourier_le`.
  have hFg_int : Integrable (𝓕 g) := by
    have hg_cont2 : ContDiff ℝ 2 g := hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    have hg_int2 : ∀ k ≤ 2, Integrable (iteratedDeriv k g) := fun k _ =>
      (hg_smooth.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv hg_supp k)
    set C2 : ℝ := (∫ v, ‖g v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 g v‖
    have hcont_Fg : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg_int
    refine (integrable_inv_one_add_sq.const_mul C2).mono' hcont_Fg.aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    have hq := Real.one_add_sq_mul_norm_fourier_le hg_cont2 hg_int2 ξ
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    calc ‖𝓕 g ξ‖ ≤ C2 / (1 + ξ ^ 2) := (le_div_iff₀' hpos).mpr hq
      _ = C2 * (1 + ξ ^ 2)⁻¹ := div_eq_mul_inv _ _
  -- Apply Mathlib's Fourier inversion at `u = Real.log x`.
  have hinv := hg_smooth.continuous.fourierInv_fourier_eq hg_int hFg_int
  have hinv_at : 𝓕⁻ (𝓕 g) (Real.log x) = g (Real.log x) := congr_fun hinv (Real.log x)
  have hgx : g (Real.log x) = (w x : ℂ) := by simp [g, Real.exp_log hx]
  rw [← hgx, ← hinv_at, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  -- Substitute `ξ = -(2 * π)⁻¹ * v` using `Measure.integral_comp_mul_left`.
  have hcomp := Measure.integral_comp_mul_left
    (fun ξ : ℝ => Complex.exp (↑(-2 * Real.pi * ξ * -Real.log x) * Complex.I) • 𝓕 g ξ)
    (-(2 * Real.pi)⁻¹)
  have habs_c : |(-(2 * Real.pi)⁻¹)⁻¹| = 2 * Real.pi := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  rw [habs_c, Complex.real_smul] at hcomp
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  -- Express `∫ ξ, ...` as `(1 / (2 * π)) * ∫ v, ...`.
  have heq_int : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * -Real.log x) * Complex.I) • 𝓕 g ξ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * (-(2 * Real.pi)⁻¹ * v) * -Real.log x) * Complex.I) •
          𝓕 g (-(2 * Real.pi)⁻¹ * v) := by
    rw [hcomp, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc, one_div,
      inv_mul_cancel₀ h2pi_ne, one_mul]
  rw [heq_int]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  have harg : -(2 * Real.pi)⁻¹ * v = -v / (2 * Real.pi) := by ring
  rw [harg, ← mellinHat_eq_fourier ha hab.le hsupp v, smul_eq_mul, mul_comm]
  congr 1
  rw [ofReal_cpow_eq_exp_log hx]
  congr 1
  have hreal : -2 * Real.pi * (-v / (2 * Real.pi)) * -Real.log x = -Real.log x * v := by
    field_simp [Real.pi_ne_zero]
  rw [hreal]
  push_cast
  ring

/-- **Truncated Smooth Mellin Inversion (explicit constant)**:
For `w : ℝ → ℝ` smooth with `Function.support w ⊆ Set.Icc a b` (`0 < a < b`),
for every `M ≥ 2`, `x ∈ Set.Icc a b`, and `V > 0`:
`‖(w x : ℂ) - (1 / (2 * Real.pi)) * ∫ v in (-V)..V, mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ))‖`
`≤ (mellinDecayConst w M / (Real.pi * (M - 1 : ℝ))) / V ^ (M - 1)`. -/
theorem smooth_mellin_inversion_explicit {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Icc a b)
    {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : x ∈ Icc a b) {V : ℝ} (hV : 0 < V) :
    ‖(w x : ℂ) - (1 / (2 * (Real.pi : ℂ))) *
      ∫ v in (-V)..V, mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤
      (mellinDecayConst w M / (Real.pi * ((M - 1 : ℕ) : ℝ))) / V ^ (M - 1) := by
  have hx0 : 0 < x := ha.trans_le hx.1
  let h : ℝ → ℂ := fun v => mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ))
  have hnorm_phase : ∀ v : ℝ, ‖(x : ℂ) ^ (-Complex.I * (v : ℂ))‖ = 1 := by
    intro v
    rw [norm_ofReal_cpow hx0]
    have hre : (-Complex.I * (v : ℂ)).re = 0 := by simp
    rw [hre, Real.rpow_zero]
  have hnorm_h : ∀ v : ℝ, ‖h v‖ = ‖mellinHat w v‖ := fun v => by
    dsimp [h]
    rw [norm_mul, hnorm_phase, mul_one]
  have hdecay : ∀ v : ℝ, ‖h v‖ ≤ mellinDecayConst w M / (1 + |v|) ^ M := fun v => by
    rw [hnorm_h]
    exact mellinHat_rapid_decay_explicit ha hab hw hsupp M v
  -- Show `h` is integrable on `ℝ` (using `M ≥ 2` decay).
  have hcont_h : Continuous h := by
    let g : ℝ → ℂ := fun u => (w (Real.exp u) : ℂ)
    obtain ⟨hg_smooth, hg_supp⟩ := contDiff_and_hasCompactSupport_comp_exp ha hab.le hw hsupp
    have hcont_Fg : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp)
    have hcont_mellin : Continuous (mellinHat w) := by
      have : mellinHat w = fun v => 𝓕 g (-v / (2 * Real.pi)) :=
        funext (mellinHat_eq_fourier ha hab.le hsupp)
      rw [this]
      exact hcont_Fg.comp (continuous_id.neg.div_const _)
    have hcont_phase : Continuous (fun v : ℝ => (x : ℂ) ^ (-Complex.I * (v : ℂ))) := by
      have : (fun v : ℝ => (x : ℂ) ^ (-Complex.I * (v : ℂ))) =
          fun v : ℝ => Complex.exp ((Real.log x : ℂ) * (-Complex.I * (v : ℂ))) :=
        funext fun v => ofReal_cpow_eq_exp_log hx0 _
      rw [this]
      fun_prop
    exact hcont_mellin.mul hcont_phase
  have hh_int : Integrable h := by
    have hC2 := mellinDecayConst_nonneg w 2
    refine (integrable_inv_one_add_sq.const_mul (mellinDecayConst w 2)).mono'
      hcont_h.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have h2 : ‖h v‖ ≤ mellinDecayConst w 2 / (1 + |v|) ^ 2 := by
      rw [hnorm_h]
      exact mellinHat_rapid_decay_explicit ha hab hw hsupp 2 v
    have hsq : 1 + v ^ 2 ≤ (1 + |v|) ^ 2 := by
      nlinarith [abs_nonneg v, sq_abs v]
    calc ‖h v‖ ≤ mellinDecayConst w 2 / (1 + |v|) ^ 2 := h2
      _ ≤ mellinDecayConst w 2 / (1 + v ^ 2) := by
          exact div_le_div_of_nonneg_left hC2 (by positivity) hsq
      _ = mellinDecayConst w 2 * (1 + v ^ 2)⁻¹ := div_eq_mul_inv _ _
  -- Rewrite `(w x : ℂ) - truncated` as `(1 / (2π)) * (∫_{Iic (-V)} h + ∫_{Ioi V} h)`.
  rw [smooth_mellin_inversion_exact ha hab hw hsupp hx0,
    ← mul_sub, intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
  have hsplit : (∫ v : ℝ, h v) - (∫ v in Ioc (-V) V, h v) =
      (∫ v in Iic (-V), h v) + (∫ v in Ioi V, h v) := by
    have h1 := intervalIntegral.integral_Iic_add_Ioi (b := V) hh_int.integrableOn hh_int.integrableOn
    have h2 : (∫ v in Iic V, h v) = (∫ v in Iic (-V), h v) + (∫ v in Ioc (-V) V, h v) := by
      have hunion : Iic V = Iic (-V) ∪ Ioc (-V) V := (Iic_union_Ioc_eq_Iic (by linarith : -V ≤ V)).symm
      rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hh_int.integrableOn hh_int.integrableOn]
    rw [← h1, h2]
    ring
  rw [hsplit, norm_mul, Complex.norm_div, norm_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  -- Bound both tail integrals by `mellinDecayConst w M / ((M - 1) * V ^ (M - 1))`.
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
  have hnegM_lt : -(M : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hrpow_int : (∫ v in Ioi V, v ^ (-(M : ℝ))) = 1 / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1)) := by
    rw [integral_Ioi_rpow_of_lt hnegM_lt hV]
    have hexp : -(M : ℝ) + 1 = -(((M - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      push_cast; ring
    rw [hexp, div_neg, neg_div, neg_neg, Real.rpow_neg hV.le, Real.rpow_natCast]
    field_simp [hM1_pos.ne', (pow_pos hV (M - 1)).ne']
  have hrpow_integrable : IntegrableOn (fun v : ℝ => mellinDecayConst w M * v ^ (-(M : ℝ))) (Ioi V) :=
    (integrableOn_Ioi_rpow_of_lt hnegM_lt hV).const_mul _
  have hpos_tail : ‖∫ v in Ioi V, h v‖ ≤
      mellinDecayConst w M / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1)) := by
    have hle : ∀ v ∈ Ioi V, ‖h v‖ ≤ mellinDecayConst w M * v ^ (-(M : ℝ)) := by
      intro v hv
      have hv0 : 0 < v := hV.trans hv
      have h1 := hdecay v
      rw [abs_of_pos hv0] at h1
      calc ‖h v‖ ≤ mellinDecayConst w M / (1 + v) ^ M := h1
        _ ≤ mellinDecayConst w M / v ^ M := by
            exact div_le_div_of_nonneg_left (mellinDecayConst_nonneg w M) (pow_pos hv0 M)
              (pow_le_pow_left₀ hv0.le (by linarith) M)
        _ = mellinDecayConst w M * v ^ (-(M : ℝ)) := by
            rw [Real.rpow_neg hv0.le, Real.rpow_natCast, div_eq_mul_inv]
    calc ‖∫ v in Ioi V, h v‖ ≤ ∫ v in Ioi V, ‖h v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Ioi V, mellinDecayConst w M * v ^ (-(M : ℝ)) :=
          setIntegral_mono_on hh_int.norm.integrableOn hrpow_integrable measurableSet_Ioi hle
      _ = mellinDecayConst w M * ∫ v in Ioi V, v ^ (-(M : ℝ)) := integral_const_mul _ _
      _ = mellinDecayConst w M / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1)) := by
          rw [hrpow_int]; ring
  have hneg_tail : ‖∫ v in Iic (-V), h v‖ ≤
      mellinDecayConst w M / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1)) := by
    have hcomp := integral_comp_neg_Ioi V (fun v => ‖h v‖)
    have hle : ∀ v ∈ Ioi V, ‖h (-v)‖ ≤ mellinDecayConst w M * v ^ (-(M : ℝ)) := by
      intro v hv
      have hv0 : 0 < v := hV.trans hv
      have h1 := hdecay (-v)
      rw [abs_neg, abs_of_pos hv0] at h1
      calc ‖h (-v)‖ ≤ mellinDecayConst w M / (1 + v) ^ M := h1
        _ ≤ mellinDecayConst w M / v ^ M := by
            exact div_le_div_of_nonneg_left (mellinDecayConst_nonneg w M) (pow_pos hv0 M)
              (pow_le_pow_left₀ hv0.le (by linarith) M)
        _ = mellinDecayConst w M * v ^ (-(M : ℝ)) := by
            rw [Real.rpow_neg hv0.le, Real.rpow_natCast, div_eq_mul_inv]
    have hhneg_int : IntegrableOn (fun v : ℝ => ‖h (-v)‖) (Ioi V) :=
      (hh_int.norm.comp_neg).integrableOn
    calc ‖∫ v in Iic (-V), h v‖ ≤ ∫ v in Iic (-V), ‖h v‖ := norm_integral_le_integral_norm _
      _ = ∫ v in Ioi V, ‖h (-v)‖ := hcomp.symm
      _ ≤ ∫ v in Ioi V, mellinDecayConst w M * v ^ (-(M : ℝ)) :=
          setIntegral_mono_on hhneg_int hrpow_integrable measurableSet_Ioi hle
      _ = mellinDecayConst w M * ∫ v in Ioi V, v ^ (-(M : ℝ)) := integral_const_mul _ _
      _ = mellinDecayConst w M / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1)) := by
          rw [hrpow_int]; ring
  calc 1 / (2 * Real.pi) * ‖(∫ v in Iic (-V), h v) + ∫ v in Ioi V, h v‖
      ≤ 1 / (2 * Real.pi) * (‖∫ v in Iic (-V), h v‖ + ‖∫ v in Ioi V, h v‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ 1 / (2 * Real.pi) *
          (mellinDecayConst w M / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1)) +
            mellinDecayConst w M / (((M - 1 : ℕ) : ℝ) * V ^ (M - 1))) := by
        gcongr
    _ = (mellinDecayConst w M / (Real.pi * ((M - 1 : ℕ) : ℝ))) / V ^ (M - 1) := by
        field_simp [Real.pi_ne_zero, hM1_pos.ne', (pow_pos hV (M - 1)).ne']
        ring

/-- **Truncated Smooth Mellin Inversion**:
For `w : ℝ → ℝ` with `ContDiff ℝ (⊤ : ℕ∞) w` (`C^∞`) and `Function.support w ⊆ Set.Icc a b` (`0 < a < b`),
and every `M ≥ 2`, there exists `C ≥ 0` such that for every `x ∈ Set.Icc a b` and `V ≥ 1`,
`‖(w x : ℂ) - (1 / (2 * Real.pi)) * ∫ v in (-V)..V, mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ C / V ^ (M - 1)`. -/
theorem smooth_mellin_inversion {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Icc a b)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, ∀ V : ℝ, 1 ≤ V →
      ‖(w x : ℂ) - (1 / (2 * (Real.pi : ℂ))) *
        ∫ v in (-V)..V, mellinHat w v * (x : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤
        C / V ^ (M - 1) := by
  refine ⟨mellinDecayConst w M / (Real.pi * ((M - 1 : ℕ) : ℝ)), ?_, ?_⟩
  · have hM1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
    exact div_nonneg (mellinDecayConst_nonneg w M) (mul_nonneg Real.pi_pos.le hM1.le)
  · intro x hx V hV
    exact smooth_mellin_inversion_explicit ha hab hw hsupp hM hx (zero_lt_one.trans_le hV)

end SmoothMellin

end GoldbachE9
