import GoldbachE9.Statement
import GoldbachE9.Analysis.ComplexAnalysis
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Littlewood Bounds (Lemma Q) for Dirichlet L-Functions under QRH

This module proves polynomial growth, right-half-plane bounds, imprimitive Euler-factor bounds,
analytic logarithms on balls, and Lemma Q (Littlewood bounds on `L(s, χ)`, `1 / L(s, χ)`, and
`L'(s, χ) / L(s, χ)` under `QRH σ₀`):

1. **Polynomial growth on `Re s > 0` & right-half-plane bounds (`Re s ≥ 3/2`)**:
   - `LFunction_poly_bound`: for `χ ≠ 1` and `0 < s.re`,
     `‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re`.
   - `riemannZeta_sub_pole_poly_bound` and `riemannZeta_poly_bound`:
     `‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re`, hence `‖riemannZeta s‖ ≤ 2 + ‖s‖ / s.re`
     for `1 ≤ ‖s - 1‖`.
   - `logLSeries`, `exp_logLSeries_eq_LFunction`, `norm_logLSeries_le`, `norm_LFunction_le_four`,
     `norm_inv_LFunction_le_four`: uniform bounds on `Re s ≥ 3/2`.
2. **Imprimitive `LFunction` factorization & Euler-factor bounds**:
   - `LFunction_eq_primitive_mul_euler`, `imprimitive_euler_factor_bound`, `QRH.LFunction_ne_zero`.
3. **Analytic logarithm on balls & Lemma Q**:
   - `exists_analytic_log_on_openBall`, `exists_analytic_log_on_ball`.
   - `qrh_logDeriv_bound`: `‖L'/L(s, χ)‖ ≤ C * log(Q * (|s.im| + 3))`.
   - `qrh_littlewood_bounds`: `‖L(s, χ)‖ ≤ C * (Q * (|s.im| + 3))^ε` and
     `‖(L(s, χ))⁻¹‖ ≤ C * (Q * (|s.im| + 3))^ε`.
   - `analyticOnNhd_inv_riemannZeta_update` and `qrh_inv_riemannZeta_compact_bound`.
-/

open scoped Real ComplexConjugate Topology BigOperators ArithmeticFunction.Moebius
open Complex Real MeasureTheory Filter Set Metric Finset

namespace GoldbachE9

/-! ## Section 1: Polynomial Growth on `Re s > 0` and Uniform Bounds on `Re s ≥ 3/2` -/

section PolyGrowthAndRightHalfPlane

/-- Elementary upper bound `log u ≤ (2 / δ) * u ^ (δ / 2)` for `u ≥ 1` and `δ > 0`. -/
private lemma real_log_le_rpow_mul {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 < δ) :
    Real.log u ≤ (2 / δ) * u ^ (δ / 2) := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : Real.log (u ^ (δ / 2)) ≤ u ^ (δ / 2) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
  rw [Real.log_rpow hu_pos] at h1
  have h2 : (δ / 2) * Real.log u ≤ u ^ (δ / 2) := by linarith
  have h3 : (2 / δ) * ((δ / 2) * Real.log u) ≤ (2 / δ) * u ^ (δ / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcancel : (2 / δ) * ((δ / 2) * Real.log u) = Real.log u := by
    field_simp [hδ.ne']
  linarith

/-- Mellin integral `s ↦ ∫ u in Ioi 1, f u * u ^ (-(s + 1))` of a bounded measurable function is
complex differentiable on the right half-plane `{s | 0 < s.re}`. -/
private lemma differentiableOn_mellin_bounded {f : ℝ → ℂ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (1 : ℝ))))
    (hf_bound : ∀ u ∈ Set.Ioi (1 : ℝ), ‖f u‖ ≤ B) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ u in Set.Ioi (1 : ℝ), f u * (u : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  set δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := by positivity
  set B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  let ν : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z u => f u * (u : ℂ) ^ (-(z + 1))
  let F' : ℂ → ℝ → ℂ := fun z u => f u * (-(Real.log u : ℂ) * (u : ℂ) ^ (-(z + 1)))
  let bound : ℝ → ℝ := fun u => B₀ * (2 / δ) * u ^ (-(δ / 2) - 1)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) ν := fun z => by
    refine hf_meas.mul ?_
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      intro u hu
      have hu' : (0 : ℝ) < u := zero_lt_one.trans hu
      exact (Complex.continuousAt_ofReal_cpow_const u (-(z + 1)) (Or.inr hu'.ne')).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' s₀) ν := by
    refine hf_meas.mul ?_
    have hcont : ContinuousOn
        (fun u : ℝ => -(Real.log u : ℂ) * (u : ℂ) ^ (-(s₀ + 1))) (Set.Ioi (1 : ℝ)) := by
      intro u hu
      have hu' : (0 : ℝ) < u := zero_lt_one.trans hu
      have hc1 : ContinuousAt (fun x : ℝ => -(Real.log x : ℂ)) u :=
        (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu'.ne')).neg
      have hc2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-(s₀ + 1))) u :=
        Complex.continuousAt_ofReal_cpow_const u (-(s₀ + 1)) (Or.inr hu'.ne')
      exact (hc1.mul hc2).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F s₀) ν := by
    have hdom : IntegrableOn (fun u : ℝ => B₀ * u ^ (-s₀.re - 1)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B₀
    refine hdom.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre : (-(s₀ + 1)).re = -s₀.re - 1 := by simp [sub_eq_add_neg]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right ((hf_bound u hu).trans (le_max_left B 0))
      (Real.rpow_nonneg hu_pos.le _)
  have hbound_int : Integrable bound ν := by
    have h := (integrableOn_Ioi_rpow_of_lt (by linarith : -(δ / 2) - 1 < -1) zero_lt_one).const_mul
      (B₀ * (2 / δ))
    simpa [bound, ν, mul_assoc] using h
  have hdiff : ∀ᵐ u ∂ν, ∀ z ∈ Metric.ball s₀ δ, HasDerivAt (F · u) (F' z u) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have h1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) z :=
      ((hasDerivAt_id z).add_const (1 : ℂ)).neg
    have h2 : HasDerivAt (fun w : ℂ => (u : ℂ) ^ (-(w + 1)))
        ((u : ℂ) ^ (-(z + 1)) * Complex.log (u : ℂ) * (-1)) z :=
      h1.const_cpow (Or.inl hu_ne)
    have h3 : HasDerivAt (F · u) (f u * ((u : ℂ) ^ (-(z + 1)) * Complex.log (u : ℂ) * (-1))) z :=
      h2.const_mul (f u)
    convert h3 using 1
    rw [← Complex.ofReal_log hu_pos.le]
    dsimp [F']
    ring
  have hbound : ∀ᵐ u ∂ν, ∀ z ∈ Metric.ball s₀ δ, ‖F' z u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hz_re : δ < z.re := by
      have hdist : ‖z - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre_le : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
        simpa using Complex.abs_re_le_norm (z - s₀)
      have hlt := (abs_lt.mp (hre_le.trans_lt hdist)).1
      dsimp [δ] at hlt ⊢
      linarith
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hre : (-(z + 1)).re = -z.re - 1 := by simp [sub_eq_add_neg]; ring
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
    have hpow_le : u ^ (-z.re - 1) ≤ u ^ (-δ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hlog_le : Real.log u ≤ (2 / δ) * u ^ (δ / 2) := real_log_le_rpow_mul hu1 hδ
    have hprod : Real.log u * u ^ (-z.re - 1) ≤ (2 / δ) * u ^ (-(δ / 2) - 1) := by
      calc Real.log u * u ^ (-z.re - 1)
          ≤ ((2 / δ) * u ^ (δ / 2)) * u ^ (-δ - 1) :=
            mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hu_pos.le _) (by positivity)
        _ = (2 / δ) * (u ^ (δ / 2) * u ^ (-δ - 1)) := by ring
        _ = (2 / δ) * u ^ (δ / 2 + (-δ - 1)) := by rw [← Real.rpow_add hu_pos]
        _ = (2 / δ) * u ^ (-(δ / 2) - 1) := by congr 2; ring
    calc ‖f u‖ * (Real.log u * u ^ (-z.re - 1))
        ≤ B₀ * ((2 / δ) * u ^ (-(δ / 2) - 1)) :=
          mul_le_mul ((hf_bound u hu).trans (le_max_left B 0)) hprod
            (mul_nonneg hlog_nn (Real.rpow_nonneg hu_pos.le _)) hB₀
      _ = bound u := by simp [bound, mul_assoc]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hdiff).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-- For a nontrivial Dirichlet character `χ` mod `q`, every block of `q` consecutive values sums
to `0`. -/
private lemma sum_dirichletCharacter_block_eq_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ Finset.range q, χ ((a + k : ℕ) : ZMod q) = 0 := by
  have hsum0 : ∑ x : ZMod q, χ x = 0 := χ.sum_eq_zero_of_ne_one hχ
  rw [← hsum0]
  have hbij : ∑ k ∈ Finset.range q, χ ((a + k : ℕ) : ZMod q) =
      ∑ k : Fin q, χ (((a : ZMod q) + (k : ZMod q))) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => χ ((a : ZMod q) + (k : ZMod q))) q]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rfl
  rw [hbij]
  let e : Fin q ≃ ZMod q :=
    (ZMod.finEquiv q).toEquiv.trans (Equiv.addLeft (a : ZMod q))
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have hcast : (ZMod.finEquiv q) k = ((k : ℕ) : ZMod q) := by
    cases q with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      exact (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) k)).symm
  simp [e, hcast]

/-- Partial sums of a nontrivial Dirichlet character mod `q` are uniformly bounded by `q`. -/
private lemma norm_sum_dirichletCharacter_Icc_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, χ n‖ ≤ (q : ℝ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hNq : N < q
    · calc ‖∑ n ∈ Finset.Icc 1 N, χ n‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => χ.norm_le_one n
        _ = (N : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hNq.le
    · push Not at hNq
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N - q) ∪ Finset.Icc (N - q + 1) N := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (N - q)) (Finset.Icc (N - q + 1) N) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_Icc] at hn1 hn2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hblock : ∑ n ∈ Finset.Icc (N - q + 1) N, χ n = 0 := by
        have hEq : ∑ n ∈ Finset.Icc (N - q + 1) N, χ n =
            ∑ k ∈ Finset.range q, χ ((N - q + 1 + k : ℕ) : ZMod q) := by
          refine Finset.sum_bij (fun n _ => n - (N - q + 1)) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            simp only [Finset.mem_range]
            omega
          · intro n₁ hn₁ n₂ hn₂ h
            simp only [Finset.mem_Icc] at hn₁ hn₂
            omega
          · intro k hk
            simp only [Finset.mem_range] at hk
            refine ⟨N - q + 1 + k, ?_, by omega⟩
            simp only [Finset.mem_Icc]
            omega
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            congr 2
            omega
        rw [hEq]
        exact sum_dirichletCharacter_block_eq_zero hχ (N - q + 1)
      rw [hblock, add_zero]
      exact ih (N - q) (by omega)

/-- Measurability of the step function `u ↦ ∑ n ∈ Icc 1 ⌊u⌋₊, f n`. -/
private lemma aestronglyMeasurable_sum_Icc_floor (f : ℕ → ℂ) :
    AEStronglyMeasurable (fun u : ℝ => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n)
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hm : Measurable (fun u : ℝ => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n) :=
    (measurable_of_countable (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n)).comp Nat.measurable_floor
  exact hm.aestronglyMeasurable

/-- Integral representation of `L(s, χ)` on `Re s > 0` for nontrivial `χ`. -/
private lemma LFunction_eq_mul_integral_of_re_pos {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ u in Set.Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let G : ℂ → ℂ := fun z =>
    z * ∫ u in Set.Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(z + 1))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have : 0 < a * x.re := mul_pos ha' hx
      have : 0 ≤ b * y.re := mul_nonneg hb hy.le
      linarith
  have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hG_diff : DifferentiableOn ℂ G U := by
    refine differentiableOn_id.mul ?_
    exact differentiableOn_mellin_bounded (aestronglyMeasurable_sum_Icc_floor (fun n => χ n))
      (fun u _ => norm_sum_dirichletCharacter_Icc_le hχ ⌊u⌋₊)
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] G := by
    refine Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))
      fun z hz => ?_
    have hz' : 1 < z.re := hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz']
    refine LSeries_eq_mul_integral (fun n => χ n) le_rfl (by linarith)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz') ?_
    refine Asymptotics.IsBigO.of_bound (q : ℝ) (Filter.Eventually.of_forall fun n => ?_)
    simpa [Real.rpow_zero] using norm_sum_dirichletCharacter_Icc_le hχ n
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hG_an hU_conv.isPreconnected h2_mem hev hs

/-- **Polynomial growth bound for nontrivial Dirichlet L-functions on `Re s > 0`**:
For `[NeZero q]`, `χ ≠ 1`, and `0 < s.re`:
`‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re`. -/
theorem LFunction_poly_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_integral_of_re_pos hχ hs, norm_mul]
  have hdom : IntegrableOn (fun u : ℝ => (q : ℝ) * u ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (q : ℝ)
  have hint_norm : IntegrableOn
      (fun u : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1))‖) (Set.Ioi (1 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1)))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine (aestronglyMeasurable_sum_Icc_floor (fun n => χ n)).mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const u (-(s + 1))
        (Or.inr (zero_lt_one.trans hu).ne')).continuousWithinAt
    refine (hdom.mono' hmeas ?_).norm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hre : (-(s + 1)).re = -s.re - 1 := by simp [sub_eq_add_neg]; ring
    simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
    exact mul_le_mul_of_nonneg_right (norm_sum_dirichletCharacter_Icc_le hχ ⌊u⌋₊)
      (Real.rpow_nonneg hu_pos.le _)
  have hint_le : ‖∫ u in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1))‖ ≤ (q : ℝ) / s.re := by
    calc ‖∫ u in Set.Ioi (1 : ℝ),
          (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1))‖
        ≤ ∫ u in Set.Ioi (1 : ℝ),
          ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (1 : ℝ), (q : ℝ) * u ^ (-s.re - 1) := by
          refine setIntegral_mono_on hint_norm hdom measurableSet_Ioi fun u hu => ?_
          have hu_pos : 0 < u := zero_lt_one.trans hu
          have hre : (-(s + 1)).re = -s.re - 1 := by simp [sub_eq_add_neg]; ring
          simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
          exact mul_le_mul_of_nonneg_right (norm_sum_dirichletCharacter_Icc_le hχ ⌊u⌋₊)
            (Real.rpow_nonneg hu_pos.le _)
      _ = (q : ℝ) * ∫ u in Set.Ioi (1 : ℝ), u ^ (-s.re - 1) := integral_const_mul _ _
      _ = (q : ℝ) * (-(1 : ℝ) ^ (-s.re - 1 + 1) / (-s.re - 1 + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      _ = (q : ℝ) / s.re := by
          rw [Real.one_rpow]
          have hne : s.re ≠ 0 := hs.ne'
          have hsub : -s.re - 1 + 1 = -s.re := by ring
          rw [hsub]
          field_simp [hne]
  calc ‖s‖ * ‖∫ u in Set.Ioi (1 : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ n) * (u : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * ((q : ℝ) / s.re) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
    _ = (q : ℝ) * ‖s‖ / s.re := by ring

/-- Integral representation of `ζ(s) - 1 / (s - 1)` on `{s | 0 < s.re ∧ s ≠ 1}`. -/
private lemma riemannZeta_sub_pole_eq_integral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let H : ℂ → ℂ := fun z =>
    1 - z * ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1))
  let F₁ : ℂ → ℂ := fun z => DirichletCharacter.LFunctionTrivChar₁ 1 z - 1
  let F₂ : ℂ → ℂ := fun z => (z - 1) * H z
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · linarith [mul_pos ha' hx, mul_nonneg hb hy.le]
  have hF₁_an : AnalyticOnNhd ℂ F₁ U :=
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).sub_const 1).differentiableOn.analyticOnNhd
      hU_open
  have hfract_meas : AEStronglyMeasurable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
  have hfract_bound : ∀ u ∈ Set.Ioi (1 : ℝ), ‖((Int.fract u : ℝ) : ℂ)‖ ≤ (1 : ℝ) := fun u _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)]
    exact (Int.fract_lt_one u).le
  have hH_diff : DifferentiableOn ℂ H U :=
    (differentiableOn_const 1).sub
      (differentiableOn_id.mul (differentiableOn_mellin_bounded hfract_meas hfract_bound))
  have hF₂_an : AnalyticOnNhd ℂ F₂ U :=
    ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by simp [U]
  have hev : F₁ =ᶠ[𝓝 (2 : ℂ)] F₂ := by
    refine Filter.eventually_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))
      fun z hz => ?_
    have hz' : 1 < z.re := hz
    have hz1 : z ≠ 1 := fun h => by subst h; simp at hz'
    have hz_sub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hF₁z : F₁ z = (z - 1) * riemannZeta z - 1 := by
      simp [F₁, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    have hζ_int : riemannZeta z =
        z * ∫ u in Set.Ioi (1 : ℝ), (⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(z + 1)) := by
      rw [← LSeries_one_eq_riemannZeta hz']
      have hL := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz'
        (LSeriesSummable_one_iff.mpr hz')
        (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => by
          simp [Real.rpow_one]))
      simpa using hL
    have hint_u : IntegrableOn (fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      have h1 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-z)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt (by simpa using hz') zero_lt_one
      refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
      rw [show -(z + 1) = -z - 1 by ring, Complex.cpow_sub _ _ hu_ne, Complex.cpow_one,
        mul_div_cancel₀ _ hu_ne]
    have hint_fract : IntegrableOn
        (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      have hdom : IntegrableOn (fun u : ℝ => u ^ (-z.re - 1)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1)))
          (volume.restrict (Set.Ioi (1 : ℝ))) := by
        refine hfract_meas.mul ?_
        refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
        exact (Complex.continuousAt_ofReal_cpow_const u (-(z + 1))
          (Or.inr (zero_lt_one.trans hu).ne')).continuousWithinAt
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans hu
      have hre : (-(z + 1)).re = -z.re - 1 := by simp [sub_eq_add_neg]; ring
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
      simpa using mul_le_mul_of_nonneg_right (hfract_bound u hu) (Real.rpow_nonneg hu_pos.le _)
    have hsplit : (∫ u in Set.Ioi (1 : ℝ), (⌊u⌋₊ : ℂ) * (u : ℂ) ^ (-(z + 1))) =
        (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) * (u : ℂ) ^ (-(z + 1))) -
        (∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(z + 1))) := by
      rw [← integral_sub hint_u hint_fract]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hfl : (⌊u⌋₊ : ℝ) = u - Int.fract u := by
        have h0 : 0 ≤ u := (zero_lt_one.trans hu).le
        rw [Int.fract, sub_sub_cancel]
        have hEq : (⌊u⌋ : ℤ) = (⌊u⌋₊ : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le h0,
            by exact_mod_cast Nat.lt_floor_add_one u⟩
        exact_mod_cast hEq.symm
      have hflC : (⌊u⌋₊ : ℂ) = (u : ℂ) - ((Int.fract u : ℝ) : ℂ) := by
        exact_mod_cast hfl
      rw [hflC, sub_mul]
    have hpow_int : ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) * (u : ℂ) ^ (-(z + 1)) = 1 / (z - 1) := by
      have hcongr : (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) * (u : ℂ) ^ (-(z + 1))) =
          ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-z) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
        rw [show -(z + 1) = -z - 1 by ring, Complex.cpow_sub _ _ hu_ne, Complex.cpow_one,
          mul_div_cancel₀ _ hu_ne]
      rw [hcongr, integral_Ioi_cpow_of_lt (by simpa using hz') zero_lt_one, Complex.ofReal_one,
        Complex.one_cpow]
      have : -z + 1 = -(z - 1) := by ring
      rw [this]
      field_simp [hz_sub_ne]
    rw [hF₁z, hζ_int, hsplit, hpow_int]
    dsimp [F₂, H]
    field_simp [hz_sub_ne]
    ring
  have hEq := hF₁_an.eqOn_of_preconnected_of_eventuallyEq hF₂_an hU_conv.isPreconnected h2_mem hev hs
  have hF₁s : F₁ s = (s - 1) * riemannZeta s - 1 := by
    simp [F₁, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  rw [hF₁s] at hEq
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  dsimp [F₂, H] at hEq
  apply mul_left_cancel₀ hs_sub
  calc (s - 1) * (riemannZeta s - 1 / (s - 1))
      = (s - 1) * riemannZeta s - 1 := by field_simp [hs_sub]
    _ = (s - 1) * (1 - s * ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) :=
        hEq

/-- **Polynomial growth bound for `ζ(s) - 1/(s - 1)` on `Re s > 0`**. -/
theorem riemannZeta_sub_pole_poly_bound {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re := by
  rw [riemannZeta_sub_pole_eq_integral hs hs1]
  have hdom : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint_norm : IntegrableOn
      (fun u : ℝ => ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖) (Set.Ioi (1 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
        (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine (Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const u (-(s + 1))
        (Or.inr (zero_lt_one.trans hu).ne')).continuousWithinAt
    refine (hdom.mono' hmeas ?_).norm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have hre : (-(s + 1)).re = -s.re - 1 := by simp [sub_eq_add_neg]; ring
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Int.fract_lt_one u).le
  have hint_le : ‖∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ ≤
      1 / s.re := by
    calc ‖∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖
        ≤ ∫ u in Set.Ioi (1 : ℝ), ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (1 : ℝ), u ^ (-s.re - 1) := by
          refine setIntegral_mono_on hint_norm hdom measurableSet_Ioi fun u hu => ?_
          have hu_pos : 0 < u := zero_lt_one.trans hu
          have hre : (-(s + 1)).re = -s.re - 1 := by simp [sub_eq_add_neg]; ring
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Int.fract_nonneg u), Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, hre]
          exact mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le _) (Int.fract_lt_one u).le
      _ = -(1 : ℝ) ^ (-s.re - 1 + 1) / (-s.re - 1 + 1) :=
          integral_Ioi_rpow_of_lt (by linarith) zero_lt_one
      _ = 1 / s.re := by
          rw [Real.one_rpow]
          have hsub : -s.re - 1 + 1 = -s.re := by ring
          rw [hsub]
          field_simp [hs.ne']
  calc ‖1 - s * ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖
      ≤ ‖(1 : ℂ)‖ + ‖s * ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ = 1 + ‖s‖ * ‖∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))‖ := by
        rw [norm_one, norm_mul]
    _ ≤ 1 + ‖s‖ * (1 / s.re) := by
        gcongr
    _ = 1 + ‖s‖ / s.re := by ring

/-- **Polynomial growth bound for `ζ(s)` on `Re s > 0` away from `s = 1`**:
if `0 < s.re` and `1 ≤ ‖s - 1‖`, then `‖riemannZeta s‖ ≤ 2 + ‖s‖ / s.re`. -/
theorem riemannZeta_poly_bound {s : ℂ} (hs : 0 < s.re) (hs1 : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 2 + ‖s‖ / s.re := by
  have hne : s ≠ 1 := fun h => by subst h; simp at hs1; linarith
  have hsub := riemannZeta_sub_pole_poly_bound hs hne
  have hinv : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_one_of_le₀ hs1 (norm_nonneg _)
  calc ‖riemannZeta s‖ = ‖(riemannZeta s - 1 / (s - 1)) + 1 / (s - 1)‖ := by ring_nf
    _ ≤ ‖riemannZeta s - 1 / (s - 1)‖ + ‖(1 : ℂ) / (s - 1)‖ := norm_add_le _ _
    _ ≤ (1 + ‖s‖ / s.re) + 1 := add_le_add hsub hinv
    _ = 2 + ‖s‖ / s.re := by ring

/-- Elementary telescoping inequality: `(k + 1) ^ (-3/2) ≤ 2 / √k - 2 / √(k + 1)` for `k ≥ 1`. -/
private lemma rpow_neg_three_halves_le_telescope {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt k - 2 / Real.sqrt (k + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  have hle : Real.sqrt k ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hk1_pos.le, one_div]
    congr 1
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  have hdiff : 2 / Real.sqrt k - 2 / Real.sqrt ((k : ℝ) + 1) =
      2 / (Real.sqrt k * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)) := by
    have hsum_ne : Real.sqrt ((k : ℝ) + 1) + Real.sqrt k ≠ 0 := by positivity
    have hmul : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) = 1 := by
      have : (Real.sqrt ((k : ℝ) + 1)) ^ 2 - (Real.sqrt k) ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]
        ring
      linarith
    field_simp [hsk.ne', hsk1.ne', hsum_ne]
    nlinarith
  rw [hdiff]
  have hden_le : Real.sqrt k * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) ≤ 2 * ((k : ℝ) + 1) := by
    calc Real.sqrt k * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)
        ≤ Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul hle (by linarith) (by positivity) hsk1.le
      _ = 2 * (Real.sqrt ((k : ℝ) + 1)) ^ 2 := by ring
      _ = 2 * ((k : ℝ) + 1) := by rw [Real.sq_sqrt hk1_pos.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : Real.sqrt k * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) =
      (Real.sqrt k * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)) * Real.sqrt ((k : ℝ) + 1) := by ring
  rw [one_mul, this]
  nlinarith

/-- Uniform tail bound `∑'_{n ≥ 2} n ^ (-3/2) ≤ 2`. -/
private lemma tsum_rpow_neg_three_halves_ge_two_le :
    ∑' n : ℕ, (if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤ 2 := by
  have hsum_all : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg] using (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
  have hsum : Summable (fun n : ℕ => if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
    hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  refine Real.tsum_le_of_sum_range_le (fun n => by split_ifs <;> positivity) fun N => ?_
  induction N with
  | zero => simp
  | succ m _ =>
    rcases le_or_gt m 1 with hm | hm
    · interval_cases m <;> simp [Finset.sum_range_succ]
    · have hpart : ∑ n ∈ Finset.range (m + 1),
          (if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) =
          ∑ k ∈ Finset.Icc 1 (m - 1), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hsub : ∑ n ∈ Finset.range (m + 1),
            (if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) =
            ∑ n ∈ Finset.Icc 2 m, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega
        rw [hsub]
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn
          congr 1; exact_mod_cast (show n = n - 1 + 1 by omega)
      rw [hpart]
      have htel : ∀ r : ℕ, 1 ≤ r →
          ∑ k ∈ Finset.Icc 1 r, (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k : ℝ) + 1)) =
            2 - 2 / Real.sqrt ((r : ℝ) + 1) := by
        intro r hr
        induction r with
        | zero => omega
        | succ t iht =>
          rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht
          · simp
          · rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), iht ht]
            push_cast
            ring
      calc ∑ k ∈ Finset.Icc 1 (m - 1), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
          ≤ ∑ k ∈ Finset.Icc 1 (m - 1), (2 / Real.sqrt k - 2 / Real.sqrt (k + 1)) :=
            Finset.sum_le_sum fun k hk => rpow_neg_three_halves_le_telescope (Finset.mem_Icc.mp hk).1
        _ = 2 - 2 / Real.sqrt (((m - 1 : ℕ) : ℝ) + 1) := htel (m - 1) (by omega)
        _ ≤ 2 := by
            have : 0 ≤ 2 / Real.sqrt (((m - 1 : ℕ) : ℝ) + 1) := by positivity
            linarith

/-- Uniform tail bound `∑'_{n ≥ 1} n ^ (-3/2) ≤ 3`. -/
private lemma tsum_rpow_neg_three_halves_ge_one_le :
    ∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤ 3 := by
  have hsum_all : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa [Real.rpow_neg] using (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
  have hsum1 : Summable (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
    hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  have hsum2 : Summable (fun n : ℕ => if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
    hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  have hsplit : (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) =
      (fun n : ℕ => (if n = 1 then (1 : ℝ) else 0) +
        (if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · simp
  have hsum_one : Summable (fun n : ℕ => if n = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
  rw [hsplit, hsum_one.tsum_add hsum2, tsum_ite_eq]
  linarith [tsum_rpow_neg_three_halves_ge_two_le]

/-- Holomorphic logarithm of `L(s, χ)` on `Re s > 1`, defined as the prime-power Dirichlet series
`∑_p ∑_{m ≥ 0} χ(p^{m+1}) / ((m + 1) p^{(m+1)s})`. -/
noncomputable def logLSeries {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' (p : Nat.Primes), ∑' (m : ℕ),
    χ ((p : ℕ) ^ (m + 1)) / ((m + 1 : ℂ) * ((p : ℕ) : ℂ) ^ ((m + 1 : ℂ) * s))

/-- On `Re s > 1`, `logLSeries χ s` equals `LSeries (fun n => χ n * Λ n / Real.log n) s`. -/
lemma logLSeries_eq_LSeries_vonMangoldt_div_log {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    logLSeries χ s =
      LSeries (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n / Real.log n) s := by
  rw [← DirichletCharacter.eulerProduct_log_eq_LSeries χ hs]
  unfold logLSeries
  refine tsum_congr fun p => ?_
  have hp_pos : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.pos
  have hpow_lt : ‖χ p * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, neg_re]
    calc ‖χ p‖ * ((p : ℕ) : ℝ) ^ (-s.re)
        ≤ 1 * ((p : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hp_pos.le _)
      _ = ((p : ℕ) : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
  rw [(Complex.hasSum_taylorSeries_neg_log' hpow_lt).tsum_eq.symm]
  refine tsum_congr fun m => ?_
  have hcpow : (((p : ℕ) : ℂ) ^ (-s)) ^ (m + 1) = (((p : ℕ) : ℂ) ^ ((m + 1 : ℂ) * s))⁻¹ := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_neg]
    congr 1
    push_cast
    ring
  rw [map_pow, mul_pow, hcpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- On `Re s > 1`, `Complex.exp (logLSeries χ s) = DirichletCharacter.LFunction χ s`. -/
theorem exp_logLSeries_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (logLSeries χ s) = DirichletCharacter.LFunction χ s := by
  rw [logLSeries_eq_LSeries_vonMangoldt_div_log χ hs,
    DirichletCharacter.LSeries_eq_exp_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]

/-- Uniform bound `‖logLSeries χ s‖ ≤ 2` on the right half-plane `Re s ≥ 3/2`. -/
theorem norm_logLSeries_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖logLSeries χ s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [logLSeries_eq_LSeries_vonMangoldt_div_log χ hs1]
  unfold LSeries
  have hsum_dom : Summable (fun n : ℕ => if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
    have hsum_all : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      simpa [Real.rpow_neg] using (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
    exact hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n / Real.log n) s n‖ ≤
        if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0 := by
    intro n
    rcases n with _ | _ | k
    · simp [LSeries.term]
    · simp [LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]
    · set m : ℕ := k + 2
      have hm2 : 2 ≤ m := by omega
      have hm_pos : 0 < m := by omega
      have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm1
      rw [ite_eq_left_iff.mpr (fun h => absurd hm2 h), LSeries.term_of_ne_zero hm_pos.ne', norm_div, norm_div, norm_mul,
        Complex.norm_natCast_cpow_of_pos hm_pos, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos hlog_pos]
      have hΛ_le : ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) ≤ 1 :=
        (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
      have hnum : ‖χ m‖ * ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) ≤ 1 := by
        rw [mul_div_assoc]
        calc ‖χ m‖ * (ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ))
            ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) hΛ_le (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have hden : ((m : ℝ) ^ (3 / 2 : ℝ)) ≤ (m : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hm1.le hs
      calc ‖χ m‖ * ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) / (m : ℝ) ^ s.re
          ≤ 1 / (m : ℝ) ^ s.re := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / (m : ℝ) ^ (3 / 2 : ℝ) := one_div_le_one_div_of_le (by positivity) hden
        _ = (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_neg (by positivity), one_div]
  have hsum_norm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n / Real.log n) s n‖) :=
    hsum_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  calc ‖∑' n, LSeries.term (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n / Real.log n) s n‖
      ≤ ∑' n, ‖LSeries.term (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n / Real.log n) s n‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
        hsum_norm.tsum_le_tsum hterm_le hsum_dom
    _ ≤ 2 := tsum_rpow_neg_three_halves_ge_two_le

/-- Helper: any Dirichlet series with `‖f n‖ ≤ 1` for all `n ≥ 1` satisfies `‖LSeries f s‖ ≤ 3`
for `3/2 ≤ s.re`. -/
private lemma norm_LSeries_le_three_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n, 1 ≤ n → ‖f n‖ ≤ 1)
    {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖LSeries f s‖ ≤ 3 := by
  unfold LSeries
  have hsum_dom : Summable (fun n : ℕ => if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
    have hsum_all : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
      simpa [Real.rpow_neg] using (Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)
    exact hsum_all.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact le_rfl; positivity])
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term f s n‖ ≤ if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0 := by
    intro n
    rcases n with _ | k
    · simp [LSeries.term]
    · set m : ℕ := k + 1
      have hm1 : 1 ≤ m := by omega
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      rw [ite_eq_left_iff.mpr (fun h => absurd hm1 h), LSeries.term_of_ne_zero (by omega), norm_div,
        Complex.norm_natCast_cpow_of_pos (by omega)]
      have hden : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (m : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hm1R hs
      calc ‖f m‖ / (m : ℝ) ^ s.re
          ≤ 1 / (m : ℝ) ^ s.re := div_le_div_of_nonneg_right (hf m hm1) (by positivity)
        _ ≤ 1 / (m : ℝ) ^ (3 / 2 : ℝ) := one_div_le_one_div_of_le (by positivity) hden
        _ = (m : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_neg (by positivity), one_div]
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term f s n‖) :=
    hsum_dom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  calc ‖∑' n, LSeries.term f s n‖
      ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
        hsum_norm.tsum_le_tsum hterm_le hsum_dom
    _ ≤ 3 := tsum_rpow_neg_three_halves_ge_one_le

/-- Uniform right-half-plane upper bound `‖L(s, χ)‖ ≤ 4` for `Re s ≥ 3/2`. -/
theorem norm_LFunction_le_four {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 4 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith)]
  exact (norm_LSeries_le_three_of_norm_le_one (fun n _ => χ.norm_le_one n) hs).trans (by norm_num)

/-- Uniform right-half-plane bound `‖L(s, χ)⁻¹‖ ≤ 4` for `Re s ≥ 3/2`. -/
theorem norm_inv_LFunction_le_four {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 4 := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  have hne : LSeries (fun n => χ n) s ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs1
  have hinv : (LSeries (fun n => χ n) s)⁻¹ = LSeries (fun n => χ n * (μ n : ℂ)) s := by
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    exact hmul.symm
  rw [hinv]
  refine (norm_LSeries_le_three_of_norm_le_one (fun n _ => ?_) hs).trans (by norm_num)
  rw [norm_mul]
  have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  calc ‖χ n‖ * ‖(μ n : ℂ)‖ ≤ 1 * 1 := mul_le_mul (χ.norm_le_one _) hμ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end PolyGrowthAndRightHalfPlane

/-! ## Section 2: Imprimitive `LFunction` Factorization and Euler Factor Bounds -/

section ImprimitiveFactorization

/-- The conductor of any Dirichlet character of nonzero level is nonzero. -/
instance instNeZeroConductor {R : Type*} [CommMonoidWithZero R] {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter R Q) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- Factorization of `LFunction χ` as `LFunction χ.primitiveCharacter` times the finite Euler
product over primes dividing `Q`. -/
theorem LFunction_eq_primitive_mul_euler {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {s : ℂ} (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s =
      DirichletCharacter.LFunction χ.primitiveCharacter s *
        ∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have h' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    rcases h with hχ | hs
    · refine Or.inl fun h1 => hχ ?_
      rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
    · exact Or.inr hs
  have hcl := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter h'
  rwa [χ.changeLevel_primitiveCharacter] at hcl

/-- Nonvanishing of each Euler factor `1 - χ*(p) p^(-s)` on `Re s ≥ σ₁ > 0`. -/
lemma imprimitive_euler_factor_ne_zero {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {s : ℂ} (hs : σ₁ ≤ s.re) {p : ℕ} (hp : p ∈ Q.primeFactors) :
    1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hnorm_lt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
    calc ‖χ.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _)
            (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ ≤ (p : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  intro h0
  have heq : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

/-- **Imprimitive Euler factor bound**: for any `σ₁ > 0` and `ε > 0`, there exists `C > 0`
(depending only on `σ₁, ε`) such that for every `Q ≥ 1`, every `χ : DirichletCharacter ℂ Q`, and
every `s` with `σ₁ ≤ s.re`, both the finite Euler product over `p ∣ Q` and its inverse have norm
`≤ C * Q ^ ε`, and every individual factor is nonzero. -/
theorem imprimitive_euler_factor_bound {σ₁ ε : ℝ} (hσ₁ : 0 < σ₁) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), σ₁ ≤ s.re →
      ‖∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖ ≤ C * (Q : ℝ) ^ ε ∧
      ‖(∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)))⁻¹‖ ≤ C * (Q : ℝ) ^ ε ∧
      (∀ p ∈ Q.primeFactors, 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s) ≠ 0) := by
  set m : ℝ := min σ₁ ε
  have hm : 0 < m := lt_min hσ₁ hε
  set P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / m)⌉₊
  have h2pow : (2 : ℝ) ^ (-σ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set B : ℝ := (1 - (2 : ℝ) ^ (-σ₁))⁻¹
  have hB_ge1 : 1 ≤ B := by
    rw [one_le_inv₀ (by linarith)]
    have : 0 < (2 : ℝ) ^ (-σ₁) := by positivity
    linarith
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge1
  refine ⟨B ^ P₀, pow_pos hB_pos P₀, fun Q _ χ s hs => ?_⟩
  have hne : ∀ p ∈ Q.primeFactors, 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s) ≠ 0 :=
    fun p hp => imprimitive_euler_factor_ne_zero χ hσ₁ hs hp
  -- First bound `∏ p ∈ Q.primeFactors, (1 - p ^ (-σ₁))⁻¹ ≤ B ^ P₀ * Q ^ ε`.
  have hfactor_pos : ∀ p ∈ Q.primeFactors, 0 < 1 - (p : ℝ) ^ (-σ₁) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ) ^ (-σ₁) ≤ (2 : ℝ) ^ (-σ₁) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    linarith
  have hprod_bound : ∏ p ∈ Q.primeFactors, (1 - (p : ℝ) ^ (-σ₁))⁻¹ ≤ B ^ P₀ * (Q : ℝ) ^ ε := by
    set S₁ := Q.primeFactors.filter (fun p => p ≤ P₀)
    set S₂ := Q.primeFactors.filter (fun p => ¬ p ≤ P₀)
    have hsplit := (Finset.prod_filter_mul_prod_filter_not Q.primeFactors (fun p => p ≤ P₀)
      (fun p => (1 - (p : ℝ) ^ (-σ₁))⁻¹)).symm
    rw [hsplit]
    have hS₁_le : ∏ p ∈ S₁, (1 - (p : ℝ) ^ (-σ₁))⁻¹ ≤ B ^ P₀ := by
      have hcard : S₁.card ≤ P₀ := by
        calc S₁.card ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card fun p hp => by
              simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
              exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, hp.2⟩
          _ = P₀ := by simp
      calc ∏ p ∈ S₁, (1 - (p : ℝ) ^ (-σ₁))⁻¹
          ≤ ∏ _p ∈ S₁, B := Finset.prod_le_prod₀ (fun p hp =>
              inv_nonneg.mpr (hfactor_pos p (Finset.mem_filter.mp hp).1).le) fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have hp_le : (p : ℝ) ^ (-σ₁) ≤ (2 : ℝ) ^ (-σ₁) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            exact inv_anti₀ (by linarith) (by linarith)
        _ = B ^ S₁.card := Finset.prod_const B
        _ ≤ B ^ P₀ := pow_le_pow_right₀ hB_ge1 hcard
    have hS₂_le : ∏ p ∈ S₂, (1 - (p : ℝ) ^ (-σ₁))⁻¹ ≤ (Q : ℝ) ^ ε := by
      have hstep1 : ∏ p ∈ S₂, (1 - (p : ℝ) ^ (-σ₁))⁻¹ ≤ ∏ p ∈ S₂, (p : ℝ) ^ ε := by
        refine Finset.prod_le_prod₀ (fun p hp =>
          inv_nonneg.mpr (hfactor_pos p (Finset.mem_filter.mp hp).1).le) fun p hp => ?_
        have hp_mem := Finset.mem_filter.mp hp
        have hp_gt : P₀ < p := not_le.mp hp_mem.2
        have hp_ge_pow : (2 : ℝ) ^ (1 / m) ≤ (p : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hp_gt.le)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem.1).pos
        have h1 : (p : ℝ) ^ (-σ₁) ≤ 1 / 2 := by
          calc (p : ℝ) ^ (-σ₁)
              ≤ ((2 : ℝ) ^ (1 / m)) ^ (-σ₁) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hp_ge_pow (by linarith)
            _ = (2 : ℝ) ^ ((1 / m) * (-σ₁)) := by rw [← Real.rpow_mul (by norm_num)]
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hms : m ≤ σ₁ := min_le_left σ₁ ε
                have : 1 ≤ σ₁ / m := (one_le_div hm).mpr hms
                have heq : (1 / m) * (-σ₁) = -(σ₁ / m) := by ring
                linarith
            _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
        have h2 : (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
          calc (p : ℝ) ^ (-ε)
              ≤ ((2 : ℝ) ^ (1 / m)) ^ (-ε) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hp_ge_pow (by linarith)
            _ = (2 : ℝ) ^ ((1 / m) * (-ε)) := by rw [← Real.rpow_mul (by norm_num)]
            _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hme : m ≤ ε := min_le_right σ₁ ε
                have : 1 ≤ ε / m := (one_le_div hm).mpr hme
                have heq : (1 / m) * (-ε) = -(ε / m) := by ring
                linarith
            _ = 1 / 2 := by norm_num [Real.rpow_neg_one]
        have h3 : (p : ℝ) ^ (-ε) ≤ 1 - (p : ℝ) ^ (-σ₁) := by linarith
        calc (1 - (p : ℝ) ^ (-σ₁))⁻¹
            ≤ ((p : ℝ) ^ (-ε))⁻¹ := inv_anti₀ (by positivity) h3
          _ = (p : ℝ) ^ ε := by rw [Real.rpow_neg hp_pos.le, inv_inv]
      have hstep2 : ∏ p ∈ S₂, (p : ℝ) ^ ε ≤ ∏ p ∈ Q.primeFactors, (p : ℝ) ^ ε := by
        refine Finset.prod_mono_of_subset_of_one_le₀ (Finset.filter_subset _ _)
          (fun p _ => by positivity) (fun _ _ => le_rfl) fun p hp _ => ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
        exact Real.one_le_rpow hp1 hε.le
      have hstep3 : ∏ p ∈ Q.primeFactors, (p : ℝ) ^ ε =
          ((∏ p ∈ Q.primeFactors, p : ℕ) : ℝ) ^ ε := by
        rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
      have hstep4 : ((∏ p ∈ Q.primeFactors, p : ℕ) : ℝ) ^ ε ≤ (Q : ℝ) ^ ε := by
        have hdvd : (∏ p ∈ Q.primeFactors, p) ∣ Q := Nat.prod_primeFactors_dvd Q
        have hle : (∏ p ∈ Q.primeFactors, p) ≤ Q :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) hdvd
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) hε.le
      exact hstep1.trans (hstep2.trans (hstep3.le.trans hstep4))
    exact mul_le_mul hS₁_le hS₂_le
      (Finset.prod_nonneg fun p hp => inv_nonneg.mpr (hfactor_pos p (Finset.mem_filter.mp hp).1).le)
      (pow_nonneg hB_pos.le _)
  -- Now compare both the product and its inverse to `∏ p ∈ Q.primeFactors, (1 - p ^ (-σ₁))⁻¹`.
  have h1 : ‖∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖ ≤
      ∏ p ∈ Q.primeFactors, (1 - (p : ℝ) ^ (-σ₁))⁻¹ := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hnorm_le : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ₁) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
      calc ‖χ.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re)
          ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _)
              (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (-s.re) := one_mul _
        _ ≤ (p : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hfpos : 0 < 1 - (p : ℝ) ^ (-σ₁) := hfactor_pos p hp
    have h1x : 1 + (p : ℝ) ^ (-σ₁) ≤ (1 - (p : ℝ) ^ (-σ₁))⁻¹ := by
      rw [← one_div, le_div_iff₀ hfpos]
      have : 0 ≤ ((p : ℝ) ^ (-σ₁)) ^ 2 := sq_nonneg _
      nlinarith
    calc ‖1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + (p : ℝ) ^ (-σ₁) := by rw [norm_one]; linarith
      _ ≤ (1 - (p : ℝ) ^ (-σ₁))⁻¹ := h1x
  have h2 : ‖(∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)))⁻¹‖ ≤
      ∏ p ∈ Q.primeFactors, (1 - (p : ℝ) ^ (-σ₁))⁻¹ := by
    rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    have hnorm_le : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-σ₁) := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
      calc ‖χ.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re)
          ≤ 1 * (p : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _)
              (Real.rpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ (-s.re) := one_mul _
        _ ≤ (p : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hlower : 1 - (p : ℝ) ^ (-σ₁) ≤ ‖1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (χ.primitiveCharacter p * (p : ℂ) ^ (-s))
      rw [norm_one] at htri
      linarith
    exact inv_anti₀ (hfactor_pos p hp) hlower
  exact ⟨h1.trans hprod_bound, h2.trans hprod_bound, hne⟩

/-- Under `QRH σ₀`, `L(s, χ) ≠ 0` for EVERY Dirichlet character `χ` (including imprimitive ones)
on `{s | σ₀ < s.re}` away from `s = 1` when `χ = 1`. -/
theorem QRH.LFunction_ne_zero {σ₀ : ℝ} (h : QRH σ₀)
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {s : ℂ} (hs : σ₀ < s.re) (hpole : χ = 1 → s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hcond : χ ≠ 1 ∨ s ≠ 1 := by
    by_cases hχ : χ = 1
    · exact Or.inr (hpole hχ)
    · exact Or.inl hχ
  rw [LFunction_eq_primitive_mul_euler χ hcond]
  refine mul_ne_zero ?_ ?_
  · refine h.LFunction_ne_zero_of_isPrimitive χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive hs fun h1 => hpole ?_
    rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
  · refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hσ₀_pos : 0 < σ₀ := by linarith [h.1]
    exact imprimitive_euler_factor_ne_zero χ hσ₀_pos hs.le hp

/-- Logarithmic derivative comparison between an imprimitive character `χ` and its primitive
character `χ.primitiveCharacter`: the difference is bounded by `C(σ₁) * log Q`. -/
lemma norm_logDeriv_LFunction_sub_primitive_le {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {s : ℂ} (hs : σ₁ ≤ s.re)
    (hL_ne : DirichletCharacter.LFunction χ.primitiveCharacter s ≠ 0)
    (hcond : χ ≠ 1 ∨ s ≠ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
      deriv (DirichletCharacter.LFunction χ.primitiveCharacter) s /
        DirichletCharacter.LFunction χ.primitiveCharacter s‖ ≤
      (1 / (1 - (2 : ℝ) ^ (-σ₁))) * Real.log (Q : ℝ) := by
  let E : ℂ → ℂ := fun z => ∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z))
  have hE_ne : ∀ p ∈ Q.primeFactors, 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s) ≠ 0 :=
    fun p hp => imprimitive_euler_factor_ne_zero χ hσ₁ hs hp
  have hE_prod_ne : E s ≠ 0 := Finset.prod_ne_zero_iff.mpr hE_ne
  have hfac_ev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      fun z => DirichletCharacter.LFunction χ.primitiveCharacter z * E z := by
    rcases hcond with hχ | hs1
    · exact Filter.Eventually.of_forall fun z => LFunction_eq_primitive_mul_euler χ (Or.inl hχ)
    · filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      exact LFunction_eq_primitive_mul_euler χ (Or.inr hz)
  have hprim_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ.primitiveCharacter) s := by
    refine DirichletCharacter.differentiableAt_LFunction _ s ?_
    rcases hcond with hχ | hs1
    · exact Or.inr fun h1 => hχ (by rw [← χ.changeLevel_primitiveCharacter, h1,
        DirichletCharacter.changeLevel_one])
    · exact Or.inl hs1
  have hfac_diff : ∀ p ∈ Q.primeFactors,
      DifferentiableAt ℂ (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s := by
    intro p hp
    have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpow : DifferentiableAt ℂ (fun z : ℂ => ((p : ℕ) : ℂ) ^ (-z)) s :=
      (differentiableAt_id.neg).const_cpow (Or.inl hp_ne)
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul hpow)
  have hE_diff : DifferentiableAt ℂ E s := DifferentiableAt.fun_finsetProd hfac_diff
  have hlogDeriv_eq : deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      deriv (DirichletCharacter.LFunction χ.primitiveCharacter) s /
        DirichletCharacter.LFunction χ.primitiveCharacter s +
      ∑ p ∈ Q.primeFactors,
        deriv (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s /
          (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
    have h1 : logDeriv (DirichletCharacter.LFunction χ) s =
        logDeriv (fun z => DirichletCharacter.LFunction χ.primitiveCharacter z * E z) s :=
      (logDeriv_congr_nhds hfac_ev).eq_of_nhds
    have h2 : logDeriv (fun z => DirichletCharacter.LFunction χ.primitiveCharacter z * E z) s =
        logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) s + logDeriv E s :=
      logDeriv_fun_mul s hL_ne hE_prod_ne hprim_diff hE_diff
    have h3 : logDeriv E s = ∑ p ∈ Q.primeFactors,
        logDeriv (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s :=
      logDeriv_fun_prod hE_ne hfac_diff
    have hcomb : logDeriv (DirichletCharacter.LFunction χ) s =
        logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) s +
        ∑ p ∈ Q.primeFactors,
          logDeriv (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s := by
      rw [h1, h2, h3]
    simp only [logDeriv_apply] at hcomb
    exact hcomb
  rw [hlogDeriv_eq, add_sub_cancel_left]
  have h2pow : (2 : ℝ) ^ (-σ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-σ₁) := by linarith
  have hterm : ∀ p ∈ Q.primeFactors,
      ‖deriv (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s /
        (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖ ≤
        (1 / (1 - (2 : ℝ) ^ (-σ₁))) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hd : HasDerivAt (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z))
        (χ.primitiveCharacter p * (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)) s := by
      have h1 : HasDerivAt (fun z : ℂ => (p : ℂ) ^ (-z))
          ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
        (hasDerivAt_id s).neg.const_cpow (Or.inl hp_ne)
      have h2 := (hasDerivAt_const s (1 : ℂ)).sub (h1.const_mul (χ.primitiveCharacter p))
      convert h2 using 1
      rw [← Complex.ofReal_natCast p, ← Complex.ofReal_log hp_pos.le]
      ring
    rw [hd.deriv, norm_div]
    have hnum_le : ‖χ.primitiveCharacter p * (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)‖ ≤
        Real.log (p : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg (by linarith)),
        Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
      have hpow_le : (p : ℝ) ^ (-s.re) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s.re ≤ 0)).trans
          (by simp)
      calc ‖χ.primitiveCharacter p‖ * Real.log (p : ℝ) * (p : ℝ) ^ (-s.re)
          ≤ 1 * Real.log (p : ℝ) * 1 := by
            have h1 := mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one p)
              (Real.log_nonneg (by linarith : (1 : ℝ) ≤ p))
            exact mul_le_mul h1 hpow_le (Real.rpow_nonneg hp_pos.le _)
              (by positivity)
        _ = Real.log (p : ℝ) := by ring
    have hden_ge : 1 - (2 : ℝ) ^ (-σ₁) ≤ ‖1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ := by
      have hnorm_le : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ ≤ (2 : ℝ) ^ (-σ₁) := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, neg_re]
        calc ‖χ.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re)
            ≤ 1 * (p : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _)
                (Real.rpow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^ (-s.re) := one_mul _
          _ ≤ (p : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      have htri := norm_sub_norm_le (1 : ℂ) (χ.primitiveCharacter p * (p : ℂ) ^ (-s))
      rw [norm_one] at htri
      linarith
    calc ‖χ.primitiveCharacter p * (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (-s)‖ /
          ‖1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖
        ≤ Real.log (p : ℝ) / (1 - (2 : ℝ) ^ (-σ₁)) :=
          div_le_div₀ (Real.log_nonneg (by linarith)) hnum_le hden_pos hden_ge
      _ = (1 / (1 - (2 : ℝ) ^ (-σ₁))) * Real.log (p : ℝ) := by ring
  have hsum_log : ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) ≤ Real.log (Q : ℝ) := by
    rw [← Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hprod_pos : (0 : ℝ) < ∏ p ∈ Q.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hdvd : (∏ p ∈ Q.primeFactors, p) ∣ Q := Nat.prod_primeFactors_dvd Q
    have hle : (∏ p ∈ Q.primeFactors, p) ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) hdvd
    exact Real.log_le_log hprod_pos (by rw [← Nat.cast_prod]; exact_mod_cast hle)
  calc ‖∑ p ∈ Q.primeFactors,
        deriv (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s /
          (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ ∑ p ∈ Q.primeFactors,
        ‖deriv (fun z : ℂ => 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z)) s /
          (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Q.primeFactors, (1 / (1 - (2 : ℝ) ^ (-σ₁))) * Real.log (p : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (1 / (1 - (2 : ℝ) ^ (-σ₁))) * ∑ p ∈ Q.primeFactors, Real.log (p : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (1 - (2 : ℝ) ^ (-σ₁))) * Real.log (Q : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_log (by positivity)

end ImprimitiveFactorization

/-! ## Section 3: Analytic Logarithm on Balls and Lemma Q -/

section AnalyticLogAndLemmaQ

/-- Existence of an analytic logarithm on an open disk `Metric.ball z₀ R` for a nonvanishing
holomorphic function `g`. -/
theorem exists_analytic_log_on_openBall {g : ℂ → ℂ} {z₀ w₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ R))
    (hg_ne : ∀ z ∈ Metric.ball z₀ R, g z ≠ 0) (hw₀ : Complex.exp w₀ = g z₀) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (Metric.ball z₀ R) ∧ L z₀ = w₀ ∧
      (∀ z ∈ Metric.ball z₀ R, Complex.exp (L z) = g z) ∧
      (∀ z ∈ Metric.ball z₀ R, deriv L z = deriv g z / g z) := by
  have hg_deriv_diff : DifferentiableOn ℂ (deriv g) (Metric.ball z₀ R) :=
    hg_diff.deriv isOpen_ball
  have hlogd_diff : DifferentiableOn ℂ (fun z => deriv g z / g z) (Metric.ball z₀ R) :=
    hg_deriv_diff.div hg_diff hg_ne
  obtain ⟨L, hLz₀, hL_hasDeriv⟩ := hlogd_diff.isExactOn_ball.with_val_at z₀ w₀
  have hL_diff : DifferentiableOn ℂ L (Metric.ball z₀ R) :=
    fun z hz => (hL_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball z₀ R) :=
    hL_diff.analyticOnNhd isOpen_ball
  -- Check `k z = exp (-L z) * g z` has derivative `0` on `ball z₀ R`.
  let k : ℂ → ℂ := fun z => Complex.exp (-L z) * g z
  have hk_hasDeriv : ∀ z ∈ Metric.ball z₀ R, HasDerivAt k 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      hg_diff.hasDerivAt (isOpen_ball.mem_nhds hz)
    have h1 : HasDerivAt (fun u => Complex.exp (-L u))
        (Complex.exp (-L z) * (-(deriv g z / g z))) z :=
      (hL_hasDeriv z hz).neg.cexp
    have h2 := h1.mul hgz
    convert h2 using 1
    have hne : g z ≠ 0 := hg_ne z hz
    field_simp [hne]
    ring
  have hk_diff : DifferentiableOn ℂ k (Metric.ball z₀ R) :=
    fun z hz => (hk_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hk_deriv0 : (Metric.ball z₀ R).EqOn (deriv k) 0 :=
    fun z hz => (hk_hasDeriv z hz).deriv
  have hexp_eq : ∀ z ∈ Metric.ball z₀ R, Complex.exp (L z) = g z := by
    intro z hz
    have hk_const : k z = k z₀ :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected
        hk_diff hk_deriv0 hz (Metric.mem_ball_self hR)
    have hk₀ : k z₀ = 1 := by
      simp [k, hLz₀, ← hw₀, Complex.exp_neg]
    rw [hk₀] at hk_const
    calc Complex.exp (L z) = Complex.exp (L z) * 1 := (mul_one _).symm
      _ = Complex.exp (L z) * (Complex.exp (-L z) * g z) := by rw [← hk_const]
      _ = (Complex.exp (L z) * Complex.exp (-L z)) * g z := by ring
      _ = g z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  exact ⟨L, hL_an, hLz₀, hexp_eq, fun z hz => (hL_hasDeriv z hz).deriv⟩

/-- Existence of an analytic logarithm on a closed disk `Metric.closedBall z₀ R` for a function `g`
analytic (on a neighborhood of every point) and nonvanishing on `Metric.closedBall z₀ R`. -/
theorem exists_analytic_log_on_ball {g : ℂ → ℂ} {z₀ w₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : AnalyticOnNhd ℂ g (Metric.closedBall z₀ R))
    (hg_ne : ∀ z ∈ Metric.closedBall z₀ R, g z ≠ 0) (hw₀ : Complex.exp w₀ = g z₀) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (Metric.closedBall z₀ R) ∧ L z₀ = w₀ ∧
      (∀ z ∈ Metric.closedBall z₀ R, Complex.exp (L z) = g z) ∧
      (∀ z ∈ Metric.closedBall z₀ R, deriv L z = deriv g z / g z) := by
  let W : Set ℂ := {z : ℂ | AnalyticAt ℂ g z ∧ g z ≠ 0}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hza, hzne⟩
    have hcont : ContinuousAt g z := hza.continuousAt
    have h1 : {u | AnalyticAt ℂ g u} ∈ 𝓝 z := (isOpen_analyticAt ℂ g).mem_nhds hza
    have h2 : {u | g u ≠ 0} ∈ 𝓝 z := hcont.eventually_ne hzne
    exact Filter.inter_mem h1 h2
  have hsub : Metric.closedBall z₀ R ⊆ W := fun z hz => ⟨hg z hz, hg_ne z hz⟩
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall z₀ R).exists_thickening_subset_open hW_open hsub
  have hball_sub : Metric.ball z₀ (R + δ) ⊆ Metric.thickening δ (Metric.closedBall z₀ R) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_thickening_iff]
    by_cases hle : ‖z - z₀‖ ≤ R
    · exact ⟨z, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, by simpa using hδ⟩
    · push Not at hle
      have hpos : 0 < ‖z - z₀‖ := hR.trans hle
      let w : ℂ := z₀ + ((R / ‖z - z₀‖ : ℝ) : ℂ) * (z - z₀)
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have : w - z₀ = ((R / ‖z - z₀‖ : ℝ) : ℂ) * (z - z₀) := by simp [w]
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR hpos),
          div_mul_cancel₀ _ hpos.ne']
      · rw [dist_eq_norm]
        have : z - w = ((1 - R / ‖z - z₀‖ : ℝ) : ℂ) * (z - z₀) := by
          simp only [w]
          push_cast
          ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpos' : 0 < 1 - R / ‖z - z₀‖ := by
          rw [sub_pos, div_lt_one hpos]
          exact hle
        rw [abs_of_pos hpos', sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        linarith
  have hball_W : Metric.ball z₀ (R + δ) ⊆ W := hball_sub.trans hthick
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ (R + δ)) :=
    fun z hz => (hball_W hz).1.differentiableAt.differentiableWithinAt
  have hg_ne' : ∀ z ∈ Metric.ball z₀ (R + δ), g z ≠ 0 := fun z hz => (hball_W hz).2
  obtain ⟨L, hL_an, hLz₀, hL_exp, hL_deriv⟩ :=
    exists_analytic_log_on_openBall (by linarith : 0 < R + δ) hg_diff hg_ne' hw₀
  have hcl_sub : Metric.closedBall z₀ R ⊆ Metric.ball z₀ (R + δ) :=
    Metric.closedBall_subset_ball (by linarith)
  exact ⟨L, hL_an.mono hcl_sub, hLz₀, fun z hz => hL_exp z (hcl_sub hz),
    fun z hz => hL_deriv z (hcl_sub hz)⟩

/-- Helper: `1 < Real.log 3`. -/
private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  linarith [Real.exp_one_lt_d9]

/-- Helper: `B * y ^ θ ≤ B * (B / δ) ^ (θ / (1 - θ)) + δ * y` for `0 < y`, `0 < θ < 1`, `B > 0`, `δ > 0`. -/
private lemma rpow_le_const_add_linear {y θ B δ : ℝ}
    (hy : 0 < y) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hB : 0 < B) (hδ : 0 < δ) :
    B * y ^ θ ≤ B * ((B / δ) ^ (1 / (1 - θ))) ^ θ + δ * y := by
  set y₀ : ℝ := (B / δ) ^ (1 / (1 - θ))
  have hy₀_pos : 0 < y₀ := Real.rpow_pos_of_pos (div_pos hB hδ) _
  by_cases h : y ≤ y₀
  · have h1 : y ^ θ ≤ y₀ ^ θ := Real.rpow_le_rpow hy.le h hθ0.le
    have h2 : B * y ^ θ ≤ B * y₀ ^ θ := mul_le_mul_of_nonneg_left h1 hB.le
    have h3 : 0 ≤ δ * y := by positivity
    linarith
  · push Not at h
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have h1 : y₀ ^ (1 - θ) ≤ y ^ (1 - θ) := Real.rpow_le_rpow hy₀_pos.le h.le h1θ.le
    have h2 : y₀ ^ (1 - θ) = B / δ := by
      dsimp [y₀]
      rw [← Real.rpow_mul (div_pos hB hδ).le, one_div_mul_cancel h1θ.ne', Real.rpow_one]
    rw [h2, div_le_iff₀ hδ] at h1
    have h3 : B * y ^ θ ≤ δ * y := by
      calc B * y ^ θ ≤ (y ^ (1 - θ) * δ) * y ^ θ :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le _)
        _ = δ * (y ^ (1 - θ) * y ^ θ) := by ring
        _ = δ * y ^ ((1 - θ) + θ) := by rw [← Real.rpow_add hy]
        _ = δ * y := by rw [sub_add_cancel, Real.rpow_one]
    have h4 : 0 ≤ B * y₀ ^ θ := by positivity
    linarith

/-- Core Borel-Carathéodory + analytic log setup on the disk centered at `z₀ = 2 + I * t` for a
primitive character `χ` under `QRH σ₀`. Provides an analytic logarithm `L` on `ball z₀ (2 - σ₀)`
satisfying uniform bounds on `‖L z‖` (on `r₁ = 1/4` and `r₃ = 2 - σ₀ - η`) and on `‖deriv L s‖`. -/
private lemma qrh_primitive_log_setup {σ₀ : ℝ} (hQRH : QRH σ₀)
    {Q q : ℕ} [NeZero Q] [NeZero q] (hqQ : q ≤ Q)
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {s : ℂ} (hs_re_lo : (1 + σ₀) / 2 ≤ s.re) (hs_re_hi : s.re ≤ 2)
    (hpole : χ = 1 → 3 ≤ |s.im|) :
    let η : ℝ := (1 - σ₀) / 4
    let z₀ : ℂ := (2 : ℂ) + (s.im : ℂ) * Complex.I
    let r₃ : ℝ := 2 - σ₀ - η
    let X : ℝ := (Q : ℝ) * (|s.im| + 3)
    ∃ L : ℂ → ℂ,
      AnalyticOnNhd ℂ L (Metric.ball z₀ (2 - σ₀)) ∧
      Complex.exp (L s) = DirichletCharacter.LFunction χ s ∧
      deriv L s = deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s ∧
      (∀ z, ‖z - z₀‖ = 1 / 4 → ‖L z‖ ≤ 2 * Real.log 4 + 6) ∧
      (∀ z, ‖z - z₀‖ = r₃ → ‖L z‖ ≤ (40 / η + 2) * Real.log X) ∧
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        (160 / η ^ 2) * Real.log X := by
  intro η z₀ r₃ X
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := hQRH.1
  have hσ₀_hi : σ₀ < 1 := hQRH.2.1
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set R_open : ℝ := 2 - σ₀
  set R : ℝ := 2 - σ₀ - η / 2
  have hR_open_pos : 0 < R_open := by dsimp [R_open]; linarith
  have hR_open_le : R_open ≤ 3 / 2 := by dsimp [R_open]; linarith
  have hR_pos : 0 < R := by dsimp [R, η]; linarith
  have hR_lt : R < R_open := by dsimp [R, R_open]; linarith
  have hr₃_pos : 0 < r₃ := by dsimp [r₃, η]; linarith
  have hr₃_lt_R : r₃ < R := by dsimp [r₃, R]; linarith
  have hz₀_re : z₀.re = 2 := by simp [z₀]
  have hz₀_im : z₀.im = s.im := by simp [z₀]
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  have hX3 : (3 : ℝ) ≤ X := by
    dsimp [X]
    nlinarith [abs_nonneg s.im]
  have hlogX_gt1 : 1 < Real.log X :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hX3)
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  -- Every point `z ∈ ball z₀ R_open` has `σ₀ < z.re` and (if `χ = 1`) `|z.im| > 3/2 > 1`.
  have hball_re : ∀ z ∈ Metric.ball z₀ R_open, σ₀ < z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre : |z.re - 2| ≤ ‖z - z₀‖ := by
      simpa [hz₀_re] using Complex.abs_re_le_norm (z - z₀)
    have := (abs_le.mp (hre.trans hz.le)).1
    linarith [abs_lt.mp (hre.trans_lt hz)]
  have hball_im : ∀ z ∈ Metric.ball z₀ R_open, χ = 1 → (3 / 2 : ℝ) < |z.im| := by
    intro z hz hχ1
    have ht3 : 3 ≤ |s.im| := hpole hχ1
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have him : |z.im - s.im| ≤ ‖z - z₀‖ := by
      simpa [hz₀_im] using Complex.abs_im_le_norm (z - z₀)
    have hdiff : |z.im - s.im| < 3 / 2 := (him.trans_lt hz).trans_le hR_open_le
    have htri : |s.im| - |z.im| ≤ |z.im - s.im| := by
      have := abs_sub_abs_le_abs_sub s.im z.im
      rwa [abs_sub_comm] at this
    linarith
  have hball_ne1 : ∀ z ∈ Metric.ball z₀ R_open, χ = 1 → z ≠ 1 := by
    intro z hz hχ1 h1
    have := hball_im z hz hχ1
    subst h1
    simp at this
    linarith
  have hg_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (Metric.ball z₀ R_open) := by
    intro z hz
    refine (DirichletCharacter.differentiableAt_LFunction χ z ?_).differentiableWithinAt
    by_cases hχ1 : χ = 1
    · exact Or.inl (hball_ne1 z hz hχ1)
    · exact Or.inr hχ1
  have hg_ne : ∀ z ∈ Metric.ball z₀ R_open, DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z hz
    exact hQRH.LFunction_ne_zero_of_isPrimitive χ hprim (hball_re z hz) (hball_ne1 z hz)
  have hw₀ : Complex.exp (logLSeries χ z₀) = DirichletCharacter.LFunction χ z₀ :=
    exp_logLSeries_eq_LFunction χ (by rw [hz₀_re]; norm_num)
  obtain ⟨L, hL_an, hLz₀, hL_exp, hL_deriv⟩ :=
    exists_analytic_log_on_openBall hR_open_pos hg_diff hg_ne hw₀
  have hL_an_R : AnalyticOn ℂ L (Metric.closedBall z₀ R) :=
    (hL_an.mono (Metric.closedBall_subset_ball hR_lt)).analyticOn
  have hLz₀_norm : ‖L z₀‖ ≤ 2 := by
    rw [hLz₀]
    exact norm_logLSeries_le χ (by rw [hz₀_re]; norm_num)
  have hLz₀_re_ge : -2 ≤ (L z₀).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (L z₀)).trans hLz₀_norm)).1
    linarith
  -- Step 1: Bound `‖L z‖ ≤ 2 * log 4 + 6` on `‖z - z₀‖ = 1/4` via Borel-Carathéodory on `ball z₀ (1/2)`.
  have hsmall : ∀ z, ‖z - z₀‖ = 1 / 4 → ‖L z‖ ≤ 2 * Real.log 4 + 6 := by
    intro z hz
    have hhalf_lt : (1 / 2 : ℝ) < R_open := by dsimp [R_open]; linarith
    have hL_an_half : AnalyticOn ℂ L (Metric.closedBall z₀ (1 / 2)) :=
      (hL_an.mono (Metric.closedBall_subset_ball hhalf_lt)).analyticOn
    have hre_half : ∀ ζ ∈ Metric.closedBall z₀ (1 / 2), (L ζ).re ≤ Real.log 4 := by
      intro ζ hζ
      have hζ_mem : ζ ∈ Metric.ball z₀ R_open := Metric.closedBall_subset_ball hhalf_lt hζ
      have hζ_re : (3 / 2 : ℝ) ≤ ζ.re := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hζ
        have hre : |ζ.re - 2| ≤ ‖ζ - z₀‖ := by
          simpa [hz₀_re] using Complex.abs_re_le_norm (ζ - z₀)
        linarith [(abs_le.mp (hre.trans hζ)).1]
      have hnorm4 : ‖DirichletCharacter.LFunction χ ζ‖ ≤ 4 := norm_LFunction_le_four χ hζ_re
      have hpos : 0 < ‖DirichletCharacter.LFunction χ ζ‖ := norm_pos_iff.mpr (hg_ne ζ hζ_mem)
      have hexp : Real.exp (L ζ).re = ‖DirichletCharacter.LFunction χ ζ‖ := by
        rw [← Complex.norm_exp, hL_exp ζ hζ_mem]
      rw [← Real.log_exp (L ζ).re, hexp]
      exact Real.log_le_log hpos hnorm4
    have hz_mem : z ∈ Metric.closedBall z₀ (1 / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]
    have hbc := borel_caratheodory_sub (by norm_num : (0 : ℝ) < 1 / 2) hL_an_half hre_half
      (by norm_num) (by norm_num) hz_mem
    have hcoeff : 2 * (1 / 4 : ℝ) / (1 / 2 - 1 / 4) = 2 := by norm_num
    rw [hcoeff] at hbc
    calc ‖L z‖ ≤ ‖L z - L z₀‖ + ‖L z₀‖ := norm_le_norm_sub_add _ _
      _ ≤ 2 * (Real.log 4 - (L z₀).re) + 2 := add_le_add hbc hLz₀_norm
      _ ≤ 2 * (Real.log 4 - (-2)) + 2 := by linarith
      _ = 2 * Real.log 4 + 6 := by ring
  -- Step 2: Upper bound `(L ζ).re ≤ 3 * Real.log X` on `closedBall z₀ R`.
  have hre_R : ∀ ζ ∈ Metric.closedBall z₀ R, (L ζ).re ≤ 3 * Real.log X := by
    intro ζ hζ
    have hζ_mem : ζ ∈ Metric.ball z₀ R_open := Metric.closedBall_subset_ball hR_lt hζ
    have hζ_dist : ‖ζ - z₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have hζ_re : (1 / 2 : ℝ) ≤ ζ.re := by
      have hre : |ζ.re - 2| ≤ ‖ζ - z₀‖ := by
        simpa [hz₀_re] using Complex.abs_re_le_norm (ζ - z₀)
      have := (abs_le.mp (hre.trans hζ_dist)).1
      dsimp [R, η] at this
      linarith
    have hζ_norm : ‖ζ‖ ≤ 2 * (|s.im| + 3) := by
      have hz₀_norm : ‖z₀‖ ≤ 2 + |s.im| := by
        calc ‖z₀‖ = ‖(2 : ℂ) + (s.im : ℂ) * Complex.I‖ := rfl
          _ ≤ ‖(2 : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 2 + |s.im| := by simp
      calc ‖ζ‖ ≤ ‖ζ - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add _ _
        _ ≤ R + (2 + |s.im|) := add_le_add hζ_dist hz₀_norm
        _ ≤ (3 / 2) + (2 + |s.im|) := by linarith
        _ ≤ 2 * (|s.im| + 3) := by linarith [abs_nonneg s.im]
    have hL_bound : ‖DirichletCharacter.LFunction χ ζ‖ ≤ 6 * X := by
      by_cases hχ1 : χ = 1
      · subst hχ1
        have hq1 : q = 1 := by rw [← hprim]; exact DirichletCharacter.conductor_one
        subst hq1
        rw [DirichletCharacter.LFunction_modOne_eq]
        have hζ1 : (1 : ℝ) ≤ ‖ζ - 1‖ := by
          have him : (3 / 2 : ℝ) < |ζ.im| := hball_im ζ hζ_mem rfl
          have h1 : |ζ.im| ≤ ‖ζ - 1‖ := by simpa using Complex.abs_im_le_norm (ζ - 1)
          linarith
        have hzb := riemannZeta_poly_bound (by linarith) hζ1
        calc ‖riemannZeta ζ‖ ≤ 2 + ‖ζ‖ / ζ.re := hzb
          _ ≤ 2 + (2 * (|s.im| + 3)) / (1 / 2) := by
              gcongr
          _ = 2 + 4 * (|s.im| + 3) := by ring
          _ ≤ 6 * (|s.im| + 3) := by linarith [abs_nonneg s.im]
          _ ≤ 6 * X := by
              dsimp [X]
              nlinarith [abs_nonneg s.im]
      · have hlb := LFunction_poly_bound hχ1 (by linarith : 0 < ζ.re)
        calc ‖DirichletCharacter.LFunction χ ζ‖ ≤ (q : ℝ) * ‖ζ‖ / ζ.re := hlb
          _ ≤ (Q : ℝ) * (2 * (|s.im| + 3)) / (1 / 2) := by
              have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
              have hnum : (q : ℝ) * ‖ζ‖ ≤ (Q : ℝ) * (2 * (|s.im| + 3)) :=
                mul_le_mul hqQ_R hζ_norm (norm_nonneg _) (by positivity)
              exact div_le_div₀ (by positivity) hnum (by norm_num) hζ_re
          _ = 4 * X := by dsimp [X]; ring
          _ ≤ 6 * X := by linarith
    have h6X_le : 6 * X ≤ X ^ 3 := by
      have : (6 : ℝ) ≤ X ^ 2 := by nlinarith
      nlinarith
    have hpos : 0 < ‖DirichletCharacter.LFunction χ ζ‖ := norm_pos_iff.mpr (hg_ne ζ hζ_mem)
    have hexp : Real.exp (L ζ).re = ‖DirichletCharacter.LFunction χ ζ‖ := by
      rw [← Complex.norm_exp, hL_exp ζ hζ_mem]
    rw [← Real.log_exp (L ζ).re, hexp]
    calc Real.log ‖DirichletCharacter.LFunction χ ζ‖
        ≤ Real.log (X ^ 3) := Real.log_le_log hpos (hL_bound.trans h6X_le)
      _ = 3 * Real.log X := by rw [Real.log_pow]; norm_num
  have hMdiff : 3 * Real.log X - (L z₀).re ≤ 5 * Real.log X := by linarith
  have hMdiff_nn : 0 ≤ 3 * Real.log X - (L z₀).re := by
    have := hre_R z₀ (Metric.mem_closedBall_self hR_pos.le)
    linarith
  -- Step 3: Bound `‖L z‖ ≤ (40 / η + 2) * Real.log X` on `‖z - z₀‖ = r₃`.
  have hlarge : ∀ z, ‖z - z₀‖ = r₃ → ‖L z‖ ≤ (40 / η + 2) * Real.log X := by
    intro z hz
    have hz_mem : z ∈ Metric.closedBall z₀ r₃ := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]
    have hbc := borel_caratheodory_sub hR_pos hL_an_R hre_R hr₃_pos.le hr₃_lt_R hz_mem
    have hRr₃ : R - r₃ = η / 2 := by dsimp [R, r₃]; ring
    have hr₃_le2 : r₃ ≤ 2 := by dsimp [r₃, η]; linarith
    have hcoeff : 2 * r₃ / (R - r₃) ≤ 8 / η := by
      rw [hRr₃, div_le_div_iff₀ (by positivity) hη_pos]
      nlinarith
    calc ‖L z‖ ≤ ‖L z - L z₀‖ + ‖L z₀‖ := norm_le_norm_sub_add _ _
      _ ≤ (2 * r₃ / (R - r₃)) * (3 * Real.log X - (L z₀).re) + 2 := add_le_add hbc hLz₀_norm
      _ ≤ (8 / η) * (5 * Real.log X) + 2 * Real.log X := by
          have h1 := mul_le_mul hcoeff hMdiff hMdiff_nn (by positivity)
          linarith
      _ = (40 / η + 2) * Real.log X := by ring
  -- Step 4: Bound `‖deriv L s‖ ≤ (160 / η^2) * Real.log X`.
  have hs_dist : ‖s - z₀‖ = 2 - s.re := by
    have hdiff : s - z₀ = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₀]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hs_mem_r₃ : s ∈ Metric.closedBall z₀ r₃ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hs_dist]
    dsimp [r₃, η]
    linarith
  have hs_mem_open : s ∈ Metric.ball z₀ R_open :=
    (Metric.closedBall_subset_closedBall hr₃_lt_R.le).trans (Metric.closedBall_subset_ball hR_lt)
      hs_mem_r₃
  have hderiv_bound :
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        (160 / η ^ 2) * Real.log X := by
    rw [← hL_deriv s hs_mem_open]
    have hbc := borel_caratheodory_deriv_sharp hR_pos hL_an_R hre_R hr₃_pos.le hr₃_lt_R hs_mem_r₃
    have hRr₃ : R - r₃ = η / 2 := by dsimp [R, r₃]; ring
    have hR_le2 : R ≤ 2 := by dsimp [R, η]; linarith
    have hr₃_le2 : r₃ ≤ 2 := by dsimp [r₃, η]; linarith
    have hcoeff : 2 * (R + r₃) / (R - r₃) ^ 2 ≤ 32 / η ^ 2 := by
      rw [hRr₃]
      have hsq : (η / 2) ^ 2 = η ^ 2 / 4 := by ring
      rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ‖deriv L s‖
        ≤ (2 * (R + r₃) / (R - r₃) ^ 2) * (3 * Real.log X - (L z₀).re) := hbc
      _ ≤ (32 / η ^ 2) * (5 * Real.log X) :=
          mul_le_mul hcoeff hMdiff hMdiff_nn (by positivity)
      _ = (160 / η ^ 2) * Real.log X := by ring
  exact ⟨L, hL_an, hL_exp s hs_mem_open, hL_deriv s hs_mem_open, hsmall, hlarge, hderiv_bound⟩

/-- Uniform bound on `‖L'/L(s, χ)‖` for `Re s ≥ 2`. -/
private lemma norm_logDeriv_LFunction_le_of_two_le_re {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) {s : ℂ} (hs : (2 : ℝ) ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      8 * Real.log 4 := by
  have hball_re : ∀ z ∈ Metric.ball s (3 / 4), (1 : ℝ) < z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre : |z.re - s.re| ≤ ‖z - s‖ := by simpa using Complex.abs_re_le_norm (z - s)
    linarith [(abs_lt.mp (hre.trans_lt hz)).1]
  have hcl_re : ∀ z ∈ Metric.closedBall s (1 / 2), (3 / 2 : ℝ) ≤ z.re := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - s.re| ≤ ‖z - s‖ := by simpa using Complex.abs_re_le_norm (z - s)
    linarith [(abs_le.mp (hre.trans hz)).1]
  have hg_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (Metric.ball s (3 / 4)) :=
    fun z hz => (DirichletCharacter.differentiableAt_LFunction χ z
      (Or.inl fun h => by subst h; have := hball_re 1 hz; simp at this)).differentiableWithinAt
  have hg_ne : ∀ z ∈ Metric.ball s (3 / 4), DirichletCharacter.LFunction χ z ≠ 0 := by
    intro z hz
    have h1 := hball_re z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ h1]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ h1
  have hw₀ : Complex.exp (logLSeries χ s) = DirichletCharacter.LFunction χ s :=
    exp_logLSeries_eq_LFunction χ (by linarith)
  obtain ⟨L, hL_an, _, hL_exp, hL_deriv⟩ :=
    exists_analytic_log_on_openBall (by norm_num : (0 : ℝ) < 3 / 4) hg_diff hg_ne hw₀
  have hL_an_cl : AnalyticOn ℂ L (Metric.closedBall s (1 / 2)) :=
    (hL_an.mono (Metric.closedBall_subset_ball (by norm_num))).analyticOn
  have hre_le : ∀ z ∈ Metric.closedBall s (1 / 2), (L z).re ≤ Real.log 4 := by
    intro z hz
    have hz_open : z ∈ Metric.ball s (3 / 4) := Metric.closedBall_subset_ball (by norm_num) hz
    have hnorm4 : ‖DirichletCharacter.LFunction χ z‖ ≤ 4 := norm_LFunction_le_four χ (hcl_re z hz)
    have hpos : 0 < ‖DirichletCharacter.LFunction χ z‖ := norm_pos_iff.mpr (hg_ne z hz_open)
    have hexp : Real.exp (L z).re = ‖DirichletCharacter.LFunction χ z‖ := by
      rw [← Complex.norm_exp, hL_exp z hz_open]
    rw [← Real.log_exp (L z).re, hexp]
    exact Real.log_le_log hpos hnorm4
  have hre_ge : -Real.log 4 ≤ (L s).re := by
    have hs_open : s ∈ Metric.ball s (3 / 4) := Metric.mem_ball_self (by norm_num)
    have hinv4 : ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 4 :=
      norm_inv_LFunction_le_four χ (by linarith)
    have hpos : 0 < ‖DirichletCharacter.LFunction χ s‖ := norm_pos_iff.mpr (hg_ne s hs_open)
    have hge : (4 : ℝ)⁻¹ ≤ ‖DirichletCharacter.LFunction χ s‖ := by
      rw [norm_inv] at hinv4
      calc (4 : ℝ)⁻¹ ≤ (‖DirichletCharacter.LFunction χ s‖⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.mpr hpos) hinv4
        _ = ‖DirichletCharacter.LFunction χ s‖ := inv_inv _
    have hexp : Real.exp (L s).re = ‖DirichletCharacter.LFunction χ s‖ := by
      rw [← Complex.norm_exp, hL_exp s hs_open]
    rw [← Real.log_exp (L s).re, hexp, ← Real.log_inv]
    exact Real.log_le_log (by norm_num) hge
  rw [← hL_deriv s (Metric.mem_ball_self (by norm_num))]
  have hbc := borel_caratheodory_deriv_sharp (by norm_num : (0 : ℝ) < 1 / 2) hL_an_cl hre_le
    le_rfl (by norm_num) (Metric.mem_closedBall_self le_rfl)
  have hcoeff : 2 * ((1 / 2 : ℝ) + 0) / ((1 / 2 : ℝ) - 0) ^ 2 = 4 := by norm_num
  rw [hcoeff] at hbc
  linarith

/-- Compact-rectangle bound on `‖ζ'(s) / ζ(s)‖` away from `s = 1` under `QRH σ₀`. -/
private lemma qrh_logDeriv_riemannZeta_compact_bound {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C_K > 0, ∀ s : ℂ, (1 + σ₀) / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 → 1 / 2 ≤ ‖s - 1‖ →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C_K := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₀_lt : σ₀ < σ₁ := by dsimp [σ₁]; linarith [hQRH.2.1]
  let rect : Set ℂ := Set.Icc σ₁ 2 ×ℂ Set.Icc (-3 : ℝ) 3
  let K : Set ℂ := rect ∩ {s : ℂ | (1 / 2 : ℝ) ≤ ‖s - 1‖}
  have hrect_comp : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
  have hclosed : IsClosed {s : ℂ | (1 / 2 : ℝ) ≤ ‖s - 1‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hK_comp : IsCompact K := hrect_comp.inter_right hclosed
  have hK_cont : ContinuousOn (fun s : ℂ => deriv riemannZeta s / riemannZeta s) K := by
    have hsub : K ⊆ {1}ᶜ := fun s hs h1 => by
      have : (1 / 2 : ℝ) ≤ ‖s - 1‖ := hs.2
      subst h1; simp at this; linarith
    have hderiv_cont : ContinuousOn (deriv riemannZeta) ({1}ᶜ : Set ℂ) :=
      (differentiableOn_riemannZeta.deriv isOpen_compl_singleton).continuousOn
    refine (hderiv_cont.mono hsub).div (differentiableOn_riemannZeta.continuousOn.mono hsub)
      fun s hs => ?_
    have hs_re : σ₀ < s.re := hσ₀_lt.trans_le hs.1.1.1
    exact hQRH.2.2.1 s hs_re (hsub hs)
  obtain ⟨C₁, hC₁⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  refine ⟨max C₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun s hs1 hs2 hs3 hs4 => ?_⟩
  have hsK : s ∈ K := ⟨⟨⟨hs1, hs2⟩, abs_le.mp hs3⟩, hs4⟩
  exact (hC₁ s hsK).trans (le_max_left _ _)

/-- **Lemma Q (logarithmic derivative bound under `QRH σ₀`)**:
Under `QRH σ₀`, letting `σ₁ = (1 + σ₀) / 2`, there exists `C > 0` (depending only on `σ₀`)
such that for every `Q ≥ 1`, every Dirichlet character `χ` mod `Q`, and every `s` with
`σ₁ ≤ s.re` and `(χ = 1 → 3 ≤ |s.im| ∨ 1 / 2 ≤ ‖s - 1‖)`:
`‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ C * log(Q * (|s.im| + 3))`. -/
theorem qrh_logDeriv_bound {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      (1 + σ₀) / 2 ≤ s.re → (χ = 1 → 3 ≤ |s.im| ∨ 1 / 2 ≤ ‖s - 1‖) →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C * Real.log ((Q : ℝ) * (|s.im| + 3)) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  set η : ℝ := (1 - σ₀) / 4
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := hQRH.1
  have hσ₀_hi : σ₀ < 1 := hQRH.2.1
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have h2pow : (2 : ℝ) ^ (-σ₁) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C_E : ℝ := 1 / (1 - (2 : ℝ) ^ (-σ₁))
  have hC_E_pos : 0 < C_E := by dsimp [C_E]; exact one_div_pos.mpr (by linarith)
  obtain ⟨C_K, hC_K_pos, hC_K⟩ := qrh_logDeriv_riemannZeta_compact_bound hQRH
  set C : ℝ := max (8 * Real.log 4) (max (160 / η ^ 2) C_K + C_E) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (8 * Real.log 4) (max (160 / η ^ 2) C_K + C_E) :=
      le_trans (by positivity) (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun Q _ χ s hs_re hpole => ?_⟩
  set X : ℝ := (Q : ℝ) * (|s.im| + 3)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hX3 : (3 : ℝ) ≤ X := by dsimp [X]; nlinarith [abs_nonneg s.im]
  have hlogX_gt1 : 1 < Real.log X :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hX3)
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  by_cases hs2 : 2 ≤ s.re
  · have h2 := norm_logDeriv_LFunction_le_of_two_le_re χ hs2
    have hC1 : 8 * Real.log 4 ≤ C := by
      have := le_max_left (8 * Real.log 4) (max (160 / η ^ 2) C_K + C_E)
      linarith
    have hlog4_pos : 0 < 8 * Real.log 4 := by
      have : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ 8 * Real.log 4 := h2
      _ ≤ (8 * Real.log 4) * Real.log X := le_mul_of_one_le_right hlog4_pos.le hlogX_gt1.le
      _ ≤ C * Real.log X := mul_le_mul_of_nonneg_right hC1 hlogX_pos.le
  · push Not at hs2
    -- Split into primitive character `χ*` plus Euler factor difference.
    have hχ_ne1_or : χ ≠ 1 ∨ s ≠ 1 := by
      by_cases hχ1 : χ = 1
      · refine Or.inr fun hs1 => ?_
        rcases hpole hχ1 with h3 | hhalf
        · subst hs1; simp at h3; linarith
        · subst hs1; simp at hhalf; linarith
      · exact Or.inl hχ1
    have hσ₀_lt_re : σ₀ < s.re := by
      have : σ₀ < σ₁ := by dsimp [σ₁]; linarith
      linarith
    have hprim_ne0 : DirichletCharacter.LFunction χ.primitiveCharacter s ≠ 0 := by
      refine hQRH.LFunction_ne_zero_of_isPrimitive χ.primitiveCharacter
        χ.primitiveCharacter_isPrimitive hσ₀_lt_re fun h1 => ?_
      have hχ1 : χ = 1 := by
        rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
      rcases hχ_ne1_or with hne | hs1
      · exact absurd hχ1 hne
      · exact hs1
    have hdiff := norm_logDeriv_LFunction_sub_primitive_le χ hσ₁_pos hs_re hprim_ne0 hχ_ne1_or
    have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log X :=
      Real.log_le_log (by positivity) (by dsimp [X]; nlinarith [abs_nonneg s.im])
    have hprim_bound :
        ‖deriv (DirichletCharacter.LFunction χ.primitiveCharacter) s /
          DirichletCharacter.LFunction χ.primitiveCharacter s‖ ≤
          max (160 / η ^ 2) C_K * Real.log X := by
      by_cases hcase : χ.primitiveCharacter = 1 ∧ |s.im| < 3
      · obtain ⟨h1, him_lt⟩ := hcase
        have hχ1 : χ = 1 := by
          rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
        have hhalf : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
          rcases hpole hχ1 with h3 | hhalf
          · linarith
          · exact hhalf
        have hq1 : χ.conductor = 1 := by
          rw [← χ.primitiveCharacter_isPrimitive, h1]
          exact DirichletCharacter.conductor_one
        have hL_eq : DirichletCharacter.LFunction χ.primitiveCharacter = riemannZeta := by
          have : ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m), m = 1 →
              DirichletCharacter.LFunction ψ = riemannZeta := by
            intro m _ ψ hm; subst hm; exact DirichletCharacter.LFunction_modOne_eq
          exact this χ.conductor χ.primitiveCharacter hq1
        rw [hL_eq]
        have hKb := hC_K s hs_re hs2.le him_lt.le hhalf
        calc ‖deriv riemannZeta s / riemannZeta s‖
            ≤ C_K := hKb
          _ ≤ C_K * Real.log X := le_mul_of_one_le_right hC_K_pos.le hlogX_gt1.le
          _ ≤ max (160 / η ^ 2) C_K * Real.log X :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hlogX_pos.le
      · have hpole' : χ.primitiveCharacter = 1 → 3 ≤ |s.im| := by
          intro h1
          by_contra hlt
          push Not at hlt
          exact hcase ⟨h1, hlt⟩
        have hqQ : χ.conductor ≤ Q :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) χ.conductor_dvd_level
        obtain ⟨_, _, _, _, _, _, hdb⟩ := qrh_primitive_log_setup hQRH hqQ
          χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hs_re hs2.le hpole'
        exact hdb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_pos.le)
    have hC2 : max (160 / η ^ 2) C_K + C_E ≤ C := by
      have := le_max_right (8 * Real.log 4) (max (160 / η ^ 2) C_K + C_E)
      linarith
    calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
            deriv (DirichletCharacter.LFunction χ.primitiveCharacter) s /
              DirichletCharacter.LFunction χ.primitiveCharacter s‖ +
          ‖deriv (DirichletCharacter.LFunction χ.primitiveCharacter) s /
            DirichletCharacter.LFunction χ.primitiveCharacter s‖ := norm_le_norm_sub_add _ _
      _ ≤ C_E * Real.log (Q : ℝ) + max (160 / η ^ 2) C_K * Real.log X :=
          add_le_add hdiff hprim_bound
      _ ≤ C_E * Real.log X + max (160 / η ^ 2) C_K * Real.log X := by
          gcongr
      _ = (max (160 / η ^ 2) C_K + C_E) * Real.log X := by ring
      _ ≤ C * Real.log X := mul_le_mul_of_nonneg_right hC2 hlogX_pos.le

/-- **Lemma Q (Littlewood bounds on `L(s, χ)` and `1 / L(s, χ)` under `QRH σ₀`)**:
Under `QRH σ₀`, for every `ε > 0`, there exists `C > 0` (depending only on `σ₀, ε`) such that
for EVERY `Q ≥ 1`, EVERY `χ : DirichletCharacter ℂ Q`, and EVERY `s : ℂ` with `(1 + σ₀) / 2 ≤ s.re`
and `(χ = 1 → 3 ≤ |s.im|)`:
`‖DirichletCharacter.LFunction χ s‖ ≤ C * ((Q : ℝ) * (|s.im| + 3)) ^ ε` AND
`‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ C * ((Q : ℝ) * (|s.im| + 3)) ^ ε`. -/
theorem qrh_littlewood_bounds {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      (1 + σ₀) / 2 ≤ s.re → (χ = 1 → 3 ≤ |s.im|) →
      ‖DirichletCharacter.LFunction χ s‖ ≤ C * ((Q : ℝ) * (|s.im| + 3)) ^ ε ∧
      ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ C * ((Q : ℝ) * (|s.im| + 3)) ^ ε := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  set η : ℝ := (1 - σ₀) / 4
  have hσ₀_lo : (1 / 2 : ℝ) ≤ σ₀ := hQRH.1
  have hσ₀_hi : σ₀ < 1 := hQRH.2.1
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set r₁ : ℝ := 1 / 4
  set r₂_max : ℝ := 2 - σ₁
  set r₃ : ℝ := 2 - σ₀ - η
  have hr₁_pos : 0 < r₁ := by norm_num
  have hr₁_lt_half : r₁ < 1 / 2 := by norm_num
  have hr₂_max_ge : (1 : ℝ) < r₂_max := by dsimp [r₂_max, σ₁]; linarith
  have hr₂_max_lt : r₂_max < r₃ := by dsimp [r₂_max, r₃, σ₁, η]; linarith
  have hratio_gt1 : 1 < r₂_max / r₁ := by
    rw [one_lt_div hr₁_pos]
    dsimp [r₁, r₂_max, σ₁]; linarith
  have hratio_lt : r₂_max / r₁ < r₃ / r₁ := div_lt_div_of_pos_right hr₂_max_lt hr₁_pos
  have hlog_r₃_pos : 0 < Real.log (r₃ / r₁) := Real.log_pos (hratio_gt1.trans hratio_lt)
  set θ_max : ℝ := Real.log (r₂_max / r₁) / Real.log (r₃ / r₁)
  have hθ_max_pos : 0 < θ_max := div_pos (Real.log_pos hratio_gt1) hlog_r₃_pos
  have hθ_max_lt1 : θ_max < 1 := by
    rw [div_lt_one hlog_r₃_pos]
    exact Real.log_lt_log (by linarith) hratio_lt
  set M₁ : ℝ := 2 * Real.log 4 + 6
  have hM₁_gt1 : 1 < M₁ := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    dsimp [M₁]; linarith
  set A : ℝ := 40 / η + 2
  have hA_gt1 : 1 < A := by
    have : 0 < 40 / η := by positivity
    dsimp [A]; linarith
  set B : ℝ := M₁ * A ^ θ_max
  have hB_pos : 0 < B := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  set C₀ : ℝ := B * ((B / (ε / 2)) ^ (1 / (1 - θ_max))) ^ θ_max
  obtain ⟨C_E, hC_E_pos, hC_E⟩ := imprimitive_euler_factor_bound hσ₁_pos (half_pos hε)
  set C : ℝ := max 4 (Real.exp C₀ * C_E)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun Q _ χ s hs_re hpole => ?_⟩
  set X : ℝ := (Q : ℝ) * (|s.im| + 3)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hX3 : (3 : ℝ) ≤ X := by dsimp [X]; nlinarith [abs_nonneg s.im]
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXε_ge1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX1 hε.le
  by_cases hs32 : (3 / 2 : ℝ) ≤ s.re
  · have h1 := norm_LFunction_le_four χ hs32
    have h2 := norm_inv_LFunction_le_four χ hs32
    have h4le : (4 : ℝ) ≤ C * X ^ ε := by
      calc (4 : ℝ) ≤ C := le_max_left _ _
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * X ^ ε := mul_le_mul_of_nonneg_left hXε_ge1 hC_pos.le
    exact ⟨h1.trans h4le, h2.trans h4le⟩
  · push Not at hs32
    -- Apply Hadamard Three-Circles to the analytic log `L` of `LFunction χ.primitiveCharacter`.
    have hqQ : χ.conductor ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) χ.conductor_dvd_level
    have hpole_prim : χ.primitiveCharacter = 1 → 3 ≤ |s.im| := fun h1 =>
      hpole (by rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one])
    obtain ⟨L, hL_an, hL_exp, _, hsmall, hlarge, _⟩ := qrh_primitive_log_setup hQRH hqQ
      χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hs_re (by linarith) hpole_prim
    set z₀ : ℂ := (2 : ℂ) + (s.im : ℂ) * Complex.I
    set r₂ : ℝ := 2 - s.re
    have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hr₂_le : r₂ ≤ r₂_max := by dsimp [r₂, r₂_max]; linarith
    have hr₂₃ : r₂ < r₃ := hr₂_le.trans_lt hr₂_max_lt
    have hlogX_gt1 : 1 < Real.log X :=
      one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hX3)
    have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
    set M₃ : ℝ := A * Real.log X
    have hM₃_gt1 : 1 < M₃ := by dsimp [M₃]; nlinarith
    have hL_an_r₃ : AnalyticOn ℂ L (Metric.closedBall z₀ r₃) :=
      (hL_an.mono (Metric.closedBall_subset_ball (by dsimp [r₃, η]; linarith))).analyticOn
    have hs_mem_r₂ : s ∈ Metric.closedBall z₀ r₂ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - z₀ = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [z₀]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      dsimp [r₂]; linarith
    have hhtc := hadamard_three_circles hr₁_pos hr₁₂ hr₂₃ (by linarith : 0 < M₁)
      (by linarith : 0 < M₃) hL_an_r₃ hsmall hlarge hs_mem_r₂
    set θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    have hθ_pos : 0 < θ := by
      refine div_pos (Real.log_pos ?_) hlog_r₃_pos
      rw [one_lt_div hr₁_pos]; exact hr₁₂
    have hθ_le : θ ≤ θ_max := by
      refine div_le_div_of_nonneg_right ?_ hlog_r₃_pos.le
      exact Real.log_le_log (div_pos (hr₁_pos.trans hr₁₂) hr₁_pos)
        (div_le_div_of_nonneg_right hr₂_le hr₁_pos.le)
    have hLs_le : ‖L s‖ ≤ C₀ + (ε / 2) * Real.log X := by
      have hM₁_pow : M₁ ^ (1 - θ) ≤ M₁ := by
        calc M₁ ^ (1 - θ) ≤ M₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM₁_gt1.le (by linarith)
          _ = M₁ := Real.rpow_one M₁
      have hM₃_pow : M₃ ^ θ ≤ M₃ ^ θ_max :=
        Real.rpow_le_rpow_of_exponent_le hM₃_gt1.le hθ_le
      calc ‖L s‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := hhtc
        _ ≤ M₁ * M₃ ^ θ_max :=
            mul_le_mul hM₁_pow hM₃_pow (Real.rpow_nonneg (by linarith) _) (by linarith)
        _ = M₁ * (A ^ θ_max * (Real.log X) ^ θ_max) := by
            dsimp [M₃]
            rw [Real.mul_rpow (by linarith) hlogX_pos.le]
        _ = B * (Real.log X) ^ θ_max := by dsimp [B]; ring
        _ ≤ C₀ + (ε / 2) * Real.log X :=
            rpow_le_const_add_linear hlogX_pos hθ_max_pos hθ_max_lt1 hB_pos (half_pos hε)
    have hprim_norm : ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ ≤
        Real.exp C₀ * X ^ (ε / 2) := by
      rw [← hL_exp, Complex.norm_exp]
      have hre_le : (L s).re ≤ C₀ + (ε / 2) * Real.log X :=
        ((le_abs_self _).trans (Complex.abs_re_le_norm (L s))).trans hLs_le
      calc Real.exp (L s).re ≤ Real.exp (C₀ + (ε / 2) * Real.log X) := Real.exp_le_exp.mpr hre_le
        _ = Real.exp C₀ * Real.exp ((ε / 2) * Real.log X) := Real.exp_add _ _
        _ = Real.exp C₀ * X ^ (ε / 2) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < X), mul_comm (ε / 2)]
    have hprim_inv_norm : ‖(DirichletCharacter.LFunction χ.primitiveCharacter s)⁻¹‖ ≤
        Real.exp C₀ * X ^ (ε / 2) := by
      rw [← hL_exp, ← Complex.exp_neg, Complex.norm_exp, neg_re]
      have hre_le : -(L s).re ≤ C₀ + (ε / 2) * Real.log X :=
        ((neg_le_abs _).trans (Complex.abs_re_le_norm (L s))).trans hLs_le
      calc Real.exp (-(L s).re) ≤ Real.exp (C₀ + (ε / 2) * Real.log X) :=
            Real.exp_le_exp.mpr hre_le
        _ = Real.exp C₀ * Real.exp ((ε / 2) * Real.log X) := Real.exp_add _ _
        _ = Real.exp C₀ * X ^ (ε / 2) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < X), mul_comm (ε / 2)]
    have hcond : χ ≠ 1 ∨ s ≠ 1 := by
      by_cases hχ1 : χ = 1
      · refine Or.inr fun hs1 => ?_
        have := hpole hχ1
        subst hs1; simp at this; linarith
      · exact Or.inl hχ1
    obtain ⟨hE1, hE2, _⟩ := hC_E Q χ s hs_re
    have hQ_le_X : (Q : ℝ) ^ (ε / 2) ≤ X ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) (by dsimp [X]; nlinarith [abs_nonneg s.im]) (half_pos hε).le
    have hXhalf : X ^ (ε / 2) * X ^ (ε / 2) = X ^ ε := by
      rw [← Real.rpow_add (by linarith : 0 < X), add_halves]
    have hEC_le : Real.exp C₀ * C_E ≤ C := le_max_right _ _
    constructor
    · rw [LFunction_eq_primitive_mul_euler χ hcond, norm_mul]
      calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ *
            ‖∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
          ≤ (Real.exp C₀ * X ^ (ε / 2)) * (C_E * (Q : ℝ) ^ (ε / 2)) :=
            mul_le_mul hprim_norm hE1 (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp C₀ * X ^ (ε / 2)) * (C_E * X ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_le_X hC_E_pos.le) (by positivity)
        _ = (Real.exp C₀ * C_E) * (X ^ (ε / 2) * X ^ (ε / 2)) := by ring
        _ = (Real.exp C₀ * C_E) * X ^ ε := by rw [hXhalf]
        _ ≤ C * X ^ ε := mul_le_mul_of_nonneg_right hEC_le (by positivity)
    · rw [LFunction_eq_primitive_mul_euler χ hcond, mul_inv, norm_mul]
      calc ‖(DirichletCharacter.LFunction χ.primitiveCharacter s)⁻¹‖ *
            ‖(∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)))⁻¹‖
          ≤ (Real.exp C₀ * X ^ (ε / 2)) * (C_E * (Q : ℝ) ^ (ε / 2)) :=
            mul_le_mul hprim_inv_norm hE2 (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp C₀ * X ^ (ε / 2)) * (C_E * X ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_le_X hC_E_pos.le) (by positivity)
        _ = (Real.exp C₀ * C_E) * (X ^ (ε / 2) * X ^ (ε / 2)) := by ring
        _ = (Real.exp C₀ * C_E) * X ^ ε := by rw [hXhalf]
        _ ≤ C * X ^ ε := mul_le_mul_of_nonneg_right hEC_le (by positivity)

/-- Under `QRH σ₀`, the function `Function.update (fun s => (riemannZeta s)⁻¹) 1 0` is analytic
on the open half-plane `{s : ℂ | σ₀ < s.re}`. -/
theorem analyticOnNhd_inv_riemannZeta_update {σ₀ : ℝ} (hQRH : QRH σ₀) :
    AnalyticOnNhd ℂ (Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0) {s : ℂ | σ₀ < s.re} := by
  have heq : Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 =
      fun s : ℂ => (s - 1) / DirichletCharacter.LFunctionTrivChar₁ 1 s := by
    ext s
    by_cases hs : s = 1
    · subst hs; simp
    · rw [Function.update_of_ne hs]
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
        DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
      rw [div_mul_eq_div_div, div_self (sub_ne_zero.mpr hs), one_div]
  rw [heq]
  have hU_open : IsOpen {s : ℂ | σ₀ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hU_open
  refine (differentiableOn_id.sub (differentiableOn_const 1)).div
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn fun s hs => ?_
  by_cases hs1 : s = 1
  · subst hs1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
  · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (hQRH.2.2.1 s hs hs1)

/-- **Compact-rectangle bound for `(riemannZeta s)⁻¹` under `QRH σ₀`**:
there exists `C₀ > 0` (depending only on `σ₀`) such that for all `s` in the compact rectangle
`[(1 + σ₀) / 2, 2] × [-3, 3]`, `‖(riemannZeta s)⁻¹‖ ≤ C₀`. -/
theorem qrh_inv_riemannZeta_compact_bound {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C₀ > 0, ∀ s : ℂ, (1 + σ₀) / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ 3 →
      ‖(riemannZeta s)⁻¹‖ ≤ C₀ := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₀_lt : σ₀ < σ₁ := by dsimp [σ₁]; linarith [hQRH.2.1]
  let rect : Set ℂ := Set.Icc σ₁ 2 ×ℂ Set.Icc (-3 : ℝ) 3
  have hrect_comp : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : rect ⊆ {s : ℂ | σ₀ < s.re} := fun s hs => hσ₀_lt.trans_le hs.1.1
  have hcont : ContinuousOn (Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0) rect :=
    ((analyticOnNhd_inv_riemannZeta_update hQRH).continuousOn).mono hsub
  obtain ⟨C₁, hC₁⟩ := hrect_comp.exists_bound_of_continuousOn hcont
  refine ⟨max (max C₁ ‖(riemannZeta 1)⁻¹‖) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs1 hs2 hs3 => ?_⟩
  by_cases h1 : s = 1
  · subst h1
    exact (le_max_right C₁ _).trans (le_max_left _ _)
  · have hs_mem : s ∈ rect := ⟨⟨hs1, hs2⟩, abs_le.mp hs3⟩
    have hbd := hC₁ s hs_mem
    rw [Function.update_of_ne h1] at hbd
    exact hbd.trans ((le_max_left C₁ _).trans (le_max_left _ _))

end AnalyticLogAndLemmaQ

end GoldbachE9
