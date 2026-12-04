import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Single-Modulus Hybrid Large Sieve

This module formalizes the single-modulus hybrid large sieve needed for Major Arc Lemma 5.3:
1. **Gallagher's Sobolev inequality** (`gallagher_sobolev`, `gallagher_sobolev_rpow`, and the
   summed version `gallagher_sobolev_sum` over `1`-separated points in `[-T, T]`).
2. **Dirichlet character orthogonality** (`dirichletChar_orthogonality`).
3. **Continuous hybrid mean value theorem** (`hybrid_mean_value_continuous`) via a Gaussian
   majorant and Mathlib's Gaussian Fourier transform `fourierIntegral_gaussian`.
4. **Discrete `1`-separated hybrid large sieve** (`hybrid_large_sieve`).
-/

open Finset MeasureTheory Real
open scoped ComplexConjugate

namespace GoldbachE9

/-! ### Section 1: Gallagher's Sobolev Inequality -/

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    ∫ t in a..b, u t * v t ≤
      Real.sqrt ((∫ t in a..b, u t ^ 2) * (∫ t in a..b, v t ^ 2)) := by
  set A : ℝ := ∫ t in a..b, u t ^ 2
  set B : ℝ := ∫ t in a..b, v t ^ 2
  set C : ℝ := ∫ t in a..b, u t * v t
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg (u t)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg (v t)
  have hquad : ∀ l : ℝ, 0 ≤ l ^ 2 * A - 2 * l * C + B := by
    intro l
    have hnn : 0 ≤ ∫ t in a..b, (l * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : (fun t => (l * u t - v t) ^ 2) =
        fun t => (l ^ 2 * u t ^ 2 - 2 * l * (u t * v t)) + v t ^ 2 := by
      ext t; ring
    have hint1 : IntervalIntegrable (fun t => l ^ 2 * u t ^ 2) volume a b :=
      (hu.pow 2).const_mul (l ^ 2) |>.intervalIntegrable a b
    have hint2 : IntervalIntegrable (fun t => 2 * l * (u t * v t)) volume a b :=
      (hu.mul hv).const_mul (2 * l) |>.intervalIntegrable a b
    have hint3 : IntervalIntegrable (fun t => v t ^ 2) volume a b :=
      (hv.pow 2).intervalIntegrable a b
    rw [hexp, intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hC
        have h1 := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at h1
        have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by
          field_simp
        linarith
      rw [hC0, hA0]
      norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (C / A)
      have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : 0 ≤ A * B - C ^ 2 := by
        have := mul_nonneg h1 hApos.le
        rwa [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
  calc C ≤ |C| := le_abs_self C
    _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCS

private lemma hasDerivAt_norm_sq {f f' : ℝ → ℂ} {t : ℝ} (hf : HasDerivAt f (f' t) t) :
    HasDerivAt (fun x => ‖f x‖ ^ 2) (2 * ((f t).re * (f' t).re + (f t).im * (f' t).im)) t := by
  have heq : (fun x => ‖f x‖ ^ 2) = fun x => (f x).re ^ 2 + (f x).im ^ 2 := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rw [heq]
  have hre : HasDerivAt (fun x => (f x).re) (f' t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x => (f x).im) (f' t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  convert (hre.pow 2).add (him.pow 2) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma abs_re_mul_add_im_mul_le (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hnn : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

private lemma intervalIntegral_mono_subinterval {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_nn : ∀ t, 0 ≤ h t) {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ∫ u in c..d, h u ≤ ∫ u in a..b, h u := by
  rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le (hac.trans (hcd.trans hdb))]
  refine MeasureTheory.setIntegral_mono_set (hh_cont.integrableOn_Ioc)
    (Filter.Eventually.of_forall hh_nn) ?_
  exact Filter.Eventually.of_forall (Set.Ioc_subset_Ioc hac hdb)

private lemma gallagher_sobolev_pre {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {δ : ℝ} (hδ : 0 < δ) (t₀ : ℝ) :
    ‖f t₀‖ ^ 2 ≤
      (1 / δ) * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) +
        2 * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ * ‖f' t‖) := by
  set a : ℝ := t₀ - δ / 2
  set b : ℝ := t₀ + δ / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = δ := by dsimp [a, b]; ring
  have hat₀ : a ≤ t₀ := by dsimp [a]; linarith
  have ht₀b : t₀ ≤ b := by dsimp [b]; linarith
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  set g' : ℝ → ℝ := fun u => 2 * ((f u).re * (f' u).re + (f u).im * (f' u).im)
  have hg'_cont : Continuous g' := by
    dsimp [g']
    fun_prop
  set J : ℝ := ∫ u in a..b, 2 * (‖f u‖ * ‖f' u‖)
  have hJ_eq : J = 2 * ∫ u in a..b, ‖f u‖ * ‖f' u‖ := by
    dsimp [J]
    exact intervalIntegral.integral_const_mul 2 _
  have hpt : ∀ t ∈ Set.Icc a b, ‖f t₀‖ ^ 2 ≤ ‖f t‖ ^ 2 + J := by
    intro t ht
    have hftc : ∫ u in t..t₀, g' u = ‖f t₀‖ ^ 2 - ‖f t‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_norm_sq (hf x)) (hg'_cont.intervalIntegrable t t₀)
    have hbound : ∫ u in t..t₀, g' u ≤ J := by
      have hmaj_cont : Continuous (fun u => 2 * (‖f u‖ * ‖f' u‖)) := by fun_prop
      have hmaj_nn : ∀ u, 0 ≤ 2 * (‖f u‖ * ‖f' u‖) := fun u => by positivity
      rcases le_total t t₀ with htt₀ | ht₀t
      · calc ∫ u in t..t₀, g' u
            ≤ ∫ u in t..t₀, 2 * (‖f u‖ * ‖f' u‖) := by
              refine intervalIntegral.integral_mono_on htt₀
                (hg'_cont.intervalIntegrable t t₀) (hmaj_cont.intervalIntegrable t t₀) ?_
              intro u _
              have h1 := (le_abs_self _).trans (abs_re_mul_add_im_mul_le (f u) (f' u))
              dsimp [g']; linarith
          _ ≤ J := intervalIntegral_mono_subinterval hmaj_cont hmaj_nn ht.1 htt₀ ht₀b
      · rw [intervalIntegral.integral_symm t₀ t, ← intervalIntegral.integral_neg]
        calc ∫ u in t₀..t, -g' u
            ≤ ∫ u in t₀..t, 2 * (‖f u‖ * ‖f' u‖) := by
              refine intervalIntegral.integral_mono_on ht₀t
                (hg'_cont.neg.intervalIntegrable t₀ t) (hmaj_cont.intervalIntegrable t₀ t) ?_
              intro u _
              have h1 := (neg_le_abs _).trans (abs_re_mul_add_im_mul_le (f u) (f' u))
              dsimp [g']; linarith
          _ ≤ J := intervalIntegral_mono_subinterval hmaj_cont hmaj_nn hat₀ ht₀t ht.2
    linarith
  have hint_lhs : IntervalIntegrable (fun _ : ℝ => ‖f t₀‖ ^ 2) volume a b :=
    continuous_const.intervalIntegrable a b
  have hint_rhs : IntervalIntegrable (fun t : ℝ => ‖f t‖ ^ 2 + J) volume a b :=
    ((hf_cont.norm.pow 2).add continuous_const).intervalIntegrable a b
  have hint_mono : ∫ _ in a..b, ‖f t₀‖ ^ 2 ≤ ∫ t in a..b, (‖f t‖ ^ 2 + J) :=
    intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpt
  have hint_sq : IntervalIntegrable (fun t : ℝ => ‖f t‖ ^ 2) volume a b :=
    (show Continuous (fun t : ℝ => ‖f t‖ ^ 2) by fun_prop).intervalIntegrable a b
  rw [intervalIntegral.integral_const, smul_eq_mul, hba,
    intervalIntegral.integral_add hint_sq (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, hba] at hint_mono
  have hdiv : ‖f t₀‖ ^ 2 ≤ (1 / δ) * (∫ t in a..b, ‖f t‖ ^ 2) + J := by
    have hmul : δ * ‖f t₀‖ ^ 2 ≤ δ * ((1 / δ) * (∫ t in a..b, ‖f t‖ ^ 2) + J) := by
      have : δ * ((1 / δ) * (∫ t in a..b, ‖f t‖ ^ 2) + J) =
          (∫ t in a..b, ‖f t‖ ^ 2) + δ * J := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left hmul hδ
  rwa [hJ_eq] at hdiv

/-- **Gallagher's Sobolev inequality** (pointwise form with `Real.sqrt`). -/
theorem gallagher_sobolev {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {δ : ℝ} (hδ : 0 < δ) (t₀ : ℝ) :
    ‖f t₀‖ ^ 2 ≤
      (1 / δ) * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) +
        2 * Real.sqrt ((∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) *
          (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f' t‖ ^ 2)) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hab : t₀ - δ / 2 ≤ t₀ + δ / 2 := by linarith
  have hpre := gallagher_sobolev_pre hf hf' hδ t₀
  have hcs := intervalIntegral_cauchy_schwarz hab hf_cont.norm hf'.norm
  linarith

/-- **Gallagher's Sobolev inequality** (pointwise form with real powers `^(1/2)`). -/
theorem gallagher_sobolev_rpow {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {δ : ℝ} (hδ : 0 < δ) (t₀ : ℝ) :
    ‖f t₀‖ ^ 2 ≤
      (1 / δ) * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) +
        2 * (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f' t‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hab : t₀ - δ / 2 ≤ t₀ + δ / 2 := by linarith
  have hA : 0 ≤ ∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  have h := gallagher_sobolev hf hf' hδ t₀
  rw [Real.sqrt_mul hA, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at h
  linarith

private lemma sum_intervalIntegral_le_of_separated {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_nn : ∀ t, 0 ≤ h t) {T : ℝ} (hT : 0 ≤ T) {S : Finset ℝ}
    (hS_mem : ∀ t ∈ S, t ∈ Set.Icc (-T) T)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    ∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), h u ≤ ∫ u in (-T - 1)..(T + 1), h u := by
  have hle_each : ∀ t : ℝ, t - 1 / 2 ≤ t + 1 / 2 := fun t => by linarith
  have hle_big : -T - 1 ≤ T + 1 := by linarith
  simp_rw [intervalIntegral.integral_of_le (hle_each _)]
  rw [intervalIntegral.integral_of_le hle_big]
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℝ) (fun t => Set.Ioc (t - 1 / 2) (t + 1 / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro u hux huy
    have hsep := hS_sep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    have h1 : x - y < 1 := by linarith [hux.1, huy.2]
    have h2 : y - x < 1 := by linarith [huy.1, hux.2]
    have habs : |x - y| < 1 := abs_lt.mpr ⟨by linarith, h1⟩
    linarith
  rw [← MeasureTheory.integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hdisj
    (fun _ _ => hh_cont.integrableOn_Ioc)]
  refine MeasureTheory.setIntegral_mono_set (hh_cont.integrableOn_Ioc)
    (Filter.Eventually.of_forall hh_nn) ?_
  refine Filter.Eventually.of_forall ?_
  refine Set.iUnion₂_subset fun t ht => ?_
  have htIcc := hS_mem t ht
  exact Set.Ioc_subset_Ioc (by linarith [htIcc.1]) (by linarith [htIcc.2])

/-- **Gallagher's Sobolev inequality summed over `1`-separated points** in `[-T, T]`. -/
theorem gallagher_sobolev_sum {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') {T : ℝ} (hT : 0 ≤ T) {S : Finset ℝ}
    (hS_mem : ∀ t ∈ S, t ∈ Set.Icc (-T) T)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    ∑ t ∈ S, ‖f t‖ ^ 2 ≤
      (∫ t in (-T - 1)..(T + 1), ‖f t‖ ^ 2) +
        2 * Real.sqrt ((∫ t in (-T - 1)..(T + 1), ‖f t‖ ^ 2) *
          (∫ t in (-T - 1)..(T + 1), ‖f' t‖ ^ 2)) := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hsum_pre : ∑ t ∈ S, ‖f t‖ ^ 2 ≤
      (∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖f u‖ ^ 2) +
        2 * ∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖f u‖ * ‖f' u‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := gallagher_sobolev_pre hf hf' zero_lt_one t
    simpa only [div_one, one_mul] using h1
  have h1 : ∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖f u‖ ^ 2 ≤
      ∫ u in (-T - 1)..(T + 1), ‖f u‖ ^ 2 :=
    sum_intervalIntegral_le_of_separated (hf_cont.norm.pow 2) (fun _ => sq_nonneg _)
      hT hS_mem hS_sep
  have h2 : ∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), ‖f u‖ * ‖f' u‖ ≤
      ∫ u in (-T - 1)..(T + 1), ‖f u‖ * ‖f' u‖ :=
    sum_intervalIntegral_le_of_separated (hf_cont.norm.mul hf'.norm)
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hT hS_mem hS_sep
  have hcs := intervalIntegral_cauchy_schwarz (by linarith : -T - 1 ≤ T + 1)
    hf_cont.norm hf'.norm
  linarith

/-! ### Section 2: Dirichlet Character Orthogonality -/

/-- Complex Dirichlet character orthogonality modulo `Q ≥ 1`. -/
theorem dirichletChar_orthogonality {Q : ℕ} [NeZero Q] (m n : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, χ m * starRingEnd ℂ (χ n) =
      if Nat.Coprime m Q ∧ Nat.Coprime n Q ∧ (m : ZMod Q) = (n : ZMod Q) then
        (Nat.totient Q : ℂ)
      else 0 := by
  have : NeZero (Monoid.exponent (ZMod Q)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod Q)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  by_cases hn : IsUnit (n : ZMod Q)
  · have hnc : Nat.Coprime n Q := (ZMod.isUnit_iff_coprime n Q).mp hn
    have hconj : ∀ χ : DirichletCharacter ℂ Q,
        starRingEnd ℂ (χ (n : ZMod Q)) = χ ((n : ZMod Q)⁻¹) := by
      intro χ
      have h1 : starRingEnd ℂ (χ (n : ZMod Q)) = (χ (n : ZMod Q))⁻¹ := by
        rw [← RCLike.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
      rw [h1]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hn (n : ZMod Q)).mpr rfl, map_one]
    have hsum : ∑ χ : DirichletCharacter ℂ Q, χ m * starRingEnd ℂ (χ n) =
        ∑ χ : DirichletCharacter ℂ Q, χ (n : ZMod Q)⁻¹ * χ (m : ZMod Q) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hconj χ, mul_comm]
    rw [hsum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn (m : ZMod Q)]
    congr 1
    refine propext ⟨fun h => ?_, fun h => h.2.2.symm⟩
    have hm : IsUnit (m : ZMod Q) := h ▸ hn
    exact ⟨(ZMod.isUnit_iff_coprime m Q).mp hm, hnc, h.symm⟩
  · have hnc : ¬ Nat.Coprime n Q := (ZMod.isUnit_iff_coprime n Q).not.mp hn
    rw [ite_eq_right_iff.mpr (fun h => absurd h.2.1 hnc)]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hn, map_zero, mul_zero]

/-! ### Section 3: Continuous Hybrid Mean Value Theorem -/

/-- The Dirichlet polynomial `D(χ, t) = ∑_{1 ≤ n ≤ N} a(n) χ(n) n^{i t}`. -/
noncomputable def dirichletPoly {Q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ (Complex.I * (t : ℂ))

private lemma natCast_cpow_I_mul {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [hlog]
  congr 1
  ring

private lemma dirichletPoly_eq_sum_exp {Q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    dirichletPoly N a χ t =
      ∑ n ∈ Finset.Icc 1 N,
        a n * χ n * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
  unfold dirichletPoly
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [natCast_cpow_I_mul (Finset.mem_Icc.mp hn).1]

private lemma continuous_dirichletPoly {Q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) :
    Continuous (dirichletPoly N a χ) := by
  have heq : dirichletPoly N a χ = fun t : ℝ =>
      ∑ n ∈ Finset.Icc 1 N,
        a n * χ n * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) :=
    funext (dirichletPoly_eq_sum_exp N a χ)
  rw [heq]
  refine continuous_finsetSum _ fun n _ => ?_
  fun_prop

private lemma norm_dirichletPoly_le {Q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    ‖dirichletPoly N a χ t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := by
  rw [dirichletPoly_eq_sum_exp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    have : Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ) =
        (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

private lemma gaussian_fourier_real {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ t : ℝ, Complex.exp (Complex.I * (u : ℂ) * (t : ℂ)) *
        Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) =
      ((Real.sqrt Real.pi * T * Real.exp (-(T * u / 2) ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < (((1 / T ^ 2 : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    positivity
  rw [fourierIntegral_gaussian hb (u : ℂ)]
  have h1 : ((Real.pi : ℂ) / ((1 / T ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * T : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((1 / T ^ 2 : ℝ) : ℂ) = ((Real.pi * T ^ 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hT.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi * T ^ 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT.le]
  have h2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * ((1 / T ^ 2 : ℝ) : ℂ))) =
      ((Real.exp (-(T * u / 2) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [hT.ne']
    ring
  rw [h1, h2]
  push_cast
  ring

private lemma sum_inv_sq_tail_le (a M : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have hstrong : ∀ m : ℕ, a ≤ m →
      ∑ k ∈ Finset.Icc (a + 1) m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hma : a ≤ m
      · have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : m + 1 ∉ Finset.Icc (a + 1) m := by
          simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnotmem]
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have hsub : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
              1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp [hmpos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
            ring
          rw [hsub]
          gcongr
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hm1pos.le
        linarith [ih hma]
      · have hmeq : a = m + 1 := by omega
        subst hmeq
        have hemp : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
          ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, sub_self]
  by_cases haM : a ≤ M
  · have hMnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith [hstrong M haM]
  · have hemp : Finset.Icc (a + 1) M = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_inv_one_add_mul_sq_le {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, 1 / (1 + (s * (k : ℝ)) ^ 2) ≤ 3 / s := by
  set K₀ : ℕ := ⌊1 / s⌋₊
  by_cases hK : K₀ = 0
  · have hs1 : 1 < s := by
      have hlt : 1 / s < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
      rw [hK, Nat.cast_zero, zero_add] at hlt
      exact (div_lt_one hs).mp hlt
    have hstep1 : ∑ k ∈ Finset.Icc 1 M, 1 / (1 + (s * (k : ℝ)) ^ 2) ≤
        (1 / s ^ 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have h1 : 1 / (1 + (s * (k : ℝ)) ^ 2) ≤ 1 / (s * (k : ℝ)) ^ 2 := by
        gcongr
        linarith
      have h2 : 1 / (s * (k : ℝ)) ^ 2 = (1 / s ^ 2) * (1 / (k : ℝ) ^ 2) := by
        rw [mul_pow]; ring
      linarith
    have hsum2 : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
      cases M with
      | zero => simp
      | succ m =>
        have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : 1 ∉ Finset.Icc 2 (m + 1) := by simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have htail := sum_inv_sq_tail_le 1 (m + 1) le_rfl
        norm_num at htail ⊢
        linarith
    have hinv : 1 / s ^ 2 ≤ 1 / s := by
      have : s ≤ s ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le hs this
    have h2 : (1 / s ^ 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / s := by
      calc (1 / s ^ 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ (1 / s ^ 2) * 2 := by gcongr
        _ ≤ (1 / s) * 2 := by gcongr
        _ = 2 / s := by ring
    have h23 : 2 / s ≤ 3 / s := by gcongr; norm_num
    linarith
  · have hKpos : 1 ≤ K₀ := Nat.pos_of_ne_zero hK
    have hKle : (K₀ : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hKgt : 1 / s < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
    have hsplit : ∑ k ∈ Finset.Icc 1 M, 1 / (1 + (s * (k : ℝ)) ^ 2) =
        (∑ k ∈ (Finset.Icc 1 M).filter (fun k => k ≤ K₀), 1 / (1 + (s * (k : ℝ)) ^ 2)) +
          (∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀), 1 / (1 + (s * (k : ℝ)) ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hpart1 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k ≤ K₀),
        1 / (1 + (s * (k : ℝ)) ^ 2) ≤ 1 / s := by
      calc ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k ≤ K₀), 1 / (1 + (s * (k : ℝ)) ^ 2)
          ≤ ∑ _k ∈ (Finset.Icc 1 M).filter (fun k => k ≤ K₀), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [div_le_one (by positivity)]
            linarith [sq_nonneg (s * (k : ℝ))]
        _ = (((Finset.Icc 1 M).filter (fun k => k ≤ K₀)).card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ((Finset.Icc 1 K₀).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
              exact ⟨hk.1.1, hk.2⟩)
        _ = (K₀ : ℝ) := by simp
        _ ≤ 1 / s := hKle
    have hpart2 : ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀),
        1 / (1 + (s * (k : ℝ)) ^ 2) ≤ 2 / s := by
      have hfilt : (Finset.Icc 1 M).filter (fun k => ¬ k ≤ K₀) = Finset.Icc (K₀ + 1) M := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfilt]
      have h1 : ∑ k ∈ Finset.Icc (K₀ + 1) M, 1 / (1 + (s * (k : ℝ)) ^ 2) ≤
          (1 / s ^ 2) * ∑ k ∈ Finset.Icc (K₀ + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        have ha : 1 / (1 + (s * (k : ℝ)) ^ 2) ≤ 1 / (s * (k : ℝ)) ^ 2 := by
          gcongr; linarith
        have hb : 1 / (s * (k : ℝ)) ^ 2 = (1 / s ^ 2) * (1 / (k : ℝ) ^ 2) := by
          rw [mul_pow]; ring
        linarith
      have h2 := sum_inv_sq_tail_le K₀ M hKpos
      have hK_lower : 1 / s ≤ 2 * (K₀ : ℝ) := by
        have : (1 : ℝ) ≤ (K₀ : ℝ) := Nat.one_le_cast.mpr hKpos
        linarith
      have hinvK : 1 / (K₀ : ℝ) ≤ 2 * s := by
        have hKreal : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hKpos
        rw [div_le_iff₀ hKreal]
        have := mul_le_mul_of_nonneg_left hK_lower hs.le
        rw [mul_one_div_cancel hs.ne'] at this
        linarith
      calc ∑ k ∈ Finset.Icc (K₀ + 1) M, 1 / (1 + (s * (k : ℝ)) ^ 2)
          ≤ (1 / s ^ 2) * ∑ k ∈ Finset.Icc (K₀ + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 := h1
        _ ≤ (1 / s ^ 2) * (1 / (K₀ : ℝ)) := by gcongr
        _ ≤ (1 / s ^ 2) * (2 * s) := by gcongr
        _ = 2 / s := by field_simp [hs.ne']
    have hadd : 1 / s + 2 / s = 3 / s := by ring
    linarith

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  exact inv_anti₀ (by linarith) h1

private lemma log_sub_ge_div {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log ((a : ℝ) / (b : ℝ)) ≤ (a : ℝ) / (b : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hlog
  have hsub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hab)
  rw [hsub]
  have hdiv : ((b : ℝ) - (a : ℝ)) / (b : ℝ) = 1 - (a : ℝ) / (b : ℝ) := by
    field_simp [hb'.ne']
  linarith

private lemma kernel_sum_le {Q : ℕ} [NeZero Q] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    (Nat.totient Q : ℝ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (m : ZMod Q) = (n : ZMod Q)),
          Real.sqrt Real.pi * T *
            Real.exp (-(T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2) ≤
      Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)) := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQreal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ => (m : ZMod Q) = (n : ZMod Q))
  set f : ℕ → ℝ := fun n =>
    Real.sqrt Real.pi * T *
      Real.exp (-(T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2)
  set s : ℝ := T * (Q : ℝ) / (2 * (N : ℝ))
  have hs : 0 < s := by positivity
  -- Split `S` into `n = m`, `m < n`, and `n < m`.
  have hsplit1 : ∑ n ∈ S, f n =
      f m + ∑ n ∈ S.erase m, f n := by
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨hm, rfl⟩
    exact (Finset.add_sum_erase S f hmS).symm
  have hsplit2 : ∑ n ∈ S.erase m, f n =
      (∑ n ∈ (S.erase m).filter (fun n => m < n), f n) +
        (∑ n ∈ (S.erase m).filter (fun n => ¬ m < n), f n) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfm : f m = Real.sqrt Real.pi * T := by
    dsimp [f]
    simp
  -- Bound on `m < n` part
  have hgt : ∑ n ∈ (S.erase m).filter (fun n => m < n), f n ≤
      Real.sqrt Real.pi * T * (3 / s) := by
    set Sgt := (S.erase m).filter (fun n => m < n)
    have hmaps : ∀ n ∈ Sgt, (n - m) / Q ∈ Finset.Icc 1 N := by
      intro n hn
      simp only [Sgt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn
      have hdvd : Q ∣ n - m := by
        have hmod : m ≡ n [MOD Q] := (ZMod.natCast_eq_natCast_iff m n Q).mp hn.1.2.2
        exact (Nat.modEq_iff_dvd' (le_of_lt hn.2)).mp hmod
      have hpos : 0 < n - m := Nat.sub_pos_of_lt hn.2
      have hdiv_pos : 1 ≤ (n - m) / Q := by
        obtain ⟨k, hk⟩ := hdvd
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        rw [hk, Nat.mul_div_cancel_left k hQpos]
        exact hkpos
      exact Finset.mem_Icc.mpr ⟨hdiv_pos, (Nat.div_le_self (n - m) Q).trans (by omega)⟩
    have hinj : Set.InjOn (fun n => (n - m) / Q) (↑Sgt : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Sgt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn₁ hn₂
      have hd₁ : Q ∣ n₁ - m :=
        (Nat.modEq_iff_dvd' (le_of_lt hn₁.2)).mp ((ZMod.natCast_eq_natCast_iff m n₁ Q).mp hn₁.1.2.2)
      have hd₂ : Q ∣ n₂ - m :=
        (Nat.modEq_iff_dvd' (le_of_lt hn₂.2)).mp ((ZMod.natCast_eq_natCast_iff m n₂ Q).mp hn₂.1.2.2)
      have h1 : n₁ - m = Q * ((n₁ - m) / Q) := (Nat.mul_div_cancel' hd₁).symm
      have h2 : n₂ - m = Q * ((n₂ - m) / Q) := (Nat.mul_div_cancel' hd₂).symm
      dsimp only at heq
      rw [heq] at h1
      omega
    have hterm : ∀ n ∈ Sgt,
        f n ≤ Real.sqrt Real.pi * T * (1 / (1 + (s * (((n - m) / Q : ℕ) : ℝ)) ^ 2)) := by
      intro n hn
      simp only [Sgt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn
      have hdvd : Q ∣ n - m :=
        (Nat.modEq_iff_dvd' (le_of_lt hn.2)).mp ((ZMod.natCast_eq_natCast_iff m n Q).mp hn.1.2.2)
      set k : ℕ := (n - m) / Q
      have hnm : n - m = Q * k := (Nat.mul_div_cancel' hdvd).symm
      have hlog1 := log_sub_ge_div (Finset.mem_Icc.mp hm).1 hn.2
      have hlog2 : (k : ℝ) * (Q : ℝ) / (N : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        have hstep : (k : ℝ) * (Q : ℝ) / (N : ℝ) ≤ ((n - m : ℕ) : ℝ) / (n : ℝ) := by
          rw [hnm, Nat.cast_mul, mul_comm (Q : ℝ) (k : ℝ)]
          gcongr
          · exact Nat.cast_pos.mpr (by omega)
          · exact_mod_cast hn.1.2.1.2
        linarith
      have hsq : (s * (k : ℝ)) ^ 2 ≤ (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2 := by
        have heq_neg : (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2 =
            (T * (Real.log (n : ℝ) - Real.log (m : ℝ)) / 2) ^ 2 := by ring
        rw [heq_neg]
        have hsk : s * (k : ℝ) = T * ((k : ℝ) * (Q : ℝ) / (N : ℝ)) / 2 := by
          dsimp [s]; ring
        rw [hsk]
        have hsk_nn : 0 ≤ T * ((k : ℝ) * (Q : ℝ) / (N : ℝ)) / 2 := by positivity
        have hle_lin : T * ((k : ℝ) * (Q : ℝ) / (N : ℝ)) / 2 ≤
            T * (Real.log (n : ℝ) - Real.log (m : ℝ)) / 2 := by gcongr
        nlinarith
      dsimp [f]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Real.exp (-(T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2)
          ≤ Real.exp (-(s * (k : ℝ)) ^ 2) := Real.exp_le_exp.mpr (neg_le_neg hsq)
        _ ≤ 1 / (1 + (s * (k : ℝ)) ^ 2) := exp_neg_le_inv_one_add (sq_nonneg _)
    calc ∑ n ∈ Sgt, f n
        ≤ ∑ n ∈ Sgt, Real.sqrt Real.pi * T * (1 / (1 + (s * (((n - m) / Q : ℕ) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt Real.pi * T * ∑ n ∈ Sgt, 1 / (1 + (s * (((n - m) / Q : ℕ) : ℝ)) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt Real.pi * T * ∑ k ∈ Finset.Icc 1 N, 1 / (1 + (s * (k : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have himg : ∑ n ∈ Sgt, 1 / (1 + (s * (((n - m) / Q : ℕ) : ℝ)) ^ 2) =
              ∑ k ∈ Sgt.image (fun n => (n - m) / Q), 1 / (1 + (s * (k : ℝ)) ^ 2) :=
            (Finset.sum_image (f := fun k : ℕ => 1 / (1 + (s * (k : ℝ)) ^ 2)) hinj).symm
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          exact hmaps n hn
      _ ≤ Real.sqrt Real.pi * T * (3 / s) :=
          mul_le_mul_of_nonneg_left (sum_inv_one_add_mul_sq_le hs N) (by positivity)
  -- Bound on `n < m` part
  have hlt : ∑ n ∈ (S.erase m).filter (fun n => ¬ m < n), f n ≤
      Real.sqrt Real.pi * T * (3 / s) := by
    set Slt := (S.erase m).filter (fun n => ¬ m < n)
    have hlt_lt : ∀ n ∈ Slt, n < m := by
      intro n hn
      simp only [Slt, Finset.mem_filter, Finset.mem_erase] at hn
      omega
    have hmaps : ∀ n ∈ Slt, (m - n) / Q ∈ Finset.Icc 1 N := by
      intro n hn
      have hnlt := hlt_lt n hn
      simp only [Slt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn
      have hdvd : Q ∣ m - n := by
        have hmod : n ≡ m [MOD Q] := ((ZMod.natCast_eq_natCast_iff m n Q).mp hn.1.2.2).symm
        exact (Nat.modEq_iff_dvd' (le_of_lt hnlt)).mp hmod
      have hdiv_pos : 1 ≤ (m - n) / Q := by
        obtain ⟨k, hk⟩ := hdvd
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        rw [hk, Nat.mul_div_cancel_left k hQpos]
        exact hkpos
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨hdiv_pos, (Nat.div_le_self (m - n) Q).trans (by omega)⟩
    have hinj : Set.InjOn (fun n => (m - n) / Q) (↑Slt : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1lt := hlt_lt n₁ (Finset.mem_coe.mp hn₁)
      have h2lt := hlt_lt n₂ (Finset.mem_coe.mp hn₂)
      simp only [Finset.mem_coe, Slt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn₁ hn₂
      have hd₁ : Q ∣ m - n₁ :=
        (Nat.modEq_iff_dvd' (le_of_lt h1lt)).mp ((ZMod.natCast_eq_natCast_iff m n₁ Q).mp hn₁.1.2.2).symm
      have hd₂ : Q ∣ m - n₂ :=
        (Nat.modEq_iff_dvd' (le_of_lt h2lt)).mp ((ZMod.natCast_eq_natCast_iff m n₂ Q).mp hn₂.1.2.2).symm
      have h1 : m - n₁ = Q * ((m - n₁) / Q) := (Nat.mul_div_cancel' hd₁).symm
      have h2 : m - n₂ = Q * ((m - n₂) / Q) := (Nat.mul_div_cancel' hd₂).symm
      dsimp only at heq
      rw [heq] at h1
      omega
    have hterm : ∀ n ∈ Slt,
        f n ≤ Real.sqrt Real.pi * T * (1 / (1 + (s * (((m - n) / Q : ℕ) : ℝ)) ^ 2)) := by
      intro n hn
      have hnlt := hlt_lt n hn
      simp only [Slt, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc] at hn
      have hdvd : Q ∣ m - n :=
        (Nat.modEq_iff_dvd' (le_of_lt hnlt)).mp ((ZMod.natCast_eq_natCast_iff m n Q).mp hn.1.2.2).symm
      set k : ℕ := (m - n) / Q
      have hmn : m - n = Q * k := (Nat.mul_div_cancel' hdvd).symm
      have hlog1 := log_sub_ge_div hn.1.2.1.1 hnlt
      have hlog2 : (k : ℝ) * (Q : ℝ) / (N : ℝ) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
        have hstep : (k : ℝ) * (Q : ℝ) / (N : ℝ) ≤ ((m - n : ℕ) : ℝ) / (m : ℝ) := by
          rw [hmn, Nat.cast_mul, mul_comm (Q : ℝ) (k : ℝ)]
          gcongr
          · exact Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
          · exact_mod_cast (Finset.mem_Icc.mp hm).2
        linarith
      have hsq : (s * (k : ℝ)) ^ 2 ≤ (T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2 := by
        have hsk : s * (k : ℝ) = T * ((k : ℝ) * (Q : ℝ) / (N : ℝ)) / 2 := by
          dsimp [s]; ring
        rw [hsk]
        have hsk_nn : 0 ≤ T * ((k : ℝ) * (Q : ℝ) / (N : ℝ)) / 2 := by positivity
        have hle_lin : T * ((k : ℝ) * (Q : ℝ) / (N : ℝ)) / 2 ≤
            T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2 := by gcongr
        nlinarith
      dsimp [f]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Real.exp (-(T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2)
          ≤ Real.exp (-(s * (k : ℝ)) ^ 2) := Real.exp_le_exp.mpr (neg_le_neg hsq)
        _ ≤ 1 / (1 + (s * (k : ℝ)) ^ 2) := exp_neg_le_inv_one_add (sq_nonneg _)
    calc ∑ n ∈ Slt, f n
        ≤ ∑ n ∈ Slt, Real.sqrt Real.pi * T * (1 / (1 + (s * (((m - n) / Q : ℕ) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = Real.sqrt Real.pi * T * ∑ n ∈ Slt, 1 / (1 + (s * (((m - n) / Q : ℕ) : ℝ)) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt Real.pi * T * ∑ k ∈ Finset.Icc 1 N, 1 / (1 + (s * (k : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have himg : ∑ n ∈ Slt, 1 / (1 + (s * (((m - n) / Q : ℕ) : ℝ)) ^ 2) =
              ∑ k ∈ Slt.image (fun n => (m - n) / Q), 1 / (1 + (s * (k : ℝ)) ^ 2) :=
            (Finset.sum_image (f := fun k : ℕ => 1 / (1 + (s * (k : ℝ)) ^ 2)) hinj).symm
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          exact hmaps n hn
      _ ≤ Real.sqrt Real.pi * T * (3 / s) :=
          mul_le_mul_of_nonneg_left (sum_inv_one_add_mul_sq_le hs N) (by positivity)
  have hsum_all : ∑ n ∈ S, f n ≤ Real.sqrt Real.pi * T + 2 * (Real.sqrt Real.pi * T * (3 / s)) := by
    linarith [hsplit1, hsplit2, hfm, hgt, hlt]
  have hsimp : 2 * (Real.sqrt Real.pi * T * (3 / s)) =
      12 * Real.sqrt Real.pi * (N : ℝ) / (Q : ℝ) := by
    dsimp [s]
    field_simp [hT.ne', hQreal.ne', hNreal.ne']
    ring
  rw [hsimp] at hsum_all
  have htot : (Nat.totient Q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr (Nat.totient_le Q)
  have htot_mul : (Nat.totient Q : ℝ) * (12 * Real.sqrt Real.pi * (N : ℝ) / (Q : ℝ)) ≤
      12 * Real.sqrt Real.pi * (N : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hQreal]
    have hnn : 0 ≤ 12 * Real.sqrt Real.pi * (N : ℝ) := by positivity
    nlinarith
  calc (Nat.totient Q : ℝ) * ∑ n ∈ S, f n
      ≤ (Nat.totient Q : ℝ) * (Real.sqrt Real.pi * T +
          12 * Real.sqrt Real.pi * (N : ℝ) / (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
    _ = Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T) +
          (Nat.totient Q : ℝ) * (12 * Real.sqrt Real.pi * (N : ℝ) / (Q : ℝ)) := by ring
    _ ≤ Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T) +
          12 * Real.sqrt Real.pi * (N : ℝ) := by linarith
    _ = Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)) := by ring

/-- **Continuous Single-Modulus Hybrid Mean Value Theorem** via a Gaussian majorant. -/
theorem hybrid_mean_value_continuous {Q : ℕ} [NeZero Q] {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ Q, ∫ t in (-T)..T, ‖dirichletPoly N a χ t‖ ^ 2 ≤
      100 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hT_le : -T ≤ T := by linarith
  -- Step 1: Majorize `1_{[-T, T]}(t)` by `e * exp(-(t / T)^2)` for each `χ`.
  have hgauss_int : ∀ χ : DirichletCharacter ℂ Q,
      Integrable (fun t : ℝ => Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2) := by
    intro χ
    have hbase : Integrable (fun t : ℝ => Real.exp (-(1 / T ^ 2) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / T ^ 2)
    have heq_base : ∀ t : ℝ, Real.exp (-(t / T) ^ 2) = Real.exp (-(1 / T ^ 2) * t ^ 2) := by
      intro t; congr 1; ring
    simp_rw [heq_base]
    set M : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖
    have hcont_D : Continuous (dirichletPoly N a χ) := continuous_dirichletPoly N a χ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2) volume :=
      (show Continuous (fun t : ℝ => Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2)
        by fun_prop).aestronglyMeasurable
    refine Integrable.mono' (hbase.const_mul (M ^ 2)) hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hD := norm_dirichletPoly_le N a χ t
    have hD2 : ‖dirichletPoly N a χ t‖ ^ 2 ≤ M ^ 2 := by
      have : 0 ≤ ‖dirichletPoly N a χ t‖ := norm_nonneg _
      nlinarith
    have hexp_nn : 0 ≤ Real.exp (-(1 / T ^ 2) * t ^ 2) := (Real.exp_pos _).le
    nlinarith
  have hstep1 : ∑ χ : DirichletCharacter ℂ Q, ∫ t in (-T)..T, ‖dirichletPoly N a χ t‖ ^ 2 ≤
      Real.exp 1 * ∑ χ : DirichletCharacter ℂ Q,
        ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [intervalIntegral.integral_of_le hT_le]
    have hsub : ∫ t in Set.Ioc (-T) T, ‖dirichletPoly N a χ t‖ ^ 2 ≤
        ∫ t in Set.Ioc (-T) T,
          Real.exp 1 * (Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2) := by
      refine MeasureTheory.setIntegral_mono_on
        (((continuous_dirichletPoly N a χ).norm.pow 2).integrableOn_Ioc)
        (((hgauss_int χ).const_mul (Real.exp 1)).integrableOn) measurableSet_Ioc ?_
      intro t ht
      have ht_abs : |t| ≤ T := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
      have hsq : (t / T) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hT), ← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      have h1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-(t / T) ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have hnn : 0 ≤ ‖dirichletPoly N a χ t‖ ^ 2 := sq_nonneg _
      nlinarith
    calc ∫ t in Set.Ioc (-T) T, ‖dirichletPoly N a χ t‖ ^ 2
        ≤ ∫ t in Set.Ioc (-T) T,
            Real.exp 1 * (Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2) := hsub
      _ = Real.exp 1 *
            ∫ t in Set.Ioc (-T) T, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ Real.exp 1 *
            ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
          exact MeasureTheory.setIntegral_le_integral (hgauss_int χ)
            (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  -- Step 2: Expand each Gaussian integral via `gaussian_fourier_real`.
  set K : ℕ → ℕ → ℝ := fun m n =>
    Real.sqrt Real.pi * T *
      Real.exp (-(T * (Real.log (m : ℝ) - Real.log (n : ℝ)) / 2) ^ 2)
  have hstep2_each : ∀ χ : DirichletCharacter ℂ Q,
      ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 =
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)) * (χ m * starRingEnd ℂ (χ n)) * (K m n : ℂ)).re := by
    intro χ
    have hre_int : ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 =
        (∫ t : ℝ, ((Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 : ℝ) : ℂ)).re := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [hre_int]
    congr 1
    have hexpand : ∀ t : ℝ,
        ((Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((a m * starRingEnd ℂ (a n)) * (χ m * starRingEnd ℂ (χ n))) *
              (Complex.exp (Complex.I * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
                Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
      intro t
      have hnorm : ((‖dirichletPoly N a χ t‖ ^ 2 : ℝ) : ℂ) =
          dirichletPoly N a χ t * starRingEnd ℂ (dirichletPoly N a χ t) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm, dirichletPoly_eq_sum_exp, map_sum,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_exp]
      have hgauss_eq : Complex.exp ((-(t / T) ^ 2 : ℝ) : ℂ) =
          Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
        congr 1; push_cast; ring
      have hexp_mul :
          Complex.exp (Complex.I * ((Real.log (m : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hgauss_eq, ← hexp_mul]
      ring
    simp_rw [hexpand]
    have hint_term : ∀ m n : ℕ,
        Integrable (fun t : ℝ =>
          ((a m * starRingEnd ℂ (a n)) * (χ m * starRingEnd ℂ (χ n))) *
            (Complex.exp (Complex.I * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))) := by
      intro m n
      refine Integrable.const_mul ?_ _
      have hb : 0 < (((1 / T ^ 2 : ℝ) : ℂ)).re := by simp only [Complex.ofReal_re]; positivity
      have hq := integrable_cexp_quadratic hb
        (Complex.I * ((Real.log (m : ℝ) - Real.log (n : ℝ) : ℝ) : ℂ)) 0
      convert hq using 1
      ext t
      rw [← Complex.exp_add]
      congr 1; ring
    rw [MeasureTheory.integral_finsetSum _ (fun m _ =>
      MeasureTheory.integrable_finsetSum _ (fun n _ => hint_term m n))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_finsetSum _ (fun n _ => hint_term m n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MeasureTheory.integral_const_mul, gaussian_fourier_real hT]
  -- Step 3: Sum over `χ`, apply orthogonality, and bound via AM-GM + `kernel_sum_le`.
  have hstep3 : ∑ χ : DirichletCharacter ℂ Q,
      ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 ≤
        Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    simp_rw [hstep2_each]
    rw [← Complex.re_sum]
    have hswap : ∑ χ : DirichletCharacter ℂ Q,
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)) * (χ m * starRingEnd ℂ (χ n)) * (K m n : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)) *
            (∑ χ : DirichletCharacter ℂ Q, χ m * starRingEnd ℂ (χ n)) * (K m n : ℂ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hswap]
    simp_rw [dirichletChar_orthogonality]
    rw [Complex.re_sum]
    have hre_bound : ∀ m ∈ Finset.Icc 1 N,
        (∑ n ∈ Finset.Icc 1 N,
          (a m * starRingEnd ℂ (a n)) *
            (if Nat.Coprime m Q ∧ Nat.Coprime n Q ∧ (m : ZMod Q) = (n : ZMod Q) then
              (Nat.totient Q : ℂ) else 0) * (K m n : ℂ)).re ≤
        ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) := by
      intro m _
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hKnn : 0 ≤ K m n := by dsimp [K]; positivity
      have htotnn : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := Nat.cast_nonneg _
      have ham : (a m * starRingEnd ℂ (a n)).re ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
        have h1 : (a m * starRingEnd ℂ (a n)).re ≤ ‖a m * starRingEnd ℂ (a n)‖ :=
          Complex.re_le_norm _
        rw [norm_mul, Complex.norm_conj] at h1
        nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      split_ifs with h1 h2 h2
      · have hre_mul : ((a m * starRingEnd ℂ (a n)) * (Nat.totient Q : ℂ) * (K m n : ℂ)).re =
            (a m * starRingEnd ℂ (a n)).re * ((Nat.totient Q : ℝ) * K m n) := by
          simp [Complex.mul_re]
          ring
        rw [hre_mul]
        exact mul_le_mul_of_nonneg_right ham (mul_nonneg htotnn hKnn)
      · exact absurd h1.2.2 h2
      · simp only [mul_zero, zero_mul, Complex.zero_re]
        positivity
      · simp only [mul_zero, zero_mul, Complex.zero_re, le_refl]
    have hsymm : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
          (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) =
        ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
          ((Nat.totient Q : ℝ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (m : ZMod Q) = (n : ZMod Q)), K m n) := by
      have hsplit : ∀ m n : ℕ,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) =
          (‖a m‖ ^ 2 / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) +
          (‖a n‖ ^ 2 / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) := by
        intro m n; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsecond : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (‖a n‖ ^ 2 / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (‖a m‖ ^ 2 / 2) *
              (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        have hKsym : K n m = K m n := by
          dsimp [K]
          congr 2
          ring
        rw [hKsym]
        by_cases h : (n : ZMod Q) = (m : ZMod Q)
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      have hdouble : ∀ n : ℕ,
          (‖a m‖ ^ 2 / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) +
          (‖a m‖ ^ 2 / 2) *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) =
          ‖a m‖ ^ 2 *
            (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) := by
        intro n; ring
      simp_rw [hdouble]
      rw [← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
    calc ∑ m ∈ Finset.Icc 1 N,
            (∑ n ∈ Finset.Icc 1 N,
              (a m * starRingEnd ℂ (a n)) *
                (if Nat.Coprime m Q ∧ Nat.Coprime n Q ∧ (m : ZMod Q) = (n : ZMod Q) then
                  (Nat.totient Q : ℂ) else 0) * (K m n : ℂ)).re
        ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
              (if (m : ZMod Q) = (n : ZMod Q) then (Nat.totient Q : ℝ) * K m n else 0) :=
          Finset.sum_le_sum hre_bound
      _ = ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
            ((Nat.totient Q : ℝ) *
              ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (m : ZMod Q) = (n : ZMod Q)), K m n) :=
          hsymm
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
            (Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact mul_le_mul_of_nonneg_left (kernel_sum_le hT hN hm) (sq_nonneg _)
      _ = Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)) *
            ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  -- Step 4: Combine with `exp 1 < 3` and `√π < 2` so `e * √π * 12 < 72 ≤ 100`.
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hsqrtpi : Real.sqrt Real.pi ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hconst : Real.exp 1 * (Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ))) ≤
      100 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) := by
    have htotT : 0 ≤ (Nat.totient Q : ℝ) * T := mul_nonneg (Nat.cast_nonneg _) hT.le
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h12 : (Nat.totient Q : ℝ) * T + 12 * (N : ℝ) ≤
        12 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) := by linarith
    have hesq : Real.exp 1 * Real.sqrt Real.pi ≤ 6 := by
      have : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
      nlinarith [Real.exp_pos 1]
    have hmul : Real.exp 1 * Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)) ≤
        6 * (12 * ((Nat.totient Q : ℝ) * T + (N : ℝ))) := by
      refine mul_le_mul hesq h12 (by positivity) (by positivity)
    linarith
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ χ : DirichletCharacter ℂ Q, ∫ t in (-T)..T, ‖dirichletPoly N a χ t‖ ^ 2
      ≤ Real.exp 1 * ∑ χ : DirichletCharacter ℂ Q,
          ∫ t : ℝ, Real.exp (-(t / T) ^ 2) * ‖dirichletPoly N a χ t‖ ^ 2 := hstep1
    _ ≤ Real.exp 1 * (Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hstep3 (Real.exp_pos 1).le
    _ = (Real.exp 1 * (Real.sqrt Real.pi * ((Nat.totient Q : ℝ) * T + 12 * (N : ℝ)))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 100 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst hsum_nn

/-! ### Section 4: Discrete 1-Separated Hybrid Large Sieve -/

/-- The `t`-derivative of `dirichletPoly N a χ t` is the Dirichlet polynomial with coefficients
`i * (log n) * a(n)`. -/
lemma hasDerivAt_dirichletPoly {Q : ℕ} (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    HasDerivAt (dirichletPoly N a χ)
      (dirichletPoly N (fun n => Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * a n) χ t) t := by
  have heq : dirichletPoly N a χ = fun u : ℝ =>
      ∑ n ∈ Finset.Icc 1 N,
        a n * χ n * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (u : ℂ)) :=
    funext (dirichletPoly_eq_sum_exp N a χ)
  rw [heq, dirichletPoly_eq_sum_exp]
  have hsum : HasDerivAt
      (fun u : ℝ => ∑ n ∈ Finset.Icc 1 N,
        a n * χ n * Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (u : ℂ)))
      (∑ n ∈ Finset.Icc 1 N,
        a n * χ n * (Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * 1))) t := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    set c : ℂ := Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ)
    have hexp : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) (Complex.exp (c * (t : ℂ)) * (c * 1))
        (t : ℂ) := ((hasDerivAt_id (t : ℂ)).const_mul c).cexp
    exact hexp.comp_ofReal.const_mul (a n * χ n)
  convert hsum using 1
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma two_mul_sqrt_mul_le {A B L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 < L) :
    2 * Real.sqrt (A * B) ≤ L * A + (1 / L) * B := by
  have hrhs : 0 ≤ (L * A + (1 / L) * B) / 2 := by positivity
  have hsq : A * B ≤ ((L * A + (1 / L) * B) / 2) ^ 2 := by
    have hdiff : ((L * A + (1 / L) * B) / 2) ^ 2 - A * B =
        ((L * A - (1 / L) * B) / 2) ^ 2 := by
      field_simp [hL.ne']
      ring
    linarith [sq_nonneg ((L * A - (1 / L) * B) / 2)]
  have hsqrt : Real.sqrt (A * B) ≤ (L * A + (1 / L) * B) / 2 :=
    (Real.sqrt_le_iff).mpr ⟨hrhs, hsq⟩
  linarith

/-- **Discrete `1`-Separated Single-Modulus Hybrid Large Sieve**. -/
theorem hybrid_large_sieve {Q : ℕ} [NeZero Q] {T : ℝ} (hT : 1 ≤ T)
    {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ)
    (S : DirichletCharacter ℂ Q → Finset ℝ)
    (hS_mem : ∀ χ, ∀ t ∈ S χ, t ∈ Set.Icc (-T) T)
    (hS_sep : ∀ χ, ∀ x ∈ S χ, ∀ y ∈ S χ, x ≠ y → 1 ≤ |x - y|) :
    ∑ χ : DirichletCharacter ℂ Q, ∑ t ∈ S χ, ‖dirichletPoly N a χ t‖ ^ 2 ≤
      400 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * (1 + Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  set b : ℕ → ℂ := fun n => Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * a n
  have hT_nn : 0 ≤ T := by linarith
  have hT1_pos : 0 < T + 1 := by linarith
  have hneg : -T - 1 = -(T + 1) := by ring
  -- Continuous mean value bounds for `a` and `b` on `[-(T+1), T+1]`
  have hMV_a : ∑ χ : DirichletCharacter ℂ Q,
      ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N a χ t‖ ^ 2 ≤
      200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [hneg]
    have h := hybrid_mean_value_continuous (Q := Q) hT1_pos hN a
    have hfactor : (Nat.totient Q : ℝ) * (T + 1) + (N : ℝ) ≤
        2 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) := by
      have htot : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := Nat.cast_nonneg _
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ χ : DirichletCharacter ℂ Q, ∫ t in (-(T + 1))..(T + 1), ‖dirichletPoly N a χ t‖ ^ 2
        ≤ 100 * ((Nat.totient Q : ℝ) * (T + 1) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := h
      _ ≤ 100 * (2 * ((Nat.totient Q : ℝ) * T + (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
          gcongr
      _ = 200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
  by_cases hN1 : N = 1
  · subst hN1
    have hb_zero : ∀ χ : DirichletCharacter ℂ Q, ∀ t : ℝ, dirichletPoly 1 b χ t = 0 := by
      intro χ t
      simp [dirichletPoly, b]
    have hsum_sob : ∑ χ : DirichletCharacter ℂ Q, ∑ t ∈ S χ, ‖dirichletPoly 1 a χ t‖ ^ 2 ≤
        ∑ χ : DirichletCharacter ℂ Q,
          ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly 1 a χ t‖ ^ 2 := by
      refine Finset.sum_le_sum fun χ _ => ?_
      have hderiv : ∀ t : ℝ, HasDerivAt (dirichletPoly 1 a χ) (dirichletPoly 1 b χ t) t :=
        hasDerivAt_dirichletPoly 1 a χ
      have hsob := gallagher_sobolev_sum hderiv
        (continuous_dirichletPoly 1 b χ) hT_nn (hS_mem χ) (hS_sep χ)
      simp only [hb_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero,
        mul_zero, Real.sqrt_zero, add_zero] at hsob
      exact hsob
    have hrhs : 200 * ((Nat.totient Q : ℝ) * T + (1 : ℕ)) * ∑ n ∈ Finset.Icc 1 1, ‖a n‖ ^ 2 ≤
        400 * ((Nat.totient Q : ℝ) * T + (1 : ℕ)) * (1 + Real.log ((1 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 1, ‖a n‖ ^ 2 := by
      simp only [Nat.cast_one, Real.log_one, add_zero, mul_one]
      have hnn1 : 0 ≤ (Nat.totient Q : ℝ) * T + 1 := by positivity
      have hnn2 : 0 ≤ ∑ n ∈ Finset.Icc 1 1, ‖a n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    exact hsum_sob.trans (hMV_a.trans hrhs)
  · have hN2 : 2 ≤ N := by omega
    set L : ℝ := Real.log (N : ℝ)
    have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hMV_b : ∑ χ : DirichletCharacter ℂ Q,
        ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N b χ t‖ ^ 2 ≤
        200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
      rw [hneg]
      have h := hybrid_mean_value_continuous (Q := Q) hT1_pos hN b
      have hfactor : (Nat.totient Q : ℝ) * (T + 1) + (N : ℝ) ≤
          2 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) := by
        have htot : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := Nat.cast_nonneg _
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hb_sum : ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 ≤ L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
        have hlog_le : Real.log (n : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hnN)
        have hbn : ‖b n‖ = Real.log (n : ℝ) * ‖a n‖ := by
          dsimp [b]
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hlog_nn]
        rw [hbn, mul_pow]
        gcongr
      have hsum_b_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmain_nn : 0 ≤ (Nat.totient Q : ℝ) * T + (N : ℝ) := by positivity
      calc ∑ χ : DirichletCharacter ℂ Q, ∫ t in (-(T + 1))..(T + 1), ‖dirichletPoly N b χ t‖ ^ 2
          ≤ 100 * ((Nat.totient Q : ℝ) * (T + 1) + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := h
        _ ≤ 100 * (2 * ((Nat.totient Q : ℝ) * T + (N : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
            gcongr
        _ = 200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by ring
        _ ≤ 200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) *
              (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
            gcongr
    have hstep_sob : ∑ χ : DirichletCharacter ℂ Q, ∑ t ∈ S χ, ‖dirichletPoly N a χ t‖ ^ 2 ≤
        (1 + L) * (∑ χ : DirichletCharacter ℂ Q,
          ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N a χ t‖ ^ 2) +
        (1 / L) * (∑ χ : DirichletCharacter ℂ Q,
          ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N b χ t‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ => ?_
      have hsob := gallagher_sobolev_sum (hasDerivAt_dirichletPoly N a χ)
        (continuous_dirichletPoly N b χ) hT_nn (hS_mem χ) (hS_sep χ)
      have hA : 0 ≤ ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N a χ t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hB : 0 ≤ ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N b χ t‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hamgm := two_mul_sqrt_mul_le hA hB hL
      linarith
    have hcombine :
        (1 + L) * (200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
        (1 / L) * (200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) *
          (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) ≤
        400 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * (1 + L) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
      have h1 : (1 / L) * (200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) *
            (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) =
          L * (200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
        field_simp [hL.ne']
      rw [h1]
      have hnn : 0 ≤ ((Nat.totient Q : ℝ) * T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith
    calc ∑ χ : DirichletCharacter ℂ Q, ∑ t ∈ S χ, ‖dirichletPoly N a χ t‖ ^ 2
        ≤ (1 + L) * (∑ χ : DirichletCharacter ℂ Q,
            ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N a χ t‖ ^ 2) +
          (1 / L) * (∑ χ : DirichletCharacter ℂ Q,
            ∫ t in (-T - 1)..(T + 1), ‖dirichletPoly N b χ t‖ ^ 2) := hstep_sob
      _ ≤ (1 + L) * (200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) +
          (1 / L) * (200 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) *
            (L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) := by
          gcongr
      _ ≤ 400 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * (1 + L) *
            ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hcombine

end GoldbachE9
