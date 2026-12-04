import GoldbachE9.Statement
import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Analysis.Sieve
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth Mollifiers, Smooth-to-Sharp Squeezing, and 2D Selberg Endpoint Tail Bound

This module formalizes the smooth-to-sharp transfer machinery (`final-paper.md` §5.3 &
`lean形式化计划书.md` §2.3):

1. **Smooth Mollifiers on `(0, 1)`** (`smoothMollifier`, `exists_smooth_mollifier`,
   `exists_lower_mollifier`, `exists_upper_mollifier`, `smooth_sum_squeeze_card`):
   Constructed via a single `ContDiffBump` centered at `1 / 2` with `rIn = 1 / 2 - η` and
   `rOut = 1 / 2 - η / 2` (`0 < η ≤ 1 / 10`), yielding a `C^∞` (`ContDiff ℝ ∞`) compactly
   supported mollifier `w : ℝ → ℝ` with `support w ⊆ [η / 2, 1 - η / 2]`, `0 ≤ w ≤ 1`,
   `w = 1` on `[η, 1 - η]`, and `1 - 2 * η ≤ ∫ t in 0..1, w t ≤ 1`.
2. **Smooth-to-Sharp Squeezing Theorem** (`smooth_to_sharp_tendsto_of_integral`,
   `smooth_to_sharp_tendsto`, `smooth_to_sharp_tendsto_of_forall_mollifier`):
   Transfers smooth asymptotics with `O(η)` endpoint tails to the exact sharp count asymptotic.
3. **2D Selberg Endpoint Tail Bound** (`endpointTailSet`, `endpointTailConst`,
   `endpoint_tails_selberg_bound_activeProducts`, `endpoint_tails_selberg_bound`,
   `exists_endpoint_tails_selberg_bound`):
   Bounds the cardinality of endpoint representations `p < η N` or `(1 - η) N < p` using
   `twin_linear_sieve_upper_2d_singularSeriesMod` summed over `a ∈ cfg.activeProducts N`.
-/

open scoped Classical ContDiff
open Filter Topology Finset MeasureTheory

namespace GoldbachE9

/-! ### Section 1: Smooth Mollifiers on `(0, 1)` -/

section SmoothMollifiers

/-- Bundled `ContDiffBump` centered at `1 / 2` with inner radius `1 / 2 - η` and outer radius
`1 / 2 - η / 2`. For `0 < η ≤ 1 / 10`, this single bump gives a `C^∞` mollifier equal to `1` on
`[η, 1 - η]` and supported in `(η / 2, 1 - η / 2) ⊆ [η / 2, 1 - η / 2]`. -/
noncomputable def smoothMollifierBump {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 2 - η
  rOut := 1 / 2 - η / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- Explicit `C^∞` smooth mollifier `w_η : ℝ → ℝ` on `(0, 1)`. -/
noncomputable def smoothMollifier {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) : ℝ → ℝ :=
  smoothMollifierBump hη0 hη1

lemma smoothMollifier_contDiff {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ContDiff ℝ ∞ (smoothMollifier hη0 hη1) :=
  (smoothMollifierBump hη0 hη1).contDiff (n := (⊤ : ℕ∞))

lemma smoothMollifier_contDiff_nat {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (n : ℕ) :
    ContDiff ℝ n (smoothMollifier hη0 hη1) :=
  (smoothMollifierBump hη0 hη1).contDiff (n := (n : ℕ∞))

lemma smoothMollifier_continuous {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    Continuous (smoothMollifier hη0 hη1) :=
  (smoothMollifierBump hη0 hη1).continuous

lemma smoothMollifier_nonneg {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (t : ℝ) :
    0 ≤ smoothMollifier hη0 hη1 t :=
  (smoothMollifierBump hη0 hη1).nonneg

lemma smoothMollifier_le_one {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (t : ℝ) :
    smoothMollifier hη0 hη1 t ≤ 1 :=
  (smoothMollifierBump hη0 hη1).le_one

lemma smoothMollifier_support_subset_Ioo {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    Function.support (smoothMollifier hη0 hη1) ⊆ Set.Ioo (η / 2) (1 - η / 2) := by
  intro t ht
  change t ∈ Function.support (smoothMollifierBump hη0 hη1) at ht
  rw [(smoothMollifierBump hη0 hη1).support_eq, Metric.mem_ball, Real.dist_eq] at ht
  dsimp only [smoothMollifierBump] at ht
  rw [abs_lt] at ht
  exact ⟨by linarith, by linarith⟩

lemma smoothMollifier_support_subset {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    Function.support (smoothMollifier hη0 hη1) ⊆ Set.Icc (η / 2) (1 - η / 2) :=
  (smoothMollifier_support_subset_Ioo hη0 hη1).trans Set.Ioo_subset_Icc_self

lemma smoothMollifier_tsupport_subset {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    tsupport (smoothMollifier hη0 hη1) ⊆ Set.Icc (η / 2) (1 - η / 2) :=
  closure_minimal (smoothMollifier_support_subset hη0 hη1) isClosed_Icc

lemma smoothMollifier_hasCompactSupport {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    HasCompactSupport (smoothMollifier hη0 hη1) :=
  (smoothMollifierBump hη0 hη1).hasCompactSupport

lemma smoothMollifier_eq_one_on {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {t : ℝ} (ht : t ∈ Set.Icc η (1 - η)) :
    smoothMollifier hη0 hη1 t = 1 := by
  apply (smoothMollifierBump hη0 hη1).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  dsimp only [smoothMollifierBump]
  rw [abs_le]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma smoothMollifier_eq_zero_of_not_mem_Ioo {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {t : ℝ} (ht : t ∉ Set.Ioo (η / 2) (1 - η / 2)) :
    smoothMollifier hη0 hη1 t = 0 := by
  by_contra hne
  exact ht (smoothMollifier_support_subset_Ioo hη0 hη1 hne)

lemma smoothMollifier_integral_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    1 - 2 * η ≤ ∫ t in (0 : ℝ)..1, smoothMollifier hη0 hη1 t ∧
      ∫ t in (0 : ℝ)..1, smoothMollifier hη0 hη1 t ≤ 1 := by
  let w := smoothMollifier hη0 hη1
  have hcont : Continuous w := smoothMollifier_continuous hη0 hη1
  have hint : ∀ a b : ℝ, IntervalIntegrable w volume a b := fun a b =>
    hcont.intervalIntegrable a b
  constructor
  · have hsplit1 :
        (∫ t in (0 : ℝ)..η, w t) + (∫ t in η..(1 - η), w t) = ∫ t in (0 : ℝ)..(1 - η), w t :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 η) (hint η (1 - η))
    have hsplit2 :
        (∫ t in (0 : ℝ)..(1 - η), w t) + (∫ t in (1 - η)..1, w t) = ∫ t in (0 : ℝ)..1, w t :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - η)) (hint (1 - η) 1)
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..η, w t :=
      intervalIntegral.integral_nonneg (le_of_lt hη0) fun t _ => smoothMollifier_nonneg hη0 hη1 t
    have hnn3 : 0 ≤ ∫ t in (1 - η)..1, w t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => smoothMollifier_nonneg hη0 hη1 t
    have hmid : ∫ t in η..(1 - η), w t = 1 - 2 * η := by
      have hcongr : ∫ t in η..(1 - η), w t = ∫ _t in η..(1 - η), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith : η ≤ 1 - η)] at ht
        exact smoothMollifier_eq_one_on hη0 hη1 ht
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    linarith
  · have hle : ∫ t in (0 : ℝ)..1, w t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hint 0 1) intervalIntegrable_const
        fun t _ => smoothMollifier_le_one hη0 hη1 t
    simpa [intervalIntegral.integral_const] using hle

/-- Unified existence of a `C^∞` mollifier on `(0, 1)` for `0 < η ≤ 1 / 10`. -/
theorem exists_smooth_mollifier {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∃ w : ℝ → ℝ,
      ContDiff ℝ ∞ w ∧
      Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
      (∀ t ∈ Set.Icc η (1 - η), w t = 1) ∧
      1 - 2 * η ≤ ∫ t in (0 : ℝ)..1, w t ∧
      ∫ t in (0 : ℝ)..1, w t ≤ 1 :=
  ⟨smoothMollifier hη0 hη1,
    smoothMollifier_contDiff hη0 hη1,
    smoothMollifier_support_subset hη0 hη1,
    fun t => ⟨smoothMollifier_nonneg hη0 hη1 t, smoothMollifier_le_one hη0 hη1 t⟩,
    fun _ ht => smoothMollifier_eq_one_on hη0 hη1 ht,
    smoothMollifier_integral_bounds hη0 hη1⟩

/-- Existence of a `C^∞` lower mollifier `w_η⁻` on `(0, 1)`. -/
theorem exists_lower_mollifier {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∃ w : ℝ → ℝ,
      ContDiff ℝ ∞ w ∧
      Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
      (∀ t ∈ Set.Icc η (1 - η), w t = 1) ∧
      1 - 2 * η ≤ ∫ t in (0 : ℝ)..1, w t ∧
      ∫ t in (0 : ℝ)..1, w t ≤ 1 :=
  exists_smooth_mollifier hη0 hη1

/-- Existence of a `C^∞` upper mollifier `w_η⁺` on `(0, 1)` (the same interior bump simultaneously
gives the upper squeezing bound `R_sharp ≤ R_smooth + E_tail`). -/
theorem exists_upper_mollifier {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∃ w : ℝ → ℝ,
      ContDiff ℝ ∞ w ∧
      Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) ∧
      (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
      (∀ t ∈ Set.Icc η (1 - η), w t = 1) ∧
      1 - 2 * η ≤ ∫ t in (0 : ℝ)..1, w t ∧
      ∫ t in (0 : ℝ)..1, w t ≤ 1 :=
  exists_smooth_mollifier hη0 hη1

/-- Deterministic smooth-to-sharp squeezing inequality for any finite set `S : Finset ℕ`:
`∑_{p ∈ S} w(p / N) ≤ |S| ≤ ∑_{p ∈ S} w(p / N) + |{p ∈ S : p < η N ∨ (1 - η) N < p}|`. -/
lemma smooth_sum_squeeze_card {N : ℕ} (hN : 0 < N) {η : ℝ} {w : ℝ → ℝ}
    (hw_bounds : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hw_one : ∀ t ∈ Set.Icc η (1 - η), w t = 1)
    (S : Finset ℕ) :
    ∑ p ∈ S, w ((p : ℝ) / (N : ℝ)) ≤ (S.card : ℝ) ∧
    (S.card : ℝ) ≤ (∑ p ∈ S, w ((p : ℝ) / (N : ℝ))) +
      ((S.filter (fun p : ℕ => (p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ))).card : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · calc ∑ p ∈ S, w ((p : ℝ) / (N : ℝ))
        ≤ ∑ _p ∈ S, (1 : ℝ) := Finset.sum_le_sum fun p _ => (hw_bounds _).2
      _ = (S.card : ℝ) := by simp
  · have htail_eq :
        ((S.filter (fun p : ℕ => (p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ))).card : ℝ) =
          ∑ p ∈ S, if ((p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)) then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [htail_eq, ← Finset.sum_add_distrib]
    calc (S.card : ℝ) = ∑ _p ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ S, (w ((p : ℝ) / (N : ℝ)) +
            if ((p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with htail
          · linarith [(hw_bounds ((p : ℝ) / (N : ℝ))).1]
          · push Not at htail
            have hmem : (p : ℝ) / (N : ℝ) ∈ Set.Icc η (1 - η) :=
              ⟨(le_div_iff₀ hN_pos).mpr htail.1, (div_le_iff₀ hN_pos).mpr htail.2⟩
            rw [hw_one _ hmem, add_zero]

end SmoothMollifiers

/-! ### Section 2: Smooth-to-Sharp Squeezing Theorem -/

section SmoothToSharp

/-- Core smooth-to-sharp squeezing theorem parameterized directly by the integral weight `I ∈ [1 - 2η, 1]`. -/
theorem smooth_to_sharp_tendsto_of_integral {ι : Type*} {F : Filter ι}
    {R_sharp M : ι → ℝ} {L₀ C_tail : ℝ}
    (hM_pos : ∀ᶠ N in F, 0 < M N)
    (hC_nn : 0 ≤ C_tail)
    (happrox : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 →
      ∃ (I : ℝ) (R_smooth E_tail : ι → ℝ),
        (1 - 2 * η ≤ I ∧ I ≤ 1) ∧
        (∀ᶠ N in F, R_smooth N ≤ R_sharp N ∧ R_sharp N ≤ R_smooth N + E_tail N) ∧
        Tendsto (fun N => R_smooth N / M N) F (𝓝 (L₀ * I)) ∧
        (∀ᶠ N in F, E_tail N / M N ≤ C_tail * η)) :
    Tendsto (fun N => R_sharp N / M N) F (𝓝 L₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D : ℝ := |L₀| + C_tail + 1
  have hD_pos : 0 < D := by
    dsimp only [D]
    linarith [abs_nonneg L₀]
  let η : ℝ := min (1 / 10) (ε / (4 * D))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η ≤ 1 / 10 := min_le_left _ _
  have hη_eps : η ≤ ε / (4 * D) := min_le_right _ _
  have h4Dη : 4 * D * η ≤ ε := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 4 * D by positivity)).mp hη_eps
    linarith
  obtain ⟨I, R_smooth, E_tail, ⟨hI_lb, hI_ub⟩, hsqueeze, htend, htail⟩ := happrox η hη0 hη1
  have hclose : ∀ᶠ N in F, |R_smooth N / M N - L₀ * I| < ε / 4 := by
    have h := (Metric.tendsto_nhds.mp htend) (ε / 4) (by linarith)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  have hI_diff : |I - 1| ≤ 2 * η := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hLI_diff : |L₀ * I - L₀| ≤ 2 * |L₀| * η := by
    calc |L₀ * I - L₀| = |L₀ * (I - 1)| := by ring_nf
      _ = |L₀| * |I - 1| := abs_mul L₀ (I - 1)
      _ ≤ |L₀| * (2 * η) := mul_le_mul_of_nonneg_left hI_diff (abs_nonneg L₀)
      _ = 2 * |L₀| * η := by ring
  filter_upwards [hM_pos, hsqueeze, hclose, htail] with N hMN ⟨hlo, hhi⟩ hcl htl
  rw [Real.dist_eq, abs_lt]
  have hlo' : R_smooth N / M N ≤ R_sharp N / M N :=
    div_le_div_of_nonneg_right hlo (le_of_lt hMN)
  have hhi' : R_sharp N / M N ≤ R_smooth N / M N + E_tail N / M N := by
    have h1 := div_le_div_of_nonneg_right hhi (le_of_lt hMN)
    rwa [add_div] at h1
  have hcl' : -(ε / 4) < R_smooth N / M N - L₀ * I ∧ R_smooth N / M N - L₀ * I < ε / 4 :=
    abs_lt.mp hcl
  have hLI' : -(2 * |L₀| * η) ≤ L₀ * I - L₀ ∧ L₀ * I - L₀ ≤ 2 * |L₀| * η :=
    abs_le.mp hLI_diff
  have hbound_eta : (2 * |L₀| + C_tail) * η < 3 * ε / 4 := by
    have h1 : 2 * |L₀| + C_tail < 2 * D := by
      dsimp only [D]
      linarith [abs_nonneg L₀]
    have h2 : (2 * |L₀| + C_tail) * η < 2 * D * η := mul_lt_mul_of_pos_right h1 hη0
    linarith
  have hbound_L : 2 * |L₀| * η < 3 * ε / 4 := by
    have h1 : 0 ≤ C_tail * η := mul_nonneg hC_nn (le_of_lt hη0)
    linarith
  constructor <;> linarith

/-- **Smooth-to-Sharp Squeezing Theorem**:
If for every `η ∈ (0, 1/10]` there exist a mollifier `w` with `1 - 2 η ≤ ∫_0^1 w ≤ 1` and
sequences `R_smooth`, `E_tail` squeezing `R_sharp` with `R_smooth / M → L₀ * ∫_0^1 w` and
`E_tail / M ≤ C_tail * η` eventually, then `R_sharp / M → L₀`. -/
theorem smooth_to_sharp_tendsto {ι : Type*} {F : Filter ι}
    {R_sharp M : ι → ℝ} {L₀ C_tail : ℝ}
    (hM_pos : ∀ᶠ N in F, 0 < M N)
    (hC_nn : 0 ≤ C_tail)
    (happrox : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 →
      ∃ (w : ℝ → ℝ) (R_smooth E_tail : ι → ℝ),
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
        (∀ t ∈ Set.Icc η (1 - η), w t = 1) ∧
        Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) ∧
        (1 - 2 * η ≤ ∫ t in (0 : ℝ)..1, w t ∧ ∫ t in (0 : ℝ)..1, w t ≤ 1) ∧
        (∀ᶠ N in F, R_smooth N ≤ R_sharp N ∧ R_sharp N ≤ R_smooth N + E_tail N) ∧
        Tendsto (fun N => R_smooth N / M N) F (𝓝 (L₀ * ∫ t in (0 : ℝ)..1, w t)) ∧
        (∀ᶠ N in F, E_tail N / M N ≤ C_tail * η)) :
    Tendsto (fun N => R_sharp N / M N) F (𝓝 L₀) := by
  refine smooth_to_sharp_tendsto_of_integral hM_pos hC_nn fun η hη0 hη1 => ?_
  obtain ⟨w, R_smooth, E_tail, _, _, _, hI, hsqueeze, htend, htail⟩ := happrox η hη0 hη1
  exact ⟨∫ t in (0 : ℝ)..1, w t, R_smooth, E_tail, hI, hsqueeze, htend, htail⟩

/-- Ergonomic wrapper of `smooth_to_sharp_tendsto`: when the smooth asymptotic holds for EVERY
`C^∞` mollifier `w` supported in `[η/2, 1-η/2]` with `0 ≤ w ≤ 1` and `w = 1` on `[η, 1-η]`,
this automatically instantiates `exists_smooth_mollifier` and concludes `R_sharp / M → L₀`. -/
theorem smooth_to_sharp_tendsto_of_forall_mollifier {ι : Type*} {F : Filter ι}
    {R_sharp M : ι → ℝ} {L₀ C_tail : ℝ}
    (hM_pos : ∀ᶠ N in F, 0 < M N)
    (hC_nn : 0 ≤ C_tail)
    (happrox : ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      ∀ (w : ℝ → ℝ),
        ContDiff ℝ ∞ w →
        Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) →
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
        (∀ t ∈ Set.Icc η (1 - η), w t = 1) →
        ∃ (R_smooth E_tail : ι → ℝ),
          (∀ᶠ N in F, R_smooth N ≤ R_sharp N ∧ R_sharp N ≤ R_smooth N + E_tail N) ∧
          Tendsto (fun N => R_smooth N / M N) F (𝓝 (L₀ * ∫ t in (0 : ℝ)..1, w t)) ∧
          (∀ᶠ N in F, E_tail N / M N ≤ C_tail * η)) :
    Tendsto (fun N => R_sharp N / M N) F (𝓝 L₀) := by
  refine smooth_to_sharp_tendsto hM_pos hC_nn fun η hη0 hη1 => ?_
  obtain ⟨w, hw_smooth, hw_supp, hw_bounds, hw_one, hw_int⟩ := exists_smooth_mollifier hη0 hη1
  obtain ⟨R_smooth, E_tail, hsqueeze, htend, htail⟩ :=
    happrox η hη0 hη1 w hw_smooth hw_supp hw_bounds hw_one
  exact ⟨w, R_smooth, E_tail, hw_bounds, hw_one, hw_supp, hw_int, hsqueeze, htend, htail⟩

end SmoothToSharp

/-! ### Section 3: 2D Selberg Endpoint Tail Bound -/

section EndpointTailSelberg

/-- Endpoint tail set of band-restricted representations with `p < η N` or `(1 - η) N < p`. -/
noncomputable def endpointTailSet {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ : ℕ) (η : ℝ) : Finset ℕ :=
  (Finset.range N).filter (fun p =>
    bandPred cfg N q₁ a₀ p ∧ ((p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)))

/-- Explicit constant `C_tail = 2^(k + 22) / C₂` for the 2D Selberg endpoint tail bound. -/
noncomputable def endpointTailConst (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 22) / twinPrimeConst

lemma endpointTailConst_pos (k : ℕ) : 0 < endpointTailConst k :=
  div_pos (by positivity) twinPrimeConst_pos

lemma twinPrimeConst_le_one : twinPrimeConst ≤ 1 := by
  unfold twinPrimeConst
  have hlog : Summable (fun p : ℕ => Real.log (twinPrimeFactor p)) := by
    have h1 := Real.summable_log_one_add_of_summable summable_twinPrimeFactor_sub_one
    simpa [add_sub_cancel] using h1
  rw [← Real.rexp_tsum_eq_tprod twinPrimeFactor_pos hlog]
  rw [Real.exp_le_one_iff]
  refine tsum_nonpos fun p => ?_
  have hle1 : twinPrimeFactor p ≤ 1 := by
    unfold twinPrimeFactor
    split_ifs
    · have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    · exact le_rfl
  exact Real.log_nonpos (le_of_lt (twinPrimeFactor_pos p)) hle1

lemma two_mul_twinPrimeConst_le_singularSeriesMod_of_even {N q₁ : ℕ} (hN : Even N) :
    2 * twinPrimeConst ≤ singularSeriesMod N q₁ := by
  unfold singularSeriesMod
  have hprod : (1 : ℝ) ≤
      ∏ p ∈ q₁.primeFactors.filter (fun p => ¬ p ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h1 : (1 : ℝ) = ∏ _p ∈ q₁.primeFactors.filter (fun p => ¬ p ∣ N), (1 : ℝ) := by simp
    rw [h1]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun p hp => ?_
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have hp2 : p ≠ 2 := fun h => hp.2 (h ▸ even_iff_two_dvd.mp hN)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := hp.1.1.two_le
      exact_mod_cast (show 3 ≤ p by omega)
    rw [one_le_div (by linarith)]
    linarith
  have hS_pos : 0 < singularSeries N := singularSeries_pos N
  have hS_le : singularSeries N ≤ singularSeries N *
      ∏ p ∈ q₁.primeFactors.filter (fun p => ¬ p ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    nlinarith
  exact le_trans (two_mul_twinPrimeConst_le_singularSeries N) hS_le

/-- Unconditional upper bound comparing the reciprocal sum over `activeProducts` to the product
of reciprocal sums over the individual prime windows. -/
lemma sum_activeProducts_inv_le {k : ℕ} (cfg : WindowConfig k) (N : ℕ) :
    ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) ≤
      ∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) := by
  let P := Fintype.piFinset (fun i : Fin k => cfg.primeWindow N i)
  let g : (Fin k → ℕ) → ℕ := fun r => ∏ i : Fin k, r i
  rw [Finset.prod_univ_sum]
  have hterm : ∀ r ∈ P, ∏ i : Fin k, (1 : ℝ) / (r i : ℝ) = (1 : ℝ) / (g r : ℝ) := by
    intro r _
    simp only [g, Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ r ∈ P, g r ∈ P.image g := fun r hr => Finset.mem_image_of_mem g hr
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  change ∑ a ∈ P.image g, (1 : ℝ) / (a : ℝ) ≤ _
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨r₀, hr₀P, hr₀g⟩ := Finset.mem_image.mp ha
  have hne : (P.filter (fun r => g r = a)).Nonempty :=
    ⟨r₀, Finset.mem_filter.mpr ⟨hr₀P, hr₀g⟩⟩
  have hcard1 : (1 : ℝ) ≤ ((P.filter (fun r => g r = a)).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hne
  have hconst : ∑ r ∈ P.filter (fun r => g r = a), (1 : ℝ) / (g r : ℝ) =
      ((P.filter (fun r => g r = a)).card : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
    have h1 : ∑ r ∈ P.filter (fun r => g r = a), (1 : ℝ) / (g r : ℝ) =
        ∑ _r ∈ P.filter (fun r => g r = a), (1 : ℝ) / (a : ℝ) :=
      Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / (a : ℝ) := by positivity
  nlinarith

/-- Exact equality between the reciprocal sum over `activeProducts` and the product of reciprocal
sums over prime windows once windows are separated. -/
lemma sum_activeProducts_inv_eq_of_separated {k : ℕ} {cfg : WindowConfig k} {N : ℕ}
    (hsep : cfg.WindowsSeparated N) :
    ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) =
      ∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) := by
  let P := Fintype.piFinset (fun i : Fin k => cfg.primeWindow N i)
  unfold WindowConfig.activeProducts
  rw [Finset.prod_univ_sum]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hr₁ hr₂
    exact WindowConfig.activeProducts_unique_factorization hsep hr₁ hr₂ heq

/-- Helper: every window scale `λ_i(N)` tends to `+∞` as `N → ∞`. -/
private lemma tendsto_lam_atTop {k : ℕ} (cfg : WindowConfig k) (i : Fin k) :
    Tendsto (fun N : ℕ => cfg.lam N i) atTop atTop := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (cfg.α i)) atTop atTop :=
    (tendsto_rpow_atTop (cfg.hα_pos i)).comp hlog_top
  unfold WindowConfig.lam
  cases hcfg : cfg.isConfigA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hr_pos : 0 < cfg.r_sep ^ (i : ℕ) :=
      pow_pos (by linarith [cfg.hc i, cfg.hr_sep i]) _
    exact Filter.Tendsto.const_mul_atTop hr_pos hrpow_top
  · simp only [↓reduceIte]
    exact hrpow_top

/-- Helper: for any `M : ℝ`, eventually `M < exp (λ_i(N))` simultaneously for all `i : Fin k`. -/
private lemma eventually_exp_lam_gt {k : ℕ} (cfg : WindowConfig k) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin k, M < Real.exp (cfg.lam N i) := by
  rw [Filter.eventually_all]
  intro i
  exact (Real.tendsto_exp_atTop.comp (tendsto_lam_atTop cfg i)).eventually
    (Filter.eventually_gt_atTop M)

/-- Helper: congruence `(a * ℓ) % q₁ = (N - a₀) % q₁` deduced from `a * ℓ + p = N`,
`p ≡ a₀ [MOD q₁]`, and `a₀ ≤ N`. -/
private lemma mul_mod_eq_sub_mod {N q₁ a₀ a ℓ p : ℕ}
    (ha₀ : a₀ ≤ N) (hsum : a * ℓ + p = N) (hmod : p ≡ a₀ [MOD q₁]) :
    (a * ℓ) % q₁ = (N - a₀) % q₁ := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have h1 : ((a * ℓ : ℕ) : ZMod q₁) + (p : ZMod q₁) = (N : ZMod q₁) := by
    rw [← Nat.cast_add, hsum]
  have h2 : ((N - a₀ : ℕ) : ZMod q₁) + (a₀ : ZMod q₁) = (N : ZMod q₁) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel ha₀]
  have hp : (p : ZMod q₁) = (a₀ : ZMod q₁) :=
    (ZMod.natCast_eq_natCast_iff' p a₀ q₁).mpr hmod
  rw [hp] at h1
  exact add_right_cancel (h1.trans h2.symm)

/-- Fiber of endpoint tail primes `p` associated to a fixed active product `a`. -/
private noncomputable def tailFiber (N q₁ a₀ : ℕ) (η : ℝ) (a : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p =>
    p.Prime ∧ p ≡ a₀ [MOD q₁] ∧
    ((p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)) ∧
    ∃ ℓ : ℕ, ℓ.Prime ∧ N - p = ℓ * a)

/-- Helper: 2D Selberg sieve step on an interval `(A, B]` of length `≤ c_len * (η * N / a)`. -/
private lemma sieve_interval_card_bound {k a N q₁ a₀ A B z : ℕ} {η c_len : ℝ}
    (hEven : Even N) (hN_pos : 0 < N) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hq₁ : 0 < q₁) (ha_pos : 0 < a) (hη0 : 0 < η) (hc_nn : 0 ≤ c_len)
    (haN : Nat.Coprime a N) (haq₁ : Nat.Coprime a q₁)
    (hA : 1 ≤ A) (hAB : A < B) (hz : 4 ≤ z)
    (hzB : (z : ℝ) ^ 2 ≤ ((B - A : ℕ) : ℝ) / (q₁ : ℝ))
    (ha_euler_le :
      ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ k)
    (hlen : ((B - A : ℕ) : ℝ) ≤ c_len * (η * (N : ℝ) / (a : ℝ)))
    (hlogz_sq : (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (z : ℝ)) ^ 2) :
    (((Finset.Ioc A B).filter (fun ℓ =>
        (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧
        z < ℓ ∧ z < N - a * ℓ)).card : ℝ) ≤
      (81152 * c_len * (2 : ℝ) ^ k / twinPrimeConst) * η *
        (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (a : ℝ)) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 := by
  have hsieve := twin_linear_sieve_upper_2d_singularSeriesMod (a₀ := a₀)
    hEven hN_pos hq₁ haN haq₁ hA hAB hz hzB
  have hC_pos : 0 < twinPrimeConst := twinPrimeConst_pos
  have hsing_nn : 0 ≤ singularSeriesMod N q₁ := le_of_lt (singularSeriesMod_pos_of_even hEven)
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hprod_nn : 0 ≤ ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      exact div_nonneg (by linarith) (by linarith)
  have hnum : (5072 / twinPrimeConst) * singularSeriesMod N q₁ *
        (∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) ≤
      (5072 / twinPrimeConst) * singularSeriesMod N q₁ * (2 : ℝ) ^ k *
        (c_len * (η * (N : ℝ) / (a : ℝ)) / (Nat.totient q₁ : ℝ)) := by
    have hC_nn : 0 ≤ (5072 / twinPrimeConst) * singularSeriesMod N q₁ := by positivity
    gcongr
  have hnum_nn : 0 ≤ (5072 / twinPrimeConst) * singularSeriesMod N q₁ * (2 : ℝ) ^ k *
      (c_len * (η * (N : ℝ) / (a : ℝ)) / (Nat.totient q₁ : ℝ)) := by positivity
  have hden_pos : 0 < (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  have h2 : (5072 / twinPrimeConst) * singularSeriesMod N q₁ *
        (∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 ≤
      (5072 / twinPrimeConst) * singularSeriesMod N q₁ * (2 : ℝ) ^ k *
        (c_len * (η * (N : ℝ) / (a : ℝ)) / (Nat.totient q₁ : ℝ)) /
        ((1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
    le_trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))
      (div_le_div_of_nonneg_left hnum_nn hden_pos hlogz_sq)
  refine le_trans (le_trans hsieve h2) (le_of_eq ?_)
  field_simp [hC_pos.ne', hphi_pos.ne', ha_posR.ne', hlogN_pos.ne']
  ring

/-- Helper: absorbs the small-prime count `2 * z_a` into `((2^k)/C₂) * η * (𝔖(N;q₁)/φ(q₁)) * (1/a) * N / (log N)^2`. -/
private lemma small_tail_absorb_bound {k a N q₁ z_a : ℕ} {η : ℝ}
    (hEven : Even N) (hN_pos : 0 < N) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hq₁ : 0 < q₁) (ha_pos : 0 < a) (hη0 : 0 < η)
    (ha_lt_N10 : (a : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ))
    (hz_le_N13 : (z_a : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    (hN15 : 16 * (q₁ : ℝ) / (η * twinPrimeConst) ≤ (N : ℝ) ^ (1 / 15 : ℝ)) :
    (2 : ℝ) * (z_a : ℝ) ≤
      ((2 : ℝ) ^ k / twinPrimeConst) * η *
        (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (a : ℝ)) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 := by
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have hC_pos : 0 < twinPrimeConst := twinPrimeConst_pos
  have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow hN_posR] at h1
    linarith
  have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ 16 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 2 ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
    calc (Real.log (N : ℝ)) ^ 2 ≤ (4 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := h1
      _ = 16 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = 16 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hN_posR.le]; norm_num
  have hLHS_mul : 2 * (z_a : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ 32 * (N : ℝ) ^ (5 / 6 : ℝ) := by
    calc 2 * (z_a : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) * (16 * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = 32 * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 32 * (N : ℝ) ^ (5 / 6 : ℝ) := by
          rw [← Real.rpow_add hN_posR]; norm_num
  have hN_split2 : (N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) =
      (N : ℝ) := by
    rw [← Real.rpow_add hN_posR, ← Real.rpow_add hN_posR]
    norm_num
  have h32q : 32 * (q₁ : ℝ) ≤ η * (2 * twinPrimeConst) * (N : ℝ) ^ (1 / 15 : ℝ) := by
    have hden_pos : 0 < η * twinPrimeConst := mul_pos hη0 hC_pos
    have h1 := (div_le_iff₀ hden_pos).mp hN15
    linarith
  have hphi_le : (Nat.totient q₁ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.totient_le q₁
  have hsing_ge := two_mul_twinPrimeConst_le_singularSeriesMod_of_even (q₁ := q₁) hEven
  have hden_pos : 0 < (Real.log (N : ℝ)) ^ 2 * (Nat.totient q₁ : ℝ) * (a : ℝ) := by positivity
  have hprod_le :
      2 * (z_a : ℝ) * ((Real.log (N : ℝ)) ^ 2 * (Nat.totient q₁ : ℝ) * (a : ℝ)) ≤
        η * singularSeriesMod N q₁ * (N : ℝ) := by
    calc 2 * (z_a : ℝ) * ((Real.log (N : ℝ)) ^ 2 * (Nat.totient q₁ : ℝ) * (a : ℝ))
        = (2 * (z_a : ℝ) * (Real.log (N : ℝ)) ^ 2) * ((Nat.totient q₁ : ℝ) * (a : ℝ)) := by ring
      _ ≤ (32 * (N : ℝ) ^ (5 / 6 : ℝ)) * ((q₁ : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
      _ = (32 * (q₁ : ℝ)) * ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ ≤ (η * (2 * twinPrimeConst) * (N : ℝ) ^ (1 / 15 : ℝ)) *
            ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
      _ = η * (2 * twinPrimeConst) *
            ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ = η * (2 * twinPrimeConst) * (N : ℝ) := by rw [hN_split2]
      _ ≤ η * singularSeriesMod N q₁ * (N : ℝ) := by gcongr
  have hcore : 2 * (z_a : ℝ) ≤
      η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (a : ℝ)) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hprod_le hden_pos.le
    rw [mul_div_cancel_right₀ _ hden_pos.ne'] at hdiv
    refine le_trans hdiv (le_of_eq ?_)
    field_simp [hphi_pos.ne', ha_posR.ne', hlogN_pos.ne']
  have hcoef_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k / twinPrimeConst := by
    rw [one_le_div hC_pos]
    exact le_trans twinPrimeConst_le_one (one_le_pow₀ (by norm_num))
  have hsing_nn : 0 ≤ singularSeriesMod N q₁ := le_of_lt (singularSeriesMod_pos_of_even hEven)
  have hRHS_nn : 0 ≤ η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
      ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
  calc (2 : ℝ) * (z_a : ℝ)
      ≤ 1 * (η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by simpa using hcore
    _ ≤ ((2 : ℝ) ^ k / twinPrimeConst) * (η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef_ge1 hRHS_nn
    _ = ((2 : ℝ) ^ k / twinPrimeConst) * η *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (a : ℝ)) * (N : ℝ) /
          (Real.log (N : ℝ)) ^ 2 := by ring

/-- Per-`a` 2D Selberg bound on the endpoint tail fiber `tailFiber N q₁ a₀ η a`. -/
private lemma tailFiber_card_le {k : ℕ} {cfg : WindowConfig k} {N q₁ a₀ a : ℕ} {η : ℝ}
    (hEven : Even N) (hN_ge : max (a₀ + 1) 16 ≤ N) (hq₁ : 0 < q₁)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hsep : cfg.WindowsSeparated N)
    (hscale : cfg.activeScaleUpper N < (N : ℝ) ^ (1 / 10 : ℝ))
    (hwin_gt : ∀ i : Fin k, max (4 : ℝ) (q₁ : ℝ) < Real.exp (cfg.lam N i))
    (hN10 : 16 * (q₁ : ℝ) / η ≤ (N : ℝ) ^ (1 / 10 : ℝ))
    (hN45 : (8 : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ))
    (hN15 : 16 * (q₁ : ℝ) / (η * twinPrimeConst) ≤ (N : ℝ) ^ (1 / 15 : ℝ))
    (ha : a ∈ cfg.activeProducts N) :
    ((tailFiber N q₁ a₀ η a).card : ℝ) ≤
      endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
        ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hN_pos : 0 < N := by omega
  have ha₀_le : a₀ ≤ N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hq₁_posR : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₁_ge1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have h1mη : 0 ≤ 1 - η := by linarith
  -- Unpack `a = ∏ i, r i` with `r i ∈ primeWindow N i`.
  obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
  set a := ∏ i : Fin k, r i
  have ha_pos : 0 < a :=
    Finset.prod_pos fun i _ => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.pos
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
  have haN : Nat.Coprime a N := WindowConfig.activeProduct_coprime_N ha
  have haq₁ : Nat.Coprime a q₁ := by
    refine Nat.coprime_prod_left_iff.mpr fun i _ => ?_
    have hri := (WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)
    have hgt : (q₁ : ℝ) < (r i : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_max_right _ _) (hwin_gt i)) hri.2.1
    have hgt_nat : q₁ < r i := by exact_mod_cast hgt
    refine hri.1.coprime_iff_not_dvd.mpr fun hdvd => ?_
    exact absurd (Nat.le_of_dvd hq₁ hdvd) (not_le_of_gt hgt_nat)
  have ha_pf_card : a.primeFactors.card = k := by
    have hinj := WindowConfig.primeWindow_inj_of_separated hsep hr
    have hprime : ∀ i, (r i).Prime := fun i => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1
    exact (WindowConfig.prod_distinct_primes_props hprime hinj).2.2.2.1
  have ha_euler_le :
      ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ k := by
    have h1 : ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        ∏ _p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁), (2 : ℝ) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
        exact div_nonneg (by linarith) (by linarith)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
        rw [div_le_iff₀ (by linarith)]
        linarith
    rw [Finset.prod_const] at h1
    refine le_trans h1 ?_
    have hcard_le : (a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁)).card ≤ k := by
      rw [← ha_pf_card]
      exact Finset.card_filter_le _ _
    exact pow_le_pow_right₀ (by norm_num) hcard_le
  have ha_lt_N10 : (a : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) :=
    lt_of_le_of_lt (WindowConfig.activeProduct_le_scaleUpper ha) hscale
  -- Define scale parameters `X_a`, `T_a`, and Selberg threshold `z_a`.
  set X_a : ℝ := η * (N : ℝ) / (a : ℝ)
  set T_a : ℝ := X_a / (2 * (q₁ : ℝ))
  set z_a : ℕ := ⌊T_a ^ (1 / 3 : ℝ)⌋₊
  have hX_pos : 0 < X_a := by positivity
  have hT_pos : 0 < T_a := by positivity
  have hT_eq : T_a = η * (N : ℝ) / (2 * (q₁ : ℝ) * (a : ℝ)) := by
    dsimp only [T_a, X_a]; ring
  -- Lower bound `8 * N^(4/5) ≤ T_a`.
  have hT_ge : 8 * (N : ℝ) ^ (4 / 5 : ℝ) ≤ T_a := by
    rw [hT_eq, le_div_iff₀ (by positivity)]
    have hN_split : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) =
        (N : ℝ) := by
      rw [← Real.rpow_add hN_posR, ← Real.rpow_add hN_posR]
      norm_num
    have hq_eta : 16 * (q₁ : ℝ) ≤ η * (N : ℝ) ^ (1 / 10 : ℝ) := by
      have := (div_le_iff₀ hη0).mp hN10
      linarith
    calc 8 * (N : ℝ) ^ (4 / 5 : ℝ) * (2 * (q₁ : ℝ) * (a : ℝ))
        = (N : ℝ) ^ (4 / 5 : ℝ) * (16 * (q₁ : ℝ)) * (a : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) * (η * (N : ℝ) ^ (1 / 10 : ℝ)) * (N : ℝ) ^ (1 / 10 : ℝ) := by
          gcongr
      _ = η * ((N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
      _ = η * (N : ℝ) := by rw [hN_split]
  have hT_ge64 : (64 : ℝ) ≤ T_a := by linarith
  have hX_ge4 : (4 : ℝ) ≤ X_a := by
    have hXT : X_a = 2 * (q₁ : ℝ) * T_a := by
      dsimp only [T_a]; field_simp [hq₁_posR.ne']
    nlinarith
  -- Prove `4 ≤ z_a`, `(z_a : ℝ) ^ 2 ≤ T_a`, and `(z_a : ℝ) ≤ N^(1/3)`.
  have hz_ge4 : 4 ≤ z_a := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat]
    have h4 : (4 : ℝ) = (64 : ℝ) ^ (1 / 3 : ℝ) := by
      have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h64, one_div, Real.rpow_rpow_inv (x := (4 : ℝ)) (y := (3 : ℝ)) (by norm_num) (by norm_num)]
    rw [h4]
    exact Real.rpow_le_rpow (by norm_num) hT_ge64 (by norm_num)
  have hz_sq_le_T : (z_a : ℝ) ^ 2 ≤ T_a := by
    have h1 : (z_a : ℝ) ≤ T_a ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    calc (z_a : ℝ) ^ 2 ≤ (T_a ^ (1 / 3 : ℝ)) ^ 2 := by gcongr
      _ = (T_a ^ (1 / 3 : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = T_a ^ ((1 / 3 : ℝ) * 2) := (Real.rpow_mul hT_pos.le _ _).symm
      _ ≤ T_a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = T_a := Real.rpow_one T_a
  have hz_le_N13 : (z_a : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hT_le_N : T_a ≤ (N : ℝ) := by
      rw [hT_eq, div_le_iff₀ (by positivity)]
      have h2qa : (1 : ℝ) ≤ 2 * (q₁ : ℝ) * (a : ℝ) := by nlinarith
      nlinarith
    exact le_trans (Nat.floor_le (by positivity))
      (Real.rpow_le_rpow hT_pos.le hT_le_N (by norm_num))
  -- Prove `(1 / 4) * log N ≤ log z_a`.
  have hlogz_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (z_a : ℝ) := by
    have hcube : (2 * (N : ℝ) ^ (4 / 15 : ℝ)) ^ (3 : ℝ) ≤ T_a := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_posR.le]
      norm_num
      exact hT_ge
    have hrpow_ge : 2 * (N : ℝ) ^ (4 / 15 : ℝ) ≤ T_a ^ (1 / 3 : ℝ) := by
      have hinv : ((2 * (N : ℝ) ^ (4 / 15 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) =
          2 * (N : ℝ) ^ (4 / 15 : ℝ) := by
        rw [one_div]
        exact Real.rpow_rpow_inv (x := 2 * (N : ℝ) ^ (4 / 15 : ℝ)) (y := (3 : ℝ))
          (by positivity) (by norm_num)
      calc 2 * (N : ℝ) ^ (4 / 15 : ℝ)
          = ((2 * (N : ℝ) ^ (4 / 15 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := hinv.symm
        _ ≤ T_a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    have hN415_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (4 / 15 : ℝ) := Real.one_le_rpow hN_ge1 (by norm_num)
    have hz_gt : (N : ℝ) ^ (4 / 15 : ℝ) < (z_a : ℝ) := by
      have hfl := Nat.lt_floor_add_one (T_a ^ (1 / 3 : ℝ))
      change T_a ^ (1 / 3 : ℝ) < (z_a : ℝ) + 1 at hfl
      linarith
    have hlog_le := Real.log_le_log (by positivity) (le_of_lt hz_gt)
    rw [Real.log_rpow hN_posR] at hlog_le
    linarith
  have hlogz_sq_ge : (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (z_a : ℝ)) ^ 2 := by
    have hsq := sq_le_sq'
      (by linarith [Real.log_pos (by exact_mod_cast (show 1 < z_a by omega) : (1 : ℝ) < (z_a : ℝ))])
      hlogz_ge
    linarith
  -- Define left and right `ℓ`-intervals.
  set A_R : ℕ := 1
  set B_R : ℕ := ⌊X_a⌋₊
  set A_L : ℕ := ⌊(1 - η) * (N : ℝ) / (a : ℝ)⌋₊
  set B_L : ℕ := ⌊(N : ℝ) / (a : ℝ)⌋₊
  -- Right interval bounds.
  have hBR_ge4 : 4 ≤ B_R := Nat.le_floor hX_ge4
  have hAR_lt_BR : A_R < B_R := by omega
  have hBR_sub_ge : X_a / 2 ≤ ((B_R - A_R : ℕ) : ℝ) := by
    have hcast : ((B_R - A_R : ℕ) : ℝ) = (B_R : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : A_R ≤ B_R)]; simp [A_R]
    have hfl : X_a < (B_R : ℝ) + 1 := Nat.lt_floor_add_one X_a
    linarith
  have hBR_sub_le : ((B_R - A_R : ℕ) : ℝ) ≤ 1 * X_a := by
    have h1 : ((B_R - A_R : ℕ) : ℝ) ≤ (B_R : ℝ) := by exact_mod_cast Nat.sub_le B_R A_R
    rw [one_mul]
    exact le_trans h1 (Nat.floor_le hX_pos.le)
  have hzB_R : (z_a : ℝ) ^ 2 ≤ ((B_R - A_R : ℕ) : ℝ) / (q₁ : ℝ) := by
    calc (z_a : ℝ) ^ 2 ≤ T_a := hz_sq_le_T
      _ = (X_a / 2) / (q₁ : ℝ) := by dsimp only [T_a]; ring
      _ ≤ ((B_R - A_R : ℕ) : ℝ) / (q₁ : ℝ) := div_le_div_of_nonneg_right hBR_sub_ge hq₁_posR.le
  -- Left interval bounds.
  have hAL_ge1 : 1 ≤ A_L := by
    refine Nat.le_floor ?_
    have h9 : 9 * X_a ≤ (1 - η) * (N : ℝ) / (a : ℝ) := by
      dsimp only [X_a]
      rw [show 9 * (η * (N : ℝ) / (a : ℝ)) = (9 * η) * (N : ℝ) / (a : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN_posR.le) ha_posR.le
    linarith
  have hAL_le_BL : A_L ≤ B_L := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (by nlinarith) ha_posR.le
  have hBL_sub_ge : X_a / 2 ≤ ((B_L - A_L : ℕ) : ℝ) := by
    have hcast : ((B_L - A_L : ℕ) : ℝ) = (B_L : ℝ) - (A_L : ℝ) := Nat.cast_sub hAL_le_BL
    have hB_fl : (N : ℝ) / (a : ℝ) < (B_L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hA_fl : (A_L : ℝ) ≤ (1 - η) * (N : ℝ) / (a : ℝ) := Nat.floor_le (by positivity)
    have hdiff : (N : ℝ) / (a : ℝ) - (1 - η) * (N : ℝ) / (a : ℝ) = X_a := by
      dsimp only [X_a]; ring
    linarith
  have hAL_lt_BL : A_L < B_L := by
    by_contra hnot
    have heq : B_L - A_L = 0 := by omega
    rw [heq, Nat.cast_zero] at hBL_sub_ge
    linarith
  have hBL_sub_le : ((B_L - A_L : ℕ) : ℝ) ≤ 2 * X_a := by
    have hcast : ((B_L - A_L : ℕ) : ℝ) = (B_L : ℝ) - (A_L : ℝ) := Nat.cast_sub hAL_le_BL
    have hB_fl : (B_L : ℝ) ≤ (N : ℝ) / (a : ℝ) := Nat.floor_le (by positivity)
    have hA_fl : (1 - η) * (N : ℝ) / (a : ℝ) < (A_L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiff : (N : ℝ) / (a : ℝ) - (1 - η) * (N : ℝ) / (a : ℝ) = X_a := by
      dsimp only [X_a]; ring
    linarith
  have hzB_L : (z_a : ℝ) ^ 2 ≤ ((B_L - A_L : ℕ) : ℝ) / (q₁ : ℝ) := by
    calc (z_a : ℝ) ^ 2 ≤ T_a := hz_sq_le_T
      _ = (X_a / 2) / (q₁ : ℝ) := by dsimp only [T_a]; ring
      _ ≤ ((B_L - A_L : ℕ) : ℝ) / (q₁ : ℝ) := div_le_div_of_nonneg_right hBL_sub_ge hq₁_posR.le
  -- Split `tailFiber N q₁ a₀ η a` into 4 pieces: small `p`, small `ℓ`, large left, large right.
  let F := tailFiber N q₁ a₀ η a
  let S_sp := F.filter (fun p => p ≤ z_a)
  let S_sℓ := F.filter (fun p => (N - p) / a ≤ z_a)
  let S_L := F.filter (fun p => z_a < p ∧ z_a < (N - p) / a ∧ (p : ℝ) < η * (N : ℝ))
  let S_R := F.filter (fun p => z_a < p ∧ z_a < (N - p) / a ∧ (1 - η) * (N : ℝ) < (p : ℝ))
  have hcover : F ⊆ ((S_sp ∪ S_sℓ) ∪ S_L) ∪ S_R := by
    intro p hp
    simp only [Finset.mem_union, S_sp, S_sℓ, S_L, S_R, Finset.mem_filter]
    by_cases h1 : p ≤ z_a
    · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
    · by_cases h2 : (N - p) / a ≤ z_a
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
      · have htail := (Finset.mem_filter.mp hp).2.2.2.1
        rcases htail with hlt | hgt
        · exact Or.inl (Or.inr ⟨hp, by omega, by omega, hlt⟩)
        · exact Or.inr ⟨hp, by omega, by omega, hgt⟩
  have hcard_split : (F.card : ℝ) ≤
      (S_sp.card : ℝ) + (S_sℓ.card : ℝ) + (S_L.card : ℝ) + (S_R.card : ℝ) := by
    have hnat : F.card ≤ S_sp.card + S_sℓ.card + S_L.card + S_R.card :=
      calc F.card ≤ (((S_sp ∪ S_sℓ) ∪ S_L) ∪ S_R).card := Finset.card_le_card hcover
        _ ≤ ((S_sp ∪ S_sℓ) ∪ S_L).card + S_R.card := Finset.card_union_le _ _
        _ ≤ (S_sp ∪ S_sℓ).card + S_L.card + S_R.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ S_sp.card + S_sℓ.card + S_L.card + S_R.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    exact_mod_cast hnat
  -- Piece 1: `S_sp.card ≤ z_a`.
  have hS_sp : (S_sp.card : ℝ) ≤ (z_a : ℝ) := by
    have hsub : S_sp ⊆ Finset.Icc 1 z_a := by
      intro p hp
      simp only [S_sp, F, tailFiber, Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨hp.1.2.1.one_le, hp.2⟩
    have hle := Finset.card_le_card hsub
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle
  -- Piece 2: `S_sℓ.card ≤ z_a`.
  have hS_sℓ : (S_sℓ.card : ℝ) ≤ (z_a : ℝ) := by
    have hsub : S_sℓ ⊆ (Finset.Icc 1 z_a).image (fun ℓ => N - a * ℓ) := by
      intro p hp
      simp only [S_sℓ, F, tailFiber, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpN, _, _, _, ℓ, hℓ, hNp⟩, hdiv_le⟩ := hp
      have hdiv : (N - p) / a = ℓ := by rw [hNp, Nat.mul_div_cancel ℓ ha_pos]
      rw [hdiv] at hdiv_le
      refine Finset.mem_image.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ.one_le, hdiv_le⟩, ?_⟩
      have haℓ : a * ℓ = N - p := by rw [mul_comm, ← hNp]
      omega
    have hle : S_sℓ.card ≤ z_a :=
      calc S_sℓ.card ≤ ((Finset.Icc 1 z_a).image (fun ℓ => N - a * ℓ)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 z_a).card := Finset.card_image_le
        _ = z_a := by simp
    exact_mod_cast hle
  -- Injectivity of `p ↦ (N - p) / a` on `F`.
  have hinj_F : Set.InjOn (fun p => (N - p) / a) (F : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, F, tailFiber, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    obtain ⟨hp₁N, _, _, _, ℓ₁, _, hNp₁⟩ := hp₁
    obtain ⟨hp₂N, _, _, _, ℓ₂, _, hNp₂⟩ := hp₂
    dsimp only at heq
    rw [hNp₁, hNp₂, Nat.mul_div_cancel ℓ₁ ha_pos, Nat.mul_div_cancel ℓ₂ ha_pos] at heq
    have hmul : ℓ₁ * a = ℓ₂ * a := by rw [heq]
    omega
  -- Piece 3: Large left tail via `sieve_interval_card_bound`.
  let TargetL := (Finset.Ioc A_L B_L).filter (fun ℓ =>
    (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧ z_a < ℓ ∧ z_a < N - a * ℓ)
  have hS_L_le_T : (S_L.card : ℝ) ≤ (TargetL.card : ℝ) := by
    have hinj : Set.InjOn (fun p => (N - p) / a) (S_L : Set ℕ) :=
      hinj_F.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
    have hmap : S_L.image (fun p => (N - p) / a) ⊆ TargetL := by
      intro ℓ hℓ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℓ
      simp only [S_L, F, tailFiber, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpN, hp_prime, hp_mod, _, ℓ₀, hℓ₀, hNp⟩, hz_p, hz_div, hp_lt_eta⟩ := hp
      have hdiv : (N - p) / a = ℓ₀ := by rw [hNp, Nat.mul_div_cancel ℓ₀ ha_pos]
      rw [hdiv] at hz_div ⊢
      have haℓ : a * ℓ₀ = N - p := by rw [mul_comm, ← hNp]
      have hsum : a * ℓ₀ + p = N := by omega
      have hNsub : N - a * ℓ₀ = p := by omega
      have hmod' : (a * ℓ₀) % q₁ = (N - a₀) % q₁ := mul_mod_eq_sub_mod ha₀_le hsum hp_mod
      have hIoc : ℓ₀ ∈ Finset.Ioc A_L B_L := by
        rw [Finset.mem_Ioc]
        constructor
        · have h1 : (1 - η) * (N : ℝ) < (a : ℝ) * (ℓ₀ : ℝ) := by
            have hcast : (a : ℝ) * (ℓ₀ : ℝ) + (p : ℝ) = (N : ℝ) := by exact_mod_cast hsum
            linarith
          have h2 : (1 - η) * (N : ℝ) / (a : ℝ) < (ℓ₀ : ℝ) := (div_lt_iff₀ ha_posR).mpr (by linarith)
          have h3 : (A_L : ℝ) < (ℓ₀ : ℝ) := lt_of_le_of_lt (Nat.floor_le (by positivity)) h2
          exact_mod_cast h3
        · refine Nat.le_floor ?_
          rw [le_div_iff₀ ha_posR]
          have h1 : a * ℓ₀ ≤ N := by omega
          have h2 : (a : ℝ) * (ℓ₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
          linarith
      simp only [TargetL, Finset.mem_filter]
      exact ⟨hIoc, hmod', hℓ₀, hNsub.symm ▸ hp_prime, hz_div, hNsub.symm ▸ hz_p⟩
    have hnat : S_L.card ≤ TargetL.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hmap
    exact_mod_cast hnat
  have hS_L : (S_L.card : ℝ) ≤
      (162304 * (2 : ℝ) ^ k / twinPrimeConst) * η *
        (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (a : ℝ)) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 := by
    have hs := sieve_interval_card_bound (k := k) (a₀ := a₀) (c_len := 2)
      hEven hN_pos hlogN_pos hq₁ ha_pos hη0 (by norm_num) haN haq₁
      hAL_ge1 hAL_lt_BL hz_ge4 hzB_L ha_euler_le hBL_sub_le hlogz_sq_ge
    refine le_trans (le_trans hS_L_le_T hs) (le_of_eq ?_)
    ring
  -- Piece 4: Large right tail via `sieve_interval_card_bound`.
  let TargetR := (Finset.Ioc A_R B_R).filter (fun ℓ =>
    (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧ z_a < ℓ ∧ z_a < N - a * ℓ)
  have hS_R_le_T : (S_R.card : ℝ) ≤ (TargetR.card : ℝ) := by
    have hinj : Set.InjOn (fun p => (N - p) / a) (S_R : Set ℕ) :=
      hinj_F.mono (by intro p hp; exact (Finset.mem_filter.mp hp).1)
    have hmap : S_R.image (fun p => (N - p) / a) ⊆ TargetR := by
      intro ℓ hℓ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℓ
      simp only [S_R, F, tailFiber, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hpN, hp_prime, hp_mod, _, ℓ₀, hℓ₀, hNp⟩, hz_p, hz_div, hp_gt_eta⟩ := hp
      have hdiv : (N - p) / a = ℓ₀ := by rw [hNp, Nat.mul_div_cancel ℓ₀ ha_pos]
      rw [hdiv] at hz_div ⊢
      have haℓ : a * ℓ₀ = N - p := by rw [mul_comm, ← hNp]
      have hsum : a * ℓ₀ + p = N := by omega
      have hNsub : N - a * ℓ₀ = p := by omega
      have hmod' : (a * ℓ₀) % q₁ = (N - a₀) % q₁ := mul_mod_eq_sub_mod ha₀_le hsum hp_mod
      have hIoc : ℓ₀ ∈ Finset.Ioc A_R B_R := by
        rw [Finset.mem_Ioc]
        constructor
        · exact hℓ₀.one_lt
        · refine Nat.le_floor ?_
          dsimp only [X_a]
          rw [le_div_iff₀ ha_posR]
          have hcast : (a : ℝ) * (ℓ₀ : ℝ) + (p : ℝ) = (N : ℝ) := by exact_mod_cast hsum
          linarith
      simp only [TargetR, Finset.mem_filter]
      exact ⟨hIoc, hmod', hℓ₀, hNsub.symm ▸ hp_prime, hz_div, hNsub.symm ▸ hz_p⟩
    have hnat : S_R.card ≤ TargetR.card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hmap
    exact_mod_cast hnat
  have hS_R : (S_R.card : ℝ) ≤
      (81152 * (2 : ℝ) ^ k / twinPrimeConst) * η *
        (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * ((1 : ℝ) / (a : ℝ)) * (N : ℝ) /
        (Real.log (N : ℝ)) ^ 2 := by
    have hs := sieve_interval_card_bound (k := k) (a₀ := a₀) (c_len := 1)
      hEven hN_pos hlogN_pos hq₁ ha_pos hη0 (by norm_num) haN haq₁
      (le_refl A_R) hAR_lt_BR hz_ge4 hzB_R ha_euler_le hBR_sub_le hlogz_sq_ge
    refine le_trans (le_trans hS_R_le_T hs) (le_of_eq ?_)
    ring
  -- Piece 1 + Piece 2 via `small_tail_absorb_bound`.
  have hsmall := small_tail_absorb_bound (k := k)
    hEven hN_pos hlogN_pos hq₁ ha_pos hη0 ha_lt_N10 hz_le_N13 hN15
  -- Combine all four pieces and absorb into `endpointTailConst k = 2^(k+22) / C₂`.
  set B_a : ℝ := η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
    ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
  have hB_nn : 0 ≤ B_a := by
    have := singularSeriesMod_pos_of_even (N := N) (q₁ := q₁) hEven
    positivity
  have hsum_bound : (F.card : ℝ) ≤ (243457 * (2 : ℝ) ^ k / twinPrimeConst) * B_a := by
    have h1 : (S_sp.card : ℝ) + (S_sℓ.card : ℝ) ≤ ((2 : ℝ) ^ k / twinPrimeConst) * B_a := by
      have hsp_sl : (S_sp.card : ℝ) + (S_sℓ.card : ℝ) ≤ 2 * (z_a : ℝ) := by
        linarith only [hS_sp, hS_sℓ]
      exact le_trans hsp_sl (by convert hsmall using 1; dsimp only [B_a]; ring)
    have h2 : (S_L.card : ℝ) ≤ (162304 * (2 : ℝ) ^ k / twinPrimeConst) * B_a := by
      convert hS_L using 1; dsimp only [B_a]; ring
    have h3 : (S_R.card : ℝ) ≤ (81152 * (2 : ℝ) ^ k / twinPrimeConst) * B_a := by
      convert hS_R using 1; dsimp only [B_a]; ring
    have halg : ((2 : ℝ) ^ k / twinPrimeConst) * B_a +
          (162304 * (2 : ℝ) ^ k / twinPrimeConst) * B_a +
          (81152 * (2 : ℝ) ^ k / twinPrimeConst) * B_a =
        (243457 * (2 : ℝ) ^ k / twinPrimeConst) * B_a := by ring
    linarith only [hcard_split, h1, h2, h3, halg]
  have hconst_le : 243457 * (2 : ℝ) ^ k / twinPrimeConst ≤ endpointTailConst k := by
    unfold endpointTailConst
    rw [pow_add, mul_comm ((2 : ℝ) ^ k)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) k))
      (le_of_lt twinPrimeConst_pos)
  calc (F.card : ℝ) ≤ (243457 * (2 : ℝ) ^ k / twinPrimeConst) * B_a := hsum_bound
    _ ≤ endpointTailConst k * B_a := mul_le_mul_of_nonneg_right hconst_le hB_nn
    _ = endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        dsimp only [B_a]; ring

/-- **2D Selberg Endpoint Tail Bound (active-products form)**:
For any `WindowConfig k`, modulus `q₁ > 0`, residue `a₀`, and `0 < η ≤ 1 / 10`, eventually for all
large even `N`,
`|(endpointTailSet cfg N q₁ a₀ η)| ≤ endpointTailConst k * η * (𝔖(N; q₁) / φ(q₁)) * (∑_{a ∈ A(N)} 1/a) * N / (log N)^2`. -/
theorem endpoint_tails_selberg_bound_activeProducts {k : ℕ} (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁) (a₀ : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∀ᶠ N in evenAtTop,
      ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) ≤
        endpointTailConst k * η *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have heven : ∀ᶠ N in evenAtTop, Even N :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have lift : ∀ {P : ℕ → Prop}, (∀ᶠ N in atTop, P N) → ∀ᶠ N in evenAtTop, P N :=
    fun h => h.filter_mono inf_le_left
  have hN_ge : ∀ᶠ N in atTop, max (a₀ + 1) 16 ≤ N :=
    Filter.eventually_ge_atTop (max (a₀ + 1) 16)
  have hN10 : ∀ᶠ N : ℕ in atTop, 16 * (q₁ : ℝ) / η ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  have hN45 : ∀ᶠ N : ℕ in atTop, (8 : ℝ) ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  have hN15 : ∀ᶠ N : ℕ in atTop, 16 * (q₁ : ℝ) / (η * twinPrimeConst) ≤ (N : ℝ) ^ (1 / 15 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 15)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop _)
  filter_upwards [heven, lift hN_ge, lift (WindowConfig.eventually_windowsSeparated cfg),
    lift (WindowConfig.eventually_activeScaleUpper_lt_rpow cfg (δ := 1 / 10) (by norm_num)),
    lift (eventually_exp_lam_gt cfg (max (4 : ℝ) (q₁ : ℝ))),
    lift hN10, lift hN45, lift hN15] with
      N hEven hNge hsep hscale hwin h10 h45 h15
  -- Cover `endpointTailSet` by the union of `tailFiber` over `a ∈ cfg.activeProducts N`.
  have hcover : endpointTailSet cfg N q₁ a₀ η ⊆
      (cfg.activeProducts N).biUnion (fun a => tailFiber N q₁ a₀ η a) := by
    intro p hp
    simp only [endpointTailSet, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, ⟨hp_prime, _, hp_mod, ℓ, r, hℓ, hr, hNp⟩, htail⟩ := hp
    refine Finset.mem_biUnion.mpr ⟨∏ i, r i, (WindowConfig.mem_activeProducts_iff cfg N).mpr ⟨r, hr, rfl⟩, ?_⟩
    simp only [tailFiber, Finset.mem_filter, Finset.mem_range]
    exact ⟨hpN, hp_prime, hp_mod, htail, ℓ, hℓ, hNp⟩
  have hcard_union : ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) ≤
      ∑ a ∈ cfg.activeProducts N, ((tailFiber N q₁ a₀ η a).card : ℝ) := by
    have hnat : (endpointTailSet cfg N q₁ a₀ η).card ≤
        ∑ a ∈ cfg.activeProducts N, (tailFiber N q₁ a₀ η a).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    exact_mod_cast hnat
  calc ((endpointTailSet cfg N q₁ a₀ η).card : ℝ)
      ≤ ∑ a ∈ cfg.activeProducts N, ((tailFiber N q₁ a₀ η a).card : ℝ) := hcard_union
    _ ≤ ∑ a ∈ cfg.activeProducts N,
          endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
            ((1 : ℝ) / (a : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun a ha =>
          tailFiber_card_le hEven hNge hq₁ hη0 hη1 hsep hscale hwin h10 h45 h15 ha
    _ = endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]

/-- **2D Selberg Endpoint Tail Bound (product-of-windows form)**:
For any `WindowConfig k`, modulus `q₁ > 0`, residue `a₀`, and `0 < η ≤ 1 / 10`, eventually for all
large even `N`,
`|(endpointTailSet cfg N q₁ a₀ η)| ≤ endpointTailConst k * η * (𝔖(N; q₁) / φ(q₁)) * (∏_i ∑_{p ∈ P_i(N)} 1/p) * N / (log N)^2`. -/
theorem endpoint_tails_selberg_bound {k : ℕ} (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁) (a₀ : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ∀ᶠ N in evenAtTop,
      ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) ≤
        endpointTailConst k * η *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have heven : ∀ᶠ N in evenAtTop, Even N :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [heven, endpoint_tails_selberg_bound_activeProducts cfg hq₁ a₀ hη0 hη1] with
      N hEven hbound
  refine le_trans hbound ?_
  have hsing_nn : 0 ≤ singularSeriesMod N q₁ := le_of_lt (singularSeriesMod_pos_of_even hEven)
  have hC_nn : 0 ≤ endpointTailConst k := le_of_lt (endpointTailConst_pos k)
  have hsum_le := sum_activeProducts_inv_le cfg N
  gcongr

/-- Existential-constant formulation of `endpoint_tails_selberg_bound` making explicit that the
constant `C_tail > 0` depends only on `k` (independent of `η`, `N`, `q₁`, `a₀`, and `cfg`). -/
theorem exists_endpoint_tails_selberg_bound {k : ℕ} (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁) (a₀ : ℕ) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ {η : ℝ}, 0 < η → η ≤ 1 / 10 →
        ∀ᶠ N in evenAtTop,
          ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) ≤
            C_tail * η *
              (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
              (∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ)) *
              (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
  ⟨endpointTailConst k, endpointTailConst_pos k,
    fun hη0 hη1 => endpoint_tails_selberg_bound cfg hq₁ a₀ hη0 hη1⟩

end EndpointTailSelberg

end GoldbachE9
