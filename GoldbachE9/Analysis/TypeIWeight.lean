import GoldbachE9.Parameters
import GoldbachE9.Statement
import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Analysis.RankinSmooth
import GoldbachE9.Analysis.Sieve
import GoldbachE9.Analysis.QRHBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 5.2 Type I Evaluation: `W_{U,V,z}`, Type I Comparison Lemma, 1D Prime Sieve, and Eq. (5.7)

This module formalizes Section 5.2 of the `1 + E_9` manuscript using the convolution + Rankin
approach (`μ R_z = 1_{z-smooth} * μ`) for `W_{U,V,z}`:

1. **Pure Möbius & Truncated Vaughan Type I Weight `W_{U,V,z}`**:
   - `qrh_moebius_inv_sum_tendsto`, `qrh_moebius_log_inv_sum_tendsto`: conditional convergence
     `∑_{k=1}^∞ μ(k)/k = 0` and `∑_{k=1}^∞ μ(k) log(k)/k = -1` under `QRH σ₀`, with power-saving
     tail bounds `qrh_moebius_inv_tail_bound` and `qrh_moebius_log_inv_tail_bound`.
   - `qrh_rough_moebius_inv_sum_bound`, `qrh_rough_moebius_log_inv_sum_bound`: convolution + Rankin
     tail bounds for `∑_{d ≤ U} μ(d) R_z(d) / d` and `∑_{d ≤ U} μ(d) R_z(d) log(d) / d`.
   - `W_UVz`, `hasDerivAt_W_UVz`, `W_UVz_asymp`, `W_UVz_deriv_bound` (Eq. (5.5)).
2. **Type I Comparison Lemma & Sieved Reduction**:
   - `S_Gk`, `typeI_comparison_lemma`.
   - `T1_sum`, `T2_sum`, `typeI_to_sieved_sum` (Eq. (5.6)).
3. **Local Sieve Euler Factor, Harmonic Window Sum, 1D Prime Sieve, and Eq. (5.7)**:
   - `g_sieve`, `sieve_local_factor_ratio_eq_singularSeriesMod`, `twinPrimeTail_bound`.
   - `harmonic_window_prod_asymp`.
   - `typeI_main_asymptotic` (Eq. (5.7)).
-/

open scoped Classical Real Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Filter MeasureTheory Set Finset

namespace GoldbachE9

/-! ## Section 0: Shared Elementary & Asymptotic Helpers -/

section Helpers

/-- Elementary upper bound `ω(N) ≤ 2 * log N` for `N ≥ 2`. -/
lemma omega_le_two_mul_log {N : ℕ} (hN : 2 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hrad : radical N ≤ N := (radical_props (by omega : 0 < N)).2.1
  have h2pow : (2 : ℕ) ^ N.primeFactors.card ≤ radical N := by
    unfold radical
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hle : ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ) := by
    exact_mod_cast h2pow.trans hrad
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]

/-- Elementary bound `Real.log u ≤ (1 / α) * u ^ α` for `1 ≤ u` and `0 < α`. -/
lemma log_le_inv_mul_rpow {u α : ℝ} (hu : 1 ≤ u) (hα : 0 < α) :
    Real.log u ≤ (1 / α) * u ^ α := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : Real.log (u ^ α) ≤ u ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos α)
  rw [Real.log_rpow hu_pos] at h1
  have h2 : α * Real.log u ≤ u ^ α := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hα.le)
  have hcancel : (1 / α) * (α * Real.log u) = Real.log u := by field_simp [hα.ne']
  linarith

/-- Super-polynomial exponential decay: for `c > 0`, `α > 0`, and any `A : ℝ`, eventually
`exp (-c * (log N)^α) ≤ (log N)^(-A)`. -/
lemma eventually_exp_neg_rpow_le_log_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (-c * (Real.log (N : ℝ)) ^ α) ≤ (Real.log (N : ℝ)) ^ (-A) := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlittle := (isLittleO_log_rpow_atTop hα).comp_tendsto hlog_top
  have hratio : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ α)
      atTop (𝓝 0) := by
    have h1 := hlittle.tendsto_div_nhds_zero
    simpa [Function.comp_def] using h1
  have hbound_pos : 0 < c / (|A| + 1) := div_pos hc (by positivity)
  filter_upwards [hlog_top.eventually (eventually_gt_atTop 1),
      hratio.eventually (Iio_mem_nhds hbound_pos)] with N hlog1 hrat
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hrpow_pos : 0 < (Real.log (N : ℝ)) ^ α := Real.rpow_pos_of_pos hlog_pos α
  have hlog_log_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog1.le
  have h1 : Real.log (Real.log (N : ℝ)) ≤ (c / (|A| + 1)) * (Real.log (N : ℝ)) ^ α := by
    exact ((div_lt_iff₀ hrpow_pos).mp hrat).le
  have h2 : A * Real.log (Real.log (N : ℝ)) ≤ c * (Real.log (N : ℝ)) ^ α := by
    calc A * Real.log (Real.log (N : ℝ))
        ≤ (|A| + 1) * Real.log (Real.log (N : ℝ)) := by
          gcongr; linarith [le_abs_self A]
      _ ≤ (|A| + 1) * ((c / (|A| + 1)) * (Real.log (N : ℝ)) ^ α) := by gcongr
      _ = c * (Real.log (N : ℝ)) ^ α := by
          have hne : |A| + 1 ≠ 0 := by positivity
          field_simp [hne]
  conv_rhs => rw [Real.rpow_def_of_pos hlog_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Power decay beats any power of `log N`: for `c > 0` and any `A : ℝ`, eventually
`N ^ (-c) ≤ (log N) ^ (-A)`. -/
lemma eventually_rpow_neg_le_log_rpow {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-c) ≤ (Real.log (N : ℝ)) ^ (-A) := by
  have hexp := eventually_exp_neg_rpow_le_log_rpow hc zero_lt_one A
  filter_upwards [hexp, eventually_gt_atTop (1 : ℕ)] with N hN hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have heq : (N : ℝ) ^ (-c) = Real.exp (-c * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
    rw [Real.rpow_def_of_pos hN_pos, Real.rpow_one, mul_comm]
  rw [heq]
  exact hN

/-- `isRough z k ↔ Nat.Coprime k (primorial z)` for `1 ≤ k`. -/
lemma isRough_iff_coprime_primorial {z k : ℕ} (hk : 1 ≤ k) :
    isRough z k ↔ Nat.Coprime k (primorial z) := by
  constructor
  · intro hrough
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd k (primorial z)).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpP : p ∣ primorial z := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hgt : z < p := hrough.2 p hp hpk
    have hmem : p ∈ (primorial z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpP, (squarefree_primorial z).ne_zero⟩
    rw [primeFactors_primorial] at hmem
    have hle : p ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    omega
  · intro hcop
    refine ⟨by omega, fun p hp hpk => ?_⟩
    by_contra hnot
    push Not at hnot
    have hmem : p ∈ (primorial z).primeFactors := by
      rw [primeFactors_primorial]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hnot⟩, hp⟩
    have hpP : p ∣ primorial z := Nat.dvd_of_mem_primeFactors hmem
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpk hpP)

/-- Bernoulli / union lower bound for products `∏ (1 - a i)`: if `0 ≤ a i ≤ 1`, then
`1 - ∑ a i ≤ ∏ (1 - a i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have h1 := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - a x)
    nlinarith

/-- Elementary factorial lower bound: `(k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ)`. -/
lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
  exact hsingle.trans h1

/-- Telescoping perturbation bound for finite products: if `|x i - y i| ≤ ε` and `|x i|, |y i| ≤ M`
for all `i ∈ s`, then `|∏ x - ∏ y| ≤ s.card * M ^ (s.card - 1) * ε`. -/
lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hx : ∀ i ∈ s, |x i| ≤ M) (hy : ∀ i ∈ s, |y i| ≤ M)
    (hxy : ∀ i ∈ s, |x i - y i| ≤ ε) :
    |(∏ i ∈ s, x i) - (∏ i ∈ s, y i)| ≤ (s.card : ℝ) * M ^ (s.card - 1) * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have ha_x : |x a| ≤ M := hx a (Finset.mem_insert_self a s)
    have ha_y : |y a| ≤ M := hy a (Finset.mem_insert_self a s)
    have ha_xy : |x a - y a| ≤ ε := hxy a (Finset.mem_insert_self a s)
    have hs_x : ∀ i ∈ s, |x i| ≤ M := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hs_y : ∀ i ∈ s, |y i| ≤ M := fun i hi => hy i (Finset.mem_insert_of_mem hi)
    have hs_xy : ∀ i ∈ s, |x i - y i| ≤ ε := fun i hi => hxy i (Finset.mem_insert_of_mem hi)
    have hprod_y : |∏ i ∈ s, y i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |y i| ≤ ∏ _i ∈ s, M := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hs_y
        _ = M ^ s.card := by simp
    have hsplit : x a * (∏ i ∈ s, x i) - y a * (∏ i ∈ s, y i) =
        x a * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) + (x a - y a) * (∏ i ∈ s, y i) := by ring
    rw [hsplit]
    calc |x a * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) + (x a - y a) * (∏ i ∈ s, y i)|
        ≤ |x a * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i))| + |(x a - y a) * (∏ i ∈ s, y i)| :=
          abs_add_le _ _
      _ = |x a| * |(∏ i ∈ s, x i) - (∏ i ∈ s, y i)| + |x a - y a| * |∏ i ∈ s, y i| := by
          rw [abs_mul, abs_mul]
      _ ≤ M * ((s.card : ℝ) * M ^ (s.card - 1) * ε) + ε * M ^ s.card := by
          gcongr
          exact ih hs_x hs_y hs_xy
      _ = ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1 - 1) * ε := by
          rcases s.card with _ | m
          · simp
          · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
            rw [pow_succ']
            ring

/-- Euler totient reciprocal deviation for `z`-rough `q ≤ N`:
`0 ≤ 1 / φ(q) - 1 / q ≤ 4 * log N / (q * z)` provided `2 * log N / z ≤ 1 / 2`. -/
lemma totient_inv_sub_inv_le {z q N : ℕ} (hz : 3 ≤ z) (hN : 2 ≤ N)
    (hq_rough : isRough z q) (hqN : q ≤ N)
    (hsmall : 2 * Real.log (N : ℝ) / (z : ℝ) ≤ 1 / 2) :
    0 ≤ 1 / (Nat.totient q : ℝ) - 1 / (q : ℝ) ∧
      1 / (Nat.totient q : ℝ) - 1 / (q : ℝ) ≤
        4 * Real.log (N : ℝ) / ((q : ℝ) * (z : ℝ)) := by
  have hq_pos : 0 < q := hq_rough.1
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hφ_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq_pos
  have hφR_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast hφ_pos
  have hφ_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hnn : 0 ≤ 1 / (Nat.totient q : ℝ) - 1 / (q : ℝ) := by
    have := one_div_le_one_div_of_le hφR_pos hφ_le_q
    linarith
  refine ⟨hnn, ?_⟩
  -- Express `φ(q) / q = ∏_{p ∣ q} (1 - 1 / p)`.
  have hφ_prod : (Nat.totient q : ℝ) / (q : ℝ) =
      ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hQ := Nat.totient_eq_mul_prod_factors q
    have hR : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
      have hcast := congrArg (fun x : ℚ => (x : ℝ)) hQ
      push_cast at hcast
      simpa [one_div] using hcast
    rw [hR, mul_div_cancel_left₀ _ hqR_pos.ne']
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hprod_lb : 1 - (q.primeFactors.card : ℝ) / (z : ℝ) ≤ (Nat.totient q : ℝ) / (q : ℝ) := by
    rw [hφ_prod]
    have h1 := one_sub_sum_le_prod_one_sub q.primeFactors (fun p => (1 : ℝ) / (p : ℝ))
      (fun p _ => by positivity)
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith)
    have hsum_le : ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ) ≤ (q.primeFactors.card : ℝ) / (z : ℝ) := by
      calc ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ q.primeFactors, (1 : ℝ) / (z : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpz : z < p :=
              hq_rough.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
            exact one_div_le_one_div_of_le hz_pos (by exact_mod_cast hpz.le)
        _ = (q.primeFactors.card : ℝ) / (z : ℝ) := by simp [div_eq_mul_inv]
    linarith
  have hω_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hq_pos.ne') with rfl | hq2
    · simp
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      exact Real.log_nonneg hN1
    · calc (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := omega_le_two_mul_log hq2
        _ ≤ 2 * Real.log (N : ℝ) := by gcongr
  set δ : ℝ := 2 * Real.log (N : ℝ) / (z : ℝ)
  have hδ_nn : 0 ≤ δ := div_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))) hz_pos.le
  have hratio_ge : 1 - δ ≤ (Nat.totient q : ℝ) / (q : ℝ) := by
    have : (q.primeFactors.card : ℝ) / (z : ℝ) ≤ δ :=
      div_le_div_of_nonneg_right hω_le hz_pos.le
    linarith
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hinv_le : (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 / (1 - δ) := by
    have h1 := one_div_le_one_div_of_le h1mδ_pos hratio_ge
    rwa [one_div_div] at h1
  have hsub_le : 1 / (1 - δ) - 1 ≤ 2 * δ := by
    have h1 : 1 / (1 - δ) - 1 = δ / (1 - δ) := by field_simp [h1mδ_pos.ne']; ring
    rw [h1, div_le_iff₀ h1mδ_pos]
    nlinarith
  have hstep : 1 / (Nat.totient q : ℝ) - 1 / (q : ℝ) =
      (1 / (q : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ) - 1) := by
    field_simp [hqR_pos.ne', hφR_pos.ne']
  rw [hstep]
  calc (1 / (q : ℝ)) * ((q : ℝ) / (Nat.totient q : ℝ) - 1)
      ≤ (1 / (q : ℝ)) * (2 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 * Real.log (N : ℝ) / ((q : ℝ) * (z : ℝ)) := by dsimp [δ]; ring

/-- If `w : ℝ → ℝ` is smooth and supported inside `[a, b]` (`a < b`), then both `w` and `deriv w`
vanish at every point `x ≤ a` or `b ≤ x`. -/
lemma smooth_weight_vanish_outside {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Set.Icc a b) :
    ∀ x : ℝ, (x ≤ a ∨ b ≤ x) → w x = 0 ∧ deriv w x = 0 := by
  have hw_cont : Continuous w := hw_diff.continuous
  have hdw_cont : Continuous (deriv w) := hw_diff.continuous_deriv (by simp)
  have hzero_lt : ∀ y : ℝ, y < a → w y = 0 := fun y hy => by
    by_contra hne
    have hmem := hsupp (Function.mem_support.mpr hne)
    linarith [hmem.1]
  have hzero_gt : ∀ y : ℝ, b < y → w y = 0 := fun y hy => by
    by_contra hne
    have hmem := hsupp (Function.mem_support.mpr hne)
    linarith [hmem.2]
  have hderiv_lt : ∀ y : ℝ, y < a → deriv w y = 0 := fun y hy => by
    have hev : w =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz => hzero_lt z hz
    rw [hev.deriv_eq, deriv_const]
  have hderiv_gt : ∀ y : ℝ, b < y → deriv w y = 0 := fun y hy => by
    have hev : w =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => hzero_gt z hz
    rw [hev.deriv_eq, deriv_const]
  intro x hx
  rcases hx with hle | hge
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · -- Continuity from the left at `x = a`.
      have htend : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub hinv
      have hw_eq : ∀ n : ℕ, w (x - 1 / ((n : ℝ) + 1)) = 0 := fun n =>
        hzero_lt _ (sub_lt_self x (by positivity))
      have hdw_eq : ∀ n : ℕ, deriv w (x - 1 / ((n : ℝ) + 1)) = 0 := fun n =>
        hderiv_lt _ (sub_lt_self x (by positivity))
      refine ⟨tendsto_nhds_unique (hw_cont.continuousAt.tendsto.comp htend)
          (tendsto_const_nhds.congr fun n => (hw_eq n).symm),
        tendsto_nhds_unique (hdw_cont.continuousAt.tendsto.comp htend)
          (tendsto_const_nhds.congr fun n => (hdw_eq n).symm)⟩
    · exact ⟨hzero_lt x hlt, hderiv_lt x hlt⟩
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · -- Continuity from the right at `x = b`.
      have htend : Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add hinv
      have hw_eq : ∀ n : ℕ, w (b + 1 / ((n : ℝ) + 1)) = 0 := fun n =>
        hzero_gt _ (lt_add_of_pos_right b (by positivity))
      have hdw_eq : ∀ n : ℕ, deriv w (b + 1 / ((n : ℝ) + 1)) = 0 := fun n =>
        hderiv_gt _ (lt_add_of_pos_right b (by positivity))
      refine ⟨tendsto_nhds_unique (hw_cont.continuousAt.tendsto.comp htend)
          (tendsto_const_nhds.congr fun n => (hw_eq n).symm),
        tendsto_nhds_unique (hdw_cont.continuousAt.tendsto.comp htend)
          (tendsto_const_nhds.congr fun n => (hdw_eq n).symm)⟩
    · exact ⟨hzero_gt x hgt, hderiv_gt x hgt⟩

/-- Global uniform bound on `|deriv w x|` for compactly supported smooth `w`. -/
lemma smooth_weight_deriv_bounded {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Set.Icc a b) :
    ∃ M_w : ℝ, 0 ≤ M_w ∧ ∀ x : ℝ, |deriv w x| ≤ M_w := by
  have hdw_cont : Continuous (deriv w) := hw_diff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hdw_cont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · have hCx : |deriv w x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
    exact hCx.trans (le_max_left _ _)
  · have hout : x ≤ a ∨ b ≤ x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [(smooth_weight_vanish_outside hab hw_diff hsupp x hout).2, abs_zero]
    exact le_max_right _ _

/-- Elementary bound `∑_{ℓ=1}^V Λ(ℓ) / ℓ ≤ (1 + log V) * log V` (for `1 ≤ V`). -/
lemma sum_vonMangoldt_div_le {V : ℕ} (hV : 1 ≤ V) :
    ∑ ℓ ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) ≤
      (1 + Real.log (V : ℝ)) * Real.log (V : ℝ) := by
  have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  calc ∑ ℓ ∈ Finset.Icc 1 V, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ)
      ≤ ∑ ℓ ∈ Finset.Icc 1 V, Real.log (V : ℝ) * ((1 : ℝ) / (ℓ : ℝ)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hℓV : ℓ ≤ V := (Finset.mem_Icc.mp hℓ).2
        have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
        have hΛ : ArithmeticFunction.vonMangoldt ℓ ≤ Real.log (V : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log hℓ_pos (by exact_mod_cast hℓV))
        rw [div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hΛ (inv_nonneg.mpr hℓ_pos.le)
    _ = Real.log (V : ℝ) * ∑ ℓ ∈ Finset.Icc 1 V, (1 : ℝ) / (ℓ : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (V : ℝ) * (1 + Real.log (V : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hV) hlogV_nn
    _ = (1 + Real.log (V : ℝ)) * Real.log (V : ℝ) := mul_comm _ _

/-- Elementary bound `|(μ k : ℝ)| ≤ 1`. -/
lemma abs_moebius_real_le_one (k : ℕ) : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)

end Helpers

/-! ## Section 1: Pure Möbius Sums & Truncated Vaughan Type I Weight `W_{U,V,z}` -/

section WeightW

/-- Pure Möbius prefix sum `M(n) = ∑_{k=1}^n μ(k)`. -/
noncomputable def moebiusSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℝ)

/-- Power-saving bound on `M(⌊x⌋₊)` under `QRH σ₀`: letting `c = (1 - (1 + σ₀) / 2) / 2 > 0`,
`|M(⌊x⌋₊)| ≤ C * x ^ (1 - c)` for all `x ≥ 1`. -/
lemma qrh_moebiusSum_bound {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |moebiusSum ⌊x⌋₊| ≤ C * x ^ (1 - (1 - (1 + σ₀) / 2) / 2) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  set c : ℝ := (1 - σ₁) / 2
  set ε : ℝ := (1 - σ₁) / 4
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h1mc_pos : 0 < 1 - c := by dsimp [c, σ₁]; linarith [hQRH.1]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := qrh_moebius_twisted_sum hQRH hε_pos
  set C : ℝ := max (C₀ * (3 : ℝ) ^ ε) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun x hx1 => ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  by_cases hx2 : 2 ≤ x
  · have hq := hC₀ 1 (1 : DirichletCharacter ℂ 1) 0 x hx2
    have hnorm_eq :
        ‖∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
          ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (1 : DirichletCharacter ℂ 1) k *
            (k : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))‖ = |moebiusSum ⌊x⌋₊| := by
      have hsum :
          (∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
            ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (1 : DirichletCharacter ℂ 1) k *
              (k : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) = ((moebiusSum ⌊x⌋₊ : ℝ) : ℂ) := by
        unfold moebiusSum
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (k : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
        simp [h1]
      rw [hsum, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq] at hq
    simp only [Nat.cast_one, one_mul, abs_zero, add_zero] at hq
    have hx3 : x + 3 ≤ 3 * x := by linarith
    have hpow3 : (x + 3) ^ ε ≤ (3 : ℝ) ^ ε * x ^ ε := by
      calc (x + 3) ^ ε ≤ (3 * x) ^ ε := Real.rpow_le_rpow (by linarith) hx3 hε_pos.le
        _ = (3 : ℝ) ^ ε * x ^ ε := Real.mul_rpow (by norm_num) hx_pos.le
    have hexp_eq : σ₁ + ε = 1 - c - ε := by dsimp [c, ε]; ring
    have hx_le : x ^ σ₁ * x ^ ε ≤ x ^ (1 - c) := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [c, ε]; linarith)
    calc |moebiusSum ⌊x⌋₊|
        ≤ C₀ * x ^ σ₁ * (x + 3) ^ ε := hq
      _ ≤ C₀ * x ^ σ₁ * ((3 : ℝ) ^ ε * x ^ ε) := by gcongr
      _ = (C₀ * (3 : ℝ) ^ ε) * (x ^ σ₁ * x ^ ε) := by ring
      _ ≤ (C₀ * (3 : ℝ) ^ ε) * x ^ (1 - c) :=
          mul_le_mul_of_nonneg_left hx_le (by positivity)
      _ ≤ C * x ^ (1 - c) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _)
  · push Not at hx2
    have hfl : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff hx_pos.le).mpr ⟨by simpa using hx1, by norm_num; linarith⟩
    rw [hfl]
    have hM1 : moebiusSum 1 = 1 := by simp [moebiusSum]
    rw [hM1, abs_one]
    have hxpow : (1 : ℝ) ≤ x ^ (1 - c) := Real.one_le_rpow hx1 h1mc_pos.le
    have hC1 : (1 : ℝ) ≤ C := le_max_right _ _
    nlinarith

/-- Helper: measurability of `t ↦ moebiusSum ⌊t⌋₊`. -/
private lemma measurable_moebiusSum_floor : Measurable (fun t : ℝ => moebiusSum ⌊t⌋₊) :=
  (measurable_of_countable moebiusSum).comp Nat.measurable_floor

/-- Helper: if `f` is `IntegrableOn` `Set.Ioi 1`, then `∫ t in 1..M, f t → ∫ t in Ioi 1, f t`
as `M : ℕ → ∞`. -/
private lemma tendsto_intervalIntegral_Ioi_of_integrableOn {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi (1 : ℝ))) :
    Tendsto (fun M : ℕ => ∫ t in (1 : ℝ)..(M : ℝ), f t) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), f t)) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F : ℕ → ℝ → ℝ := fun M t => Set.indicator (Set.Ioc (1 : ℝ) (M : ℝ)) f t
  have hF_int_eq : ∀ M : ℕ, 1 ≤ M →
      (∫ t in (1 : ℝ)..(M : ℝ), f t) = ∫ t, F M t ∂ν := by
    intro M hM
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [intervalIntegral.integral_of_le h1M]
    dsimp only [F, ν]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Set.Ioc (1 : ℝ) (M : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (M : ℝ) :=
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
    rw [hinter]
  have htend : Tendsto (fun M : ℕ => ∫ t, F M t ∂ν) atTop (𝓝 (∫ t, f t ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (Eventually.of_forall fun M => hf.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun M => ae_of_all _ fun t => by
        dsimp only [F]
        by_cases ht : t ∈ Set.Ioc (1 : ℝ) (M : ℝ)
        · simp [ht]
        · simp [ht])
      hf.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmem : ∀ᶠ M : ℕ in atTop, F M t = f t := by
      filter_upwards [eventually_ge_atTop (⌈t⌉₊)] with M hM
      have htM : t ≤ (M : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast hM)
      exact Set.indicator_of_mem (show t ∈ Set.Ioc (1 : ℝ) (M : ℝ) from ⟨ht, htM⟩) f
    exact tendsto_const_nhds.congr' (hmem.mono fun _ h => h.symm)
  exact htend.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM; exact (hF_int_eq M hM).symm)

/-- Helper: `IntegrableOn (fun t => Real.log t * t ^ (-1 - c)) (Set.Ioi 1)` for `0 < c`. -/
private lemma integrableOn_log_mul_rpow_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.log t * t ^ (-1 - c)) (Set.Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun t : ℝ => (2 / c) * t ^ (-1 - c / 2)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / c)
  refine hdom.mono' ((Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hlog := log_le_inv_mul_rpow ht.le (half_pos hc)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg ht.le) (Real.rpow_nonneg ht_pos.le _))]
  calc Real.log t * t ^ (-1 - c)
      ≤ ((1 / (c / 2)) * t ^ (c / 2)) * t ^ (-1 - c) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg ht_pos.le _)
    _ = (2 / c) * (t ^ (c / 2) * t ^ (-1 - c)) := by ring
    _ = (2 / c) * t ^ (-1 - c / 2) := by
        rw [← Real.rpow_add ht_pos]; congr 2; ring

/-- Helper: `0 ≤ 1 - exp (-x) ≤ x` for `0 ≤ x`. -/
private lemma one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  constructor
  · have : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_zero] at this; linarith
  · have h := Real.add_one_le_exp (-x)
    linarith

/-- Core pure-Möbius Abel summation limits under `QRH σ₀`:
1. `∑_{k=1}^M μ(k) / k → 0`,
2. `∑_{k=1}^M μ(k) * log k / k → -1`. -/
theorem qrh_moebius_inv_and_log_tendsto {σ₀ : ℝ} (hQRH : QRH σ₀) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ))
        atTop (𝓝 0) ∧
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M,
        ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ))
        atTop (𝓝 (-1)) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  set c : ℝ := (1 - σ₁) / 2
  have hc_pos : 0 < c := by dsimp [c, σ₁]; linarith [hQRH.2.1]
  obtain ⟨C₀, hC₀_pos, hM_bound⟩ := qrh_moebiusSum_bound hQRH
  -- For any `s ≥ 1`, `t ↦ moebiusSum ⌊t⌋₊ * t ^ (-s - 1)` is integrable on `Ioi 1`.
  have hint_s : ∀ s : ℝ, 1 ≤ s →
      IntegrableOn (fun t : ℝ => moebiusSum ⌊t⌋₊ * t ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    intro s hs
    have hdom : IntegrableOn (fun t : ℝ => C₀ * t ^ (-1 - c)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C₀
    refine hdom.mono'
      ((measurable_moebiusSum_floor.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    calc |moebiusSum ⌊t⌋₊| * t ^ (-s - 1)
        ≤ (C₀ * t ^ (1 - c)) * t ^ (-s - 1) :=
          mul_le_mul_of_nonneg_right (hM_bound t ht.le) (Real.rpow_nonneg ht_pos.le _)
      _ = C₀ * (t ^ (1 - c) * t ^ (-s - 1)) := by ring
      _ = C₀ * t ^ (-s - c) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
      _ ≤ C₀ * t ^ (-1 - c) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hC₀_pos.le
  -- Define `G s := s * ∫ t in Ioi 1, moebiusSum ⌊t⌋₊ * t ^ (-s - 1)`.
  let G : ℝ → ℝ := fun s => s * ∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-s - 1)
  -- Step 1: For every `s ≥ 1`, `∑_{k=1}^M μ(k) * k^(-s) → G s`.
  have hsum_tendsto : ∀ s : ℝ, 1 ≤ s →
      Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s))
        atTop (𝓝 (G s)) := by
    intro s hs
    have habel_eq : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s) =
          moebiusSum M * (M : ℝ) ^ (-s) +
            s * ∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-s - 1) := by
      intro M hM
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Ioc 1 M := by simp
      have habel := abel_summation_real hM
        (fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ))
        (f := fun t : ℝ => t ^ (-s))
        (f' := fun t : ℝ => (-s) * t ^ (-s - 1))
        (fun t ht => by
          have ht0 : t ≠ 0 := by push_cast at ht; linarith [ht.1]
          simpa using Real.hasDerivAt_rpow_const (p := -s) (x := t) (Or.inl ht0))
        (fun t ht => by
          have ht0 : t ≠ 0 := by push_cast at ht; linarith [ht.1]
          exact ContinuousAt.continuousWithinAt
            (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0))))
      dsimp only at habel
      rw [hsplit, Finset.sum_insert h1_not, habel]
      have hM1 : (∑ k ∈ Finset.Icc 1 1, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) = 1 := by simp
      have hM_def : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) = moebiusSum M := rfl
      have hInt : -(∫ t in ((1 : ℕ) : ℝ)..(M : ℝ),
            (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) *
              (-s * t ^ (-s - 1))) =
          s * ∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-s - 1) := by
        push_cast
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by unfold moebiusSum; ring
      rw [hM1, hM_def]
      simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, Real.one_rpow,
        mul_one] at hInt ⊢
      linarith
    have hbdry_zero : Tendsto (fun M : ℕ => moebiusSum M * (M : ℝ) ^ (-s)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_rpow_neg_atTop hc_pos).comp
        tendsto_natCast_atTop_atTop |>.const_mul C₀ |>.trans (by simp))
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hM_pos _)]
      have hMb := hM_bound (M : ℝ) hM1
      rw [Nat.floor_natCast] at hMb
      calc |moebiusSum M| * (M : ℝ) ^ (-s)
          ≤ (C₀ * (M : ℝ) ^ (1 - c)) * (M : ℝ) ^ (-s) :=
            mul_le_mul_of_nonneg_right hMb (Real.rpow_nonneg hM_pos.le _)
        _ = C₀ * ((M : ℝ) ^ (1 - c) * (M : ℝ) ^ (-s)) := by ring
        _ = C₀ * (M : ℝ) ^ (1 - c - s) := by rw [← Real.rpow_add hM_pos, ← sub_eq_add_neg]
        _ ≤ C₀ * (M : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)) hC₀_pos.le
    have hint_lim := (tendsto_intervalIntegral_Ioi_of_integrableOn (hint_s s hs)).const_mul s
    have hadd := hbdry_zero.add hint_lim
    rw [zero_add] at hadd
    exact hadd.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM; exact (habel_eq M hM).symm)
  -- Step 2: For real `s > 1`, `((G s : ℝ) : ℂ) = (riemannZeta (s : ℂ))⁻¹`.
  have hG_eq_inv_zeta : ∀ s : ℝ, 1 < s → ((G s : ℝ) : ℂ) = (riemannZeta (s : ℂ))⁻¹ := by
    intro s hs
    have hL := LSeries_moebius_char (Q := 1) (1 : DirichletCharacter ℂ 1) 0 (s := (s : ℂ)) (by simpa using hs)
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, DirichletCharacter.LFunction_modOne_eq] at hL
    have hsumm_R : Summable (fun k : ℕ => if 1 ≤ k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s) else 0) := by
      have hp := (Real.summable_nat_rpow_inv (p := s)).mpr hs
      refine Summable.of_norm_bounded hp fun k => ?_
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          Real.rpow_neg (Nat.cast_nonneg k)]
        have hk_inv_nn : 0 ≤ ((k : ℝ) ^ s)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) s)
        calc |((ArithmeticFunction.moebius k : ℤ) : ℝ)| * |((k : ℝ) ^ s)⁻¹|
            = |((ArithmeticFunction.moebius k : ℤ) : ℝ)| * ((k : ℝ) ^ s)⁻¹ := by
              rw [abs_of_nonneg hk_inv_nn]
          _ ≤ 1 * ((k : ℝ) ^ s)⁻¹ :=
              mul_le_mul_of_nonneg_right (abs_moebius_real_le_one k) hk_inv_nn
          _ = ((k : ℝ) ^ s)⁻¹ := one_mul _
      · simp [hk]; positivity
    have htsum_eq_G : (∑' k : ℕ, if 1 ≤ k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s) else 0) = G s := by
      have h1 := hsumm_R.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have h2 : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1),
            (if 1 ≤ k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s) else 0) =
          ∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s) := by
        intro M
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; simp
      have h1' : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s)) atTop
          (𝓝 (∑' k : ℕ, if 1 ≤ k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ) ^ (-s) else 0)) := by
        simpa [Function.comp_def, h2] using h1
      exact tendsto_nhds_unique h1' (hsum_tendsto s hs.le)
    rw [← htsum_eq_G, Complex.ofReal_tsum, ← hL]
    unfold LSeries
    refine tsum_congr fun k => ?_
    rcases k with _ | m
    · simp [LSeries.term]
    · set n : ℕ := m + 1
      have hn0 : n ≠ 0 := by omega
      have h1 : (n : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
      simp only [show 1 ≤ n by omega, ↓reduceIte, LSeries.term_of_ne_zero hn0, h1, map_one,
        mul_one, Complex.cpow_zero, Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
        Complex.ofReal_natCast, div_eq_mul_inv]
  -- Step 3: `G s → 0` and `G s / (s - 1) → 1` as `s → 1⁺`.
  have hofReal_nhds : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    intro h1
    exact (ne_of_gt hs) (Complex.ofReal_injective (by simpa using h1))
  have hres_R : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    riemannZeta_residue_one.comp hofReal_nhds
  have hG_div_lim : Tendsto (fun s : ℝ => G s / (s - 1)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hinv : Tendsto (fun s : ℝ => ((((s : ℂ) - 1) * riemannZeta (s : ℂ)))⁻¹)
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using hres_R.inv₀ one_ne_zero
    have hC : Tendsto (fun s : ℝ => ((G s / (s - 1) : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      have hs_ne : ((s : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hG_eq_inv_zeta s hs,
        mul_inv, div_eq_mul_inv, mul_comm]
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
    refine hre.congr fun s => ?_
    exact Complex.ofReal_re (G s / (s - 1))
  have hG_lim_zero : Tendsto G (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hid.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hmul := hG_div_lim.mul hsub
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')
  -- Step 4: By dominated convergence on `G`, `G s → G 1` as `s → 1⁺`, hence `G 1 = 0`.
  have hG_cont_right : Tendsto G (𝓝[>] (1 : ℝ)) (𝓝 (G 1)) := by
    have hint_lim : Tendsto (fun s : ℝ => ∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-s - 1))
        (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-(1 : ℝ) - 1))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => C₀ * t ^ (-1 - c))
        (Eventually.of_forall fun s =>
          (measurable_moebiusSum_floor.mul (measurable_id.pow_const _)).aestronglyMeasurable)
        ?_ ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C₀) ?_
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        calc |moebiusSum ⌊t⌋₊| * t ^ (-s - 1)
            ≤ (C₀ * t ^ (1 - c)) * t ^ (-s - 1) :=
              mul_le_mul_of_nonneg_right (hM_bound t ht.le) (Real.rpow_nonneg ht_pos.le _)
          _ = C₀ * (t ^ (1 - c) * t ^ (-s - 1)) := by ring
          _ = C₀ * t ^ (-s - c) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
          _ ≤ C₀ * t ^ (-1 - c) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hC₀_pos.le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        have hc1 : ContinuousAt (fun s : ℝ => moebiusSum ⌊t⌋₊ * t ^ (-s - 1)) 1 :=
          continuousAt_const.mul
            (continuousAt_const.rpow (continuousAt_id.neg.sub continuousAt_const) (Or.inl ht_pos.ne'))
        exact hc1.tendsto.mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hid.mul hint_lim
  have hG1_zero : G 1 = 0 := tendsto_nhds_unique hG_cont_right hG_lim_zero
  have hint_sq_zero : (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ))) = 0 := by
    have h := hG1_zero
    dsimp only [G] at h
    rw [one_mul, show (-(1 : ℝ) - 1) = -(2 : ℝ) by norm_num] at h
    exact h
  -- First conclusion: `∑_{k=1}^M μ(k) / k → 0`.
  have hpart1 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    have h := hsum_tendsto 1 le_rfl
    rw [hG1_zero] at h
    refine h.congr fun M => Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  -- Step 5: Evaluate `∫ t in Ioi 1, moebiusSum ⌊t⌋₊ * log t * t ^ (-2) = -1` via DCT on `G s / (s - 1)`.
  have hint_log_int : IntegrableOn (fun t : ℝ => moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ)))
      (Set.Ioi (1 : ℝ)) := by
    have hdom := (integrableOn_log_mul_rpow_Ioi hc_pos).const_mul C₀
    refine hdom.mono'
      (((measurable_moebiusSum_floor.mul Real.measurable_log).mul
        (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.log_nonneg ht.le),
      abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    calc |moebiusSum ⌊t⌋₊| * Real.log t * t ^ (-(2 : ℝ))
        ≤ (C₀ * t ^ (1 - c)) * Real.log t * t ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM_bound t ht.le) (Real.log_nonneg ht.le))
            (Real.rpow_nonneg ht_pos.le _)
      _ = C₀ * (Real.log t * (t ^ (1 - c) * t ^ (-(2 : ℝ)))) := by ring
      _ = C₀ * (Real.log t * t ^ (-1 - c)) := by
          rw [← Real.rpow_add ht_pos]; congr 3; ring
  have hG_div_eq_int : ∀ s : ℝ, 1 < s →
      G s / (s - 1) = s * ∫ t in Set.Ioi (1 : ℝ),
        moebiusSum ⌊t⌋₊ * ((t ^ (-(s - 1)) - 1) / (s - 1)) * t ^ (-(2 : ℝ)) := by
    intro s hs
    have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
    have h1 := hint_s s hs.le
    have h2 := hint_s 1 le_rfl
    have hdiff_int : (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-s - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (moebiusSum ⌊t⌋₊ * t ^ (-s - 1) - moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ))) := by
      have h2' : IntegrableOn (fun t : ℝ => moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ))) (Set.Ioi (1 : ℝ)) := by
        simpa [show (-(1 : ℝ) - 1) = -(2 : ℝ) by norm_num] using h2
      rw [MeasureTheory.integral_sub h1 h2', hint_sq_zero, sub_zero]
    dsimp only [G]
    rw [hdiff_int, mul_div_assoc, ← MeasureTheory.integral_div]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hpow : t ^ (-s - 1) = t ^ (-(s - 1)) * t ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [hpow]
    ring
  have hG_div_dct : Tendsto (fun s : ℝ => G s / (s - 1)) (𝓝[>] (1 : ℝ))
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * (-Real.log t) * t ^ (-(2 : ℝ)))) := by
    have hint_lim : Tendsto
        (fun s : ℝ => ∫ t in Set.Ioi (1 : ℝ),
          moebiusSum ⌊t⌋₊ * ((t ^ (-(s - 1)) - 1) / (s - 1)) * t ^ (-(2 : ℝ)))
        (𝓝[>] (1 : ℝ))
        (𝓝 (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * (-Real.log t) * t ^ (-(2 : ℝ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => C₀ * (Real.log t * t ^ (-1 - c)))
        (Eventually.of_forall fun s =>
          ((measurable_moebiusSum_floor.mul
            (((measurable_id.pow_const _).sub measurable_const).div_const _)).mul
            (measurable_id.pow_const _)).aestronglyMeasurable)
        ?_ ((integrableOn_log_mul_rpow_Ioi hc_pos).const_mul C₀) ?_
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        have hs1 : 0 < s - 1 := sub_pos.mpr hs
        have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
        have hquot_le : |(t ^ (-(s - 1)) - 1) / (s - 1)| ≤ Real.log t := by
          have hexp : t ^ (-(s - 1)) = Real.exp (-((s - 1) * Real.log t)) := by
            rw [Real.rpow_def_of_pos ht_pos]; ring_nf
          rw [hexp]
          have h1 := one_sub_exp_neg_le (mul_nonneg hs1.le hlogt_nn)
          rw [abs_div, abs_of_pos hs1, abs_sub_comm, abs_of_nonneg h1.1, div_le_iff₀ hs1]
          linarith [h1.2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        calc |moebiusSum ⌊t⌋₊| * |(t ^ (-(s - 1)) - 1) / (s - 1)| * t ^ (-(2 : ℝ))
            ≤ (C₀ * t ^ (1 - c)) * Real.log t * t ^ (-(2 : ℝ)) := by
              gcongr; exact hM_bound t ht.le
          _ = C₀ * (Real.log t * (t ^ (1 - c) * t ^ (-(2 : ℝ)))) := by ring
          _ = C₀ * (Real.log t * t ^ (-1 - c)) := by
              rw [← Real.rpow_add ht_pos]; congr 3; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        have hderiv : HasDerivAt (fun s : ℝ => t ^ (-(s - 1))) (-Real.log t) 1 := by
          have hd := ((hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)).neg.const_rpow ht_pos
          simpa using hd
        have hslope := hderiv.tendsto_slope_zero_right
        have hquot_lim : Tendsto (fun s : ℝ => (t ^ (-(s - 1)) - 1) / (s - 1))
            (𝓝[>] (1 : ℝ)) (𝓝 (-Real.log t)) := by
          have hshift : Tendsto (fun s : ℝ => s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
              continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            refine ⟨by simpa using hid.sub (tendsto_const_nhds (x := (1 : ℝ))), ?_⟩
            filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
            exact sub_pos.mpr hs
          have hcomp := hslope.comp hshift
          refine hcomp.congr fun s => ?_
          simp [smul_eq_mul, div_eq_inv_mul]
        exact (tendsto_const_nhds.mul hquot_lim).mul tendsto_const_nhds
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hid.mul hint_lim
    rw [one_mul] at hmul
    exact hmul.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hG_div_eq_int s hs).symm)
  have hint_log_eq : (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ))) = -1 := by
    have hneg_eq := tendsto_nhds_unique hG_div_dct hG_div_lim
    have hneg_pull : (∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * (-Real.log t) * t ^ (-(2 : ℝ))) =
        -(∫ t in Set.Ioi (1 : ℝ), moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ))) := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    linarith
  -- Step 6: Apply Abel summation to `∑_{k=1}^M μ(k) * log k / k`.
  have hpart2 : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 (-1)) := by
    have habel_eq : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ) =
          moebiusSum M * (Real.log (M : ℝ) / (M : ℝ)) -
            (∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ))) +
            (∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ))) := by
      intro M hM
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      have h1_not : (1 : ℕ) ∉ Finset.Ioc 1 M := by simp
      have habel := abel_summation_real hM
        (fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ))
        (f := fun t : ℝ => Real.log t / t)
        (f' := fun t : ℝ => (1 - Real.log t) * t ^ (-(2 : ℝ)))
        (fun t ht => by
          have ht0 : t ≠ 0 := by push_cast at ht; linarith [ht.1]
          have hd := (Real.hasDerivAt_log ht0).div (hasDerivAt_id' t) ht0
          refine hd.congr_deriv ?_
          rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg (by push_cast at ht; linarith [ht.1]),
            Real.rpow_natCast]
          field_simp [ht0])
        (fun t ht => by
          have ht0 : t ≠ 0 := by push_cast at ht; linarith [ht.1]
          exact ContinuousAt.continuousWithinAt
            ((continuousAt_const.sub (Real.continuousAt_log ht0)).mul
              (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0))))
      dsimp only at habel
      have hLHS : ∑ k ∈ Finset.Icc 1 M,
            ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ) =
          ∑ k ∈ Finset.Ioc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) := by
        rw [hsplit, Finset.sum_insert h1_not]
        simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, zero_add]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hLHS, habel]
      have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hint1 : IntervalIntegrable (fun t : ℝ => moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ))) volume 1 (M : ℝ) :=
        ((hint_s 1 le_rfl).mono_set Set.Ioc_subset_Ioi_self).congr_fun
          (fun t _ => by norm_num) measurableSet_Ioc
          |> fun h => (intervalIntegrable_iff_integrableOn_Ioc_of_le h1M).mpr h
      have hint2 : IntervalIntegrable (fun t : ℝ => moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ)))
          volume 1 (M : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h1M).mpr
          (hint_log_int.mono_set Set.Ioc_subset_Ioi_self)
      have hInt_split : (∫ t in ((1 : ℕ) : ℝ)..(M : ℝ),
            (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) *
              ((1 - Real.log t) * t ^ (-(2 : ℝ)))) =
          (∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ))) -
            (∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ))) := by
        push_cast
        rw [← intervalIntegral.integral_sub hint1 hint2]
        refine intervalIntegral.integral_congr fun t _ => by unfold moebiusSum; ring
      rw [hInt_split]
      change moebiusSum M * (Real.log (M : ℝ) / (M : ℝ)) -
        moebiusSum 1 * (Real.log ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) - _ = _
      simp only [Nat.cast_one, Real.log_one, zero_div, mul_zero, sub_zero]
      ring
    have hbdry_zero : Tendsto (fun M : ℕ => moebiusSum M * (Real.log (M : ℝ) / (M : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_rpow_neg_atTop (half_pos hc_pos)).comp
        tendsto_natCast_atTop_atTop |>.const_mul (C₀ * (2 / c)) |>.trans (by simp))
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.log_nonneg hM1) hM_pos.le)]
      have hMb := hM_bound (M : ℝ) hM1
      rw [Nat.floor_natCast] at hMb
      have hlogM := log_le_inv_mul_rpow hM1 (half_pos hc_pos)
      calc |moebiusSum M| * (Real.log (M : ℝ) / (M : ℝ))
          ≤ (C₀ * (M : ℝ) ^ (1 - c)) * (((1 / (c / 2)) * (M : ℝ) ^ (c / 2)) / (M : ℝ)) := by
            gcongr
        _ = (C₀ * (2 / c)) * ((M : ℝ) ^ (1 - c) * (M : ℝ) ^ (c / 2) * (M : ℝ) ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one]; ring
        _ = (C₀ * (2 / c)) * (M : ℝ) ^ (-(c / 2)) := by
            rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]; congr 2; ring
    have hint1_lim : Tendsto (fun M : ℕ => ∫ t in (1 : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * t ^ (-(2 : ℝ)))
        atTop (𝓝 0) := by
      rw [← hint_sq_zero]
      exact tendsto_intervalIntegral_Ioi_of_integrableOn
        (by simpa [show (-(1 : ℝ) - 1) = -(2 : ℝ) by norm_num] using hint_s 1 le_rfl)
    have hint2_lim : Tendsto (fun M : ℕ => ∫ t in (1 : ℝ)..(M : ℝ),
        moebiusSum ⌊t⌋₊ * Real.log t * t ^ (-(2 : ℝ))) atTop (𝓝 (-1)) := by
      rw [← hint_log_eq]
      exact tendsto_intervalIntegral_Ioi_of_integrableOn hint_log_int
    have hcomb := (hbdry_zero.sub hint1_lim).add hint2_lim
    rw [sub_zero, zero_add] at hcomb
    exact hcomb.congr' (by filter_upwards [eventually_ge_atTop 1] with M hM; exact (habel_eq M hM).symm)
  exact ⟨hpart1, hpart2⟩

/-- Power-saving tail bounds for pure Möbius sums `∑_{k=1}^Y μ(k)/k` and `∑_{k=1}^Y μ(k) log k / k`
under `QRH σ₀`. -/
theorem qrh_moebius_tail_bounds {σ₀ : ℝ} (hQRH : QRH σ₀) :
    let c : ℝ := (1 - (1 + σ₀) / 2) / 2
    ∃ C > 0, ∀ Y : ℕ, 1 ≤ Y →
      |∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
          C * (Y : ℝ) ^ (-c) ∧
      |(∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) + 1| ≤
          C * (Y : ℝ) ^ (-(c / 2)) := by
  intro c
  have hc_pos : 0 < c := by dsimp [c]; linarith [hQRH.2.1]
  obtain ⟨C₀, hC₀_pos, hM_bound⟩ := qrh_moebiusSum_bound hQRH
  obtain ⟨htend1, htend2⟩ := qrh_moebius_inv_and_log_tendsto hQRH
  set C : ℝ := C₀ * (1 + 2 / c + 2 / c + 4 / c ^ 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun Y hY => ?_⟩
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hbound1 : |∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
      C₀ * (1 + 1 / c) * (Y : ℝ) ^ (-c) := by
    have hdiff_lim : Tendsto (fun M : ℕ =>
        |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) -
          ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)|)
        atTop (𝓝 |0 - ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)|) :=
      (htend1.sub tendsto_const_nhds).abs
    rw [zero_sub, abs_neg] at hdiff_lim
    -- Bound for each `M ≥ Y`, then pass to `M → ∞`.
    have hstep : ∀ᶠ M : ℕ in atTop,
        |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) -
          ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
          C₀ * (M : ℝ) ^ (-c) + C₀ * (1 + 1 / c) * (Y : ℝ) ^ (-c) := by
      filter_upwards [eventually_ge_atTop Y] with M hMY
      have hIoc : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) -
          (∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) =
          ∑ k ∈ Finset.Ioc Y M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (k : ℝ)⁻¹ := by
        have hunion : Finset.Icc 1 M = Finset.Icc 1 Y ∪ Finset.Ioc Y M := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y M) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]
      have habel := abel_summation_real hMY (fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ))
        (f := fun t : ℝ => t⁻¹) (f' := fun t : ℝ => -(t ^ 2)⁻¹)
        (fun t ht => by
          have ht0 : t ≠ 0 := by linarith [ht.1, hY_pos]
          refine ((hasDerivAt_id' t).fun_inv ht0).congr_deriv ?_; simp [div_eq_mul_inv])
        (fun t ht => by
          have hsq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1, hY_pos])
          exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)))
      dsimp only at habel
      rw [hIoc, habel]
      have hYM : (Y : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMY
      have hM_pos : (0 : ℝ) < (M : ℝ) := hY_pos.trans_le hYM
      have hM_bd : |moebiusSum M * (M : ℝ)⁻¹| ≤ C₀ * (M : ℝ) ^ (-c) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        have h1 := hM_bound (M : ℝ) (hY1.trans hYM)
        rw [Nat.floor_natCast] at h1
        calc |moebiusSum M| * (M : ℝ)⁻¹ ≤ (C₀ * (M : ℝ) ^ (1 - c)) * (M : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hM_pos.le)
          _ = C₀ * ((M : ℝ) ^ (1 - c) * (M : ℝ) ^ (-(1 : ℝ))) := by rw [Real.rpow_neg_one]; ring
          _ = C₀ * (M : ℝ) ^ (-c) := by rw [← Real.rpow_add hM_pos]; congr 2; ring
      have hY_bd : |moebiusSum Y * (Y : ℝ)⁻¹| ≤ C₀ * (Y : ℝ) ^ (-c) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hY_pos)]
        have h1 := hM_bound (Y : ℝ) hY1
        rw [Nat.floor_natCast] at h1
        calc |moebiusSum Y| * (Y : ℝ)⁻¹ ≤ (C₀ * (Y : ℝ) ^ (1 - c)) * (Y : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hY_pos.le)
          _ = C₀ * ((Y : ℝ) ^ (1 - c) * (Y : ℝ) ^ (-(1 : ℝ))) := by rw [Real.rpow_neg_one]; ring
          _ = C₀ * (Y : ℝ) ^ (-c) := by rw [← Real.rpow_add hY_pos]; congr 2; ring
      have hInt_bd : |∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * -(t ^ 2)⁻¹| ≤
          (C₀ / c) * (Y : ℝ) ^ (-c) := by
        have hdom_int : IntervalIntegrable (fun t : ℝ => C₀ * t ^ (-1 - c)) volume (Y : ℝ) (M : ℝ) := by
          refine (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_).intervalIntegrable.const_mul C₀
          rw [Set.uIcc_of_le hYM] at ht; simp only [id_eq]; linarith [ht.1, hY_pos]
        have hpt : ∀ t ∈ Set.Ioc (Y : ℝ) (M : ℝ),
            ‖moebiusSum ⌊t⌋₊ * -(t ^ 2)⁻¹‖ ≤ C₀ * t ^ (-1 - c) := by
          intro t ht
          have ht_pos : 0 < t := hY_pos.trans ht.1
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos ht_pos 2))]
          calc |moebiusSum ⌊t⌋₊| * (t ^ 2)⁻¹
              ≤ (C₀ * t ^ (1 - c)) * (t ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (hM_bound t (hY1.trans ht.1.le)) (by positivity)
            _ = C₀ * (t ^ (1 - c) * t ^ (-(2 : ℝ))) := by
                rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
                  Real.rpow_natCast]; ring
            _ = C₀ * t ^ (-1 - c) := by rw [← Real.rpow_add ht_pos]; congr 2; ring
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hYM (ae_of_all _ hpt) hdom_int
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
        have hne : (-1 - c) ≠ -1 := by linarith
        have h0not : (0 : ℝ) ∉ Set.uIcc (Y : ℝ) (M : ℝ) := by
          rw [Set.uIcc_of_le hYM]; intro h0; linarith [h0.1, hY_pos]
        rw [integral_rpow (Or.inr ⟨hne, h0not⟩)] at h1
        have hden : -1 - c + 1 = -c := by ring
        rw [hden, div_neg, sub_div, neg_sub] at h1
        have hM_nn : 0 ≤ (M : ℝ) ^ (-c) / c := div_nonneg (Real.rpow_nonneg hM_pos.le _) hc_pos.le
        calc |∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * -(t ^ 2)⁻¹|
            ≤ C₀ * ((Y : ℝ) ^ (-c) / c - (M : ℝ) ^ (-c) / c) := h1
          _ ≤ C₀ * ((Y : ℝ) ^ (-c) / c) := mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le
          _ = (C₀ / c) * (Y : ℝ) ^ (-c) := by ring
      change |moebiusSum M * (M : ℝ)⁻¹ - moebiusSum Y * (Y : ℝ)⁻¹ -
          ∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * -(t ^ 2)⁻¹| ≤ _
      have htri1 := abs_sub (moebiusSum M * (M : ℝ)⁻¹ - moebiusSum Y * (Y : ℝ)⁻¹)
          (∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * -(t ^ 2)⁻¹)
      have htri2 := abs_sub (moebiusSum M * (M : ℝ)⁻¹) (moebiusSum Y * (Y : ℝ)⁻¹)
      have halg : C₀ * (Y : ℝ) ^ (-c) + C₀ / c * (Y : ℝ) ^ (-c) = C₀ * (1 + 1 / c) * (Y : ℝ) ^ (-c) := by ring
      linarith
    have hrhs_lim : Tendsto (fun M : ℕ => C₀ * (M : ℝ) ^ (-c) + C₀ * (1 + 1 / c) * (Y : ℝ) ^ (-c))
        atTop (𝓝 (C₀ * (1 + 1 / c) * (Y : ℝ) ^ (-c))) := by
      have h0 : Tendsto (fun M : ℕ => C₀ * (M : ℝ) ^ (-c)) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hc_pos).comp tendsto_natCast_atTop_atTop).const_mul C₀
      simpa using h0.add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hdiff_lim hrhs_lim hstep
  have hbound2 :
      |(∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) + 1| ≤
        C₀ * (2 / c + 2 / c + 4 / c ^ 2) * (Y : ℝ) ^ (-(c / 2)) := by
    have hdiff_lim : Tendsto (fun M : ℕ =>
        |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) -
          ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)|)
        atTop (𝓝 |-1 - ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)|) :=
      (htend2.sub tendsto_const_nhds).abs
    have habs_eq : |-1 - ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)| =
        |(∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) + 1| := by
      rw [← abs_neg]; congr 1; ring
    rw [habs_eq] at hdiff_lim
    have hstep : ∀ᶠ M : ℕ in atTop,
        |(∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) -
          ∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)| ≤
          C₀ * (2 / c) * (M : ℝ) ^ (-(c / 2)) +
            C₀ * (2 / c + 2 / c + 4 / c ^ 2) * (Y : ℝ) ^ (-(c / 2)) := by
      filter_upwards [eventually_ge_atTop Y] with M hMY
      have hIoc : (∑ k ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) -
          (∑ k ∈ Finset.Icc 1 Y, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) =
          ∑ k ∈ Finset.Ioc Y M, ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) := by
        have hunion : Finset.Icc 1 M = Finset.Icc 1 Y ∪ Finset.Ioc Y M := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Ioc Y M) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k _ => by ring
      have habel := abel_summation_real hMY (fun k => ((ArithmeticFunction.moebius k : ℤ) : ℝ))
        (f := fun t : ℝ => Real.log t / t)
        (f' := fun t : ℝ => (1 - Real.log t) * t ^ (-(2 : ℝ)))
        (fun t ht => by
          have ht0 : t ≠ 0 := by linarith [ht.1, hY_pos]
          have hd := (Real.hasDerivAt_log ht0).div (hasDerivAt_id' t) ht0
          refine hd.congr_deriv ?_
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [ht.1, hY_pos]),
            Real.rpow_natCast]
          field_simp [ht0])
        (fun t ht => by
          have ht0 : t ≠ 0 := by linarith [ht.1, hY_pos]
          exact ContinuousAt.continuousWithinAt
            ((continuousAt_const.sub (Real.continuousAt_log ht0)).mul
              (ContinuousAt.rpow_const continuousAt_id (Or.inl ht0))))
      dsimp only at habel
      rw [hIoc, habel]
      have hYM : (Y : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMY
      have hM_pos : (0 : ℝ) < (M : ℝ) := hY_pos.trans_le hYM
      have hbdry_aux : ∀ n : ℕ, 1 ≤ n →
          |moebiusSum n * (Real.log (n : ℝ) / (n : ℝ))| ≤ C₀ * (2 / c) * (n : ℝ) ^ (-(c / 2)) := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        rw [abs_mul, abs_of_nonneg (div_nonneg (Real.log_nonneg hn1) hn_pos.le)]
        have h1 := hM_bound (n : ℝ) hn1
        rw [Nat.floor_natCast] at h1
        have hlogn := log_le_inv_mul_rpow hn1 (half_pos hc_pos)
        calc |moebiusSum n| * (Real.log (n : ℝ) / (n : ℝ))
            ≤ (C₀ * (n : ℝ) ^ (1 - c)) * (((1 / (c / 2)) * (n : ℝ) ^ (c / 2)) / (n : ℝ)) := by gcongr
          _ = C₀ * (2 / c) * ((n : ℝ) ^ (1 - c) * (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-(1 : ℝ))) := by
              rw [Real.rpow_neg_one]; ring
          _ = C₀ * (2 / c) * (n : ℝ) ^ (-(c / 2)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; ring
      have hM_bd := hbdry_aux M (hY.trans hMY)
      have hY_bd := hbdry_aux Y hY
      have hInt_bd : |∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * ((1 - Real.log t) * t ^ (-(2 : ℝ)))| ≤
          (C₀ * (1 + 2 / c) * (2 / c)) * (Y : ℝ) ^ (-(c / 2)) := by
        have hdom_int : IntervalIntegrable
            (fun t : ℝ => (C₀ * (1 + 2 / c)) * t ^ (-1 - c / 2)) volume (Y : ℝ) (M : ℝ) := by
          refine (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_).intervalIntegrable.const_mul _
          rw [Set.uIcc_of_le hYM] at ht; simp only [id_eq]; linarith [ht.1, hY_pos]
        have hpt : ∀ t ∈ Set.Ioc (Y : ℝ) (M : ℝ),
            ‖moebiusSum ⌊t⌋₊ * ((1 - Real.log t) * t ^ (-(2 : ℝ)))‖ ≤
              (C₀ * (1 + 2 / c)) * t ^ (-1 - c / 2) := by
          intro t ht
          have ht1 : 1 ≤ t := hY1.trans ht.1.le
          have ht_pos : 0 < t := zero_lt_one.trans_le ht1
          have h1log : |1 - Real.log t| ≤ (1 + 2 / c) * t ^ (c / 2) := by
            have htri : |1 - Real.log t| ≤ 1 + Real.log t := by
              calc |1 - Real.log t| ≤ |1| + |Real.log t| := abs_sub _ _
                _ = 1 + Real.log t := by rw [abs_one, abs_of_nonneg (Real.log_nonneg ht1)]
            have hlog := log_le_inv_mul_rpow ht1 (half_pos hc_pos)
            have htge : (1 : ℝ) ≤ t ^ (c / 2) := Real.one_le_rpow ht1 (half_pos hc_pos).le
            have hinv : 1 / (c / 2) = 2 / c := by ring
            rw [hinv] at hlog
            linarith
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
          calc |moebiusSum ⌊t⌋₊| * (|1 - Real.log t| * t ^ (-(2 : ℝ)))
              ≤ (C₀ * t ^ (1 - c)) * (((1 + 2 / c) * t ^ (c / 2)) * t ^ (-(2 : ℝ))) := by
                gcongr; exact hM_bound t ht1
            _ = (C₀ * (1 + 2 / c)) * (t ^ (1 - c) * t ^ (c / 2) * t ^ (-(2 : ℝ))) := by ring
            _ = (C₀ * (1 + 2 / c)) * t ^ (-1 - c / 2) := by
                rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 2; ring
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hYM (ae_of_all _ hpt) hdom_int
        rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h1
        have hne : (-1 - c / 2) ≠ -1 := by linarith
        have h0not : (0 : ℝ) ∉ Set.uIcc (Y : ℝ) (M : ℝ) := by
          rw [Set.uIcc_of_le hYM]; intro h0; linarith [h0.1, hY_pos]
        rw [integral_rpow (Or.inr ⟨hne, h0not⟩)] at h1
        have hden : -1 - c / 2 + 1 = -(c / 2) := by ring
        rw [hden, div_neg, sub_div, neg_sub] at h1
        have hM_nn : 0 ≤ (M : ℝ) ^ (-(c / 2)) / (c / 2) :=
          div_nonneg (Real.rpow_nonneg hM_pos.le _) (half_pos hc_pos).le
        calc |∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * ((1 - Real.log t) * t ^ (-(2 : ℝ)))|
            ≤ (C₀ * (1 + 2 / c)) * ((Y : ℝ) ^ (-(c / 2)) / (c / 2) - (M : ℝ) ^ (-(c / 2)) / (c / 2)) := h1
          _ ≤ (C₀ * (1 + 2 / c)) * ((Y : ℝ) ^ (-(c / 2)) / (c / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (C₀ * (1 + 2 / c) * (2 / c)) * (Y : ℝ) ^ (-(c / 2)) := by ring
      change |moebiusSum M * (Real.log (M : ℝ) / (M : ℝ)) -
          moebiusSum Y * (Real.log (Y : ℝ) / (Y : ℝ)) -
          ∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * ((1 - Real.log t) * t ^ (-(2 : ℝ)))| ≤ _
      have htri1 := abs_sub (moebiusSum M * (Real.log (M : ℝ) / (M : ℝ)) -
          moebiusSum Y * (Real.log (Y : ℝ) / (Y : ℝ)))
          (∫ t in (Y : ℝ)..(M : ℝ), moebiusSum ⌊t⌋₊ * ((1 - Real.log t) * t ^ (-(2 : ℝ))))
      have htri2 := abs_sub (moebiusSum M * (Real.log (M : ℝ) / (M : ℝ)))
          (moebiusSum Y * (Real.log (Y : ℝ) / (Y : ℝ)))
      have hcoeff : C₀ * (2 / c) * (Y : ℝ) ^ (-(c / 2)) +
          C₀ * (1 + 2 / c) * (2 / c) * (Y : ℝ) ^ (-(c / 2)) =
          C₀ * (2 / c + 2 / c + 4 / c ^ 2) * (Y : ℝ) ^ (-(c / 2)) := by ring
      linarith
    have hrhs_lim : Tendsto (fun M : ℕ =>
        C₀ * (2 / c) * (M : ℝ) ^ (-(c / 2)) +
          C₀ * (2 / c + 2 / c + 4 / c ^ 2) * (Y : ℝ) ^ (-(c / 2)))
        atTop (𝓝 (C₀ * (2 / c + 2 / c + 4 / c ^ 2) * (Y : ℝ) ^ (-(c / 2)))) := by
      have h0 : Tendsto (fun M : ℕ => C₀ * (2 / c) * (M : ℝ) ^ (-(c / 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (half_pos hc_pos)).comp
          tendsto_natCast_atTop_atTop).const_mul (C₀ * (2 / c))
      simpa using h0.add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hdiff_lim hrhs_lim hstep
  refine ⟨hbound1.trans ?_, hbound2.trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY_pos.le _)
    have h1 : 0 < C₀ * (3 / c) := by positivity
    have h2 : 0 < C₀ * (4 / c ^ 2) := by positivity
    have hdiff : C - C₀ * (1 + 1 / c) = C₀ * (3 / c) + C₀ * (4 / c ^ 2) := by dsimp [C]; ring
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY_pos.le _)
    have hdiff : C - C₀ * (2 / c + 2 / c + 4 / c ^ 2) = C₀ := by dsimp [C]; ring
    linarith

/-- Infinite smooth-reciprocal Rankin tail bound: for `z ≥ 3` and `Y > 0`,
`0 ≤ (sieveV z)⁻¹ - ∑_{a ≤ ⌊Y⌋₊, isSmooth z a} 1 / a ≤ 10000 * (log(2z))^3 * exp(-log Y / log z)`. -/
theorem smooth_inv_sub_sieveV_inv_bound {z : ℕ} (hz : 3 ≤ z) {Y : ℝ} (hY : 0 < Y) :
    0 ≤ (sieveV z)⁻¹ - ∑ a ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z), (1 : ℝ) / (a : ℝ) ∧
    (sieveV z)⁻¹ - ∑ a ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z), (1 : ℝ) / (a : ℝ) ≤
      10000 * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log Y) / Real.log (z : ℝ)) := by
  have hle : ∑ a ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z), (1 : ℝ) / (a : ℝ) ≤ (sieveV z)⁻¹ := by
    calc ∑ a ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z), (1 : ℝ) / (a : ℝ)
        ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          sum_smooth_inv_le z ⌊Y⌋₊
      _ = (sieveV z)⁻¹ := by unfold sieveV; rw [Finset.prod_inv_distrib]
  refine ⟨by linarith, ?_⟩
  -- Use `HasSum` for `Nat.factoredNumbers (Icc 2 z)` to `∏_{p ≤ z} (1 - 1/p)⁻¹ = (sieveV z)⁻¹`.
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-(1 : ℝ))
      map_one' := by simp
      map_mul' := fun m n => by push_cast; exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n) }
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  obtain ⟨_, hhasSum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hnorm (Finset.Icc 2 z)
  have hprod_eq : ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - f p)⁻¹ = (sieveV z)⁻¹ := by
    unfold sieveV
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [f, Real.rpow_neg_one, one_div]
  rw [hprod_eq] at hhasSum
  set S_Y := ∑ a ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z), (1 : ℝ) / (a : ℝ)
  set T_Y := 10000 * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log Y) / Real.log (z : ℝ))
  suffices htsum_le : (sieveV z)⁻¹ ≤ S_Y + T_Y by linarith
  -- Show every finite partial sum over `s : Finset (Nat.factoredNumbers (Icc 2 z))` is `≤ S_Y + T_Y`.
  refine le_of_tendsto hhasSum (Eventually.of_forall fun s => ?_)
  let M : ℕ := max ⌊Y⌋₊ (s.sup Subtype.val)
  let F_M := (Finset.Icc 1 M).filter (isSmooth z)
  have hs_le_FM : ∑ m ∈ s, f m ≤ ∑ a ∈ F_M, (1 : ℝ) / (a : ℝ) := by
    let g : Nat.factoredNumbers (Finset.Icc 2 z) → ℕ := Subtype.val
    have hinj : Set.InjOn g (s : Set _) := fun _ _ _ _ h => Subtype.ext h
    have hsub : s.image g ⊆ F_M := by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
      have hsm : isSmooth z m.1 := isSmooth_iff_mem_factoredNumbers.mpr m.2
      have hleM : m.1 ≤ M := le_trans (Finset.le_sup (f := Subtype.val) hm) (le_max_right _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hleM⟩, hsm⟩
    calc ∑ m ∈ s, f m = ∑ m ∈ s, (1 : ℝ) / (g m : ℝ) :=
          Finset.sum_congr rfl fun m _ => by simp [f, g, Real.rpow_neg_one, one_div]
      _ = ∑ a ∈ s.image g, (1 : ℝ) / (a : ℝ) :=
          (Finset.sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ a ∈ F_M, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  -- Split `F_M` into `a ≤ ⌊Y⌋₊` and `Y < a`.
  have hsplit : F_M = (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z) ∪
      (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)) := by
    ext a
    simp only [F_M, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha1, haM⟩, hsm⟩
      by_cases haY : a ≤ ⌊Y⌋₊
      · exact Or.inl ⟨⟨ha1, haY⟩, hsm⟩
      · have hlt : Y < (a : ℝ) := (Nat.floor_lt hY.le).mp (by omega)
        exact Or.inr ⟨⟨ha1, haM⟩, hsm, hlt⟩
    · rintro (⟨⟨ha1, haY⟩, hsm⟩ | ⟨⟨ha1, haM⟩, hsm, _⟩)
      · exact ⟨⟨ha1, haY.trans (le_max_left _ _)⟩, hsm⟩
      · exact ⟨⟨ha1, haM⟩, hsm⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z))
      ((Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ))) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have hle' : (a : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have hlt' : Y < (a : ℝ) := (Finset.mem_filter.mp h2).2.2
    linarith
  calc ∑ m ∈ s, f m ≤ ∑ a ∈ F_M, (1 : ℝ) / (a : ℝ) := hs_le_FM
    _ = S_Y + ∑ a ∈ (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)), (1 : ℝ) / (a : ℝ) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ S_Y + T_Y := by gcongr; exact rankin_smooth_tail hz hY

/-- Convolution identity for weighted sums over `Icc 1 U` of `μ(d) * R_z(d) * f(d)`:
`∑_{d=1}^U μ(d) R_z(d) f(d) = ∑_{a ≤ U, isSmooth z a} ∑_{k=1}^{U / a} μ(k) f(a * k)`. -/
private lemma sum_rough_moebius_conv_eq (z U : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * f d =
      ∑ a ∈ (Finset.Icc 1 U).filter (isSmooth z),
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * f (a * k) := by
  have h1 : ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * f d =
      ∑ d ∈ Finset.Icc 1 U,
        ∑ a ∈ d.divisors.filter (isSmooth z), ((ArithmeticFunction.moebius (d / a) : ℤ) : ℝ) * f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [moebius_mul_rough_eq_conv (Finset.mem_Icc.mp hd).1, Finset.sum_mul]
  rw [h1]
  let L := (Finset.Icc 1 U).sigma (fun d => d.divisors.filter (isSmooth z))
  let R := ((Finset.Icc 1 U).filter (isSmooth z)).sigma (fun a => Finset.Icc 1 (U / a))
  rw [← Finset.sum_sigma (Finset.Icc 1 U) (fun d => d.divisors.filter (isSmooth z))
        (fun p => ((ArithmeticFunction.moebius (p.1 / p.2) : ℤ) : ℝ) * f p.1),
      ← Finset.sum_sigma ((Finset.Icc 1 U).filter (isSmooth z)) (fun a => Finset.Icc 1 (U / a))
        (fun q => ((ArithmeticFunction.moebius q.2 : ℤ) : ℝ) * f (q.1 * q.2))]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨d, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    have ha_pos : 0 < a := hp.2.2.1
    have ha_le_d : a ≤ d := Nat.le_of_dvd hp.1.1 hp.2.1.1
    have hk_pos : 1 ≤ d / a := Nat.div_pos ha_le_d ha_pos
    have hk_le : d / a ≤ U / a := Nat.div_le_div_right hp.1.2
    exact ⟨⟨⟨ha_pos, ha_le_d.trans hp.1.2⟩, hp.2.2⟩, hk_pos, hk_le⟩
  · intro ⟨d₁, a₁⟩ hp₁ ⟨d₂, a₂⟩ hp₂ heq
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨rfl, hdiv⟩ := heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
    have hd : d₁ = d₂ := by
      calc d₁ = a₁ * (d₁ / a₁) := (Nat.mul_div_cancel' hp₁.2.1.1).symm
        _ = a₁ * (d₂ / a₁) := by rw [hdiv]
        _ = d₂ := Nat.mul_div_cancel' hp₂.2.1.1
    subst hd; rfl
  · intro ⟨a, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hq
    have ha_pos : 0 < a := hq.1.2.1
    have hak_le : a * k ≤ U := by
      calc a * k ≤ a * (U / a) := Nat.mul_le_mul_left a hq.2.2
        _ ≤ U := Nat.mul_div_le U a
    have hak_pos : 1 ≤ a * k := Nat.mul_pos ha_pos hq.2.1
    refine ⟨⟨a * k, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hak_pos, hak_le⟩, ⟨dvd_mul_right a k, by omega⟩, hq.1.2⟩
    · simp only [Nat.mul_div_cancel_left k ha_pos]
  · intro ⟨d, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1.1]

/-- **Rough Möbius Reciprocal Sum Bound** via `μ R_z = 1_{smooth} * μ` + Rankin tail:
under `QRH σ₀`, letting `c = (1 - (1 + σ₀) / 2) / 2 > 0`, there exists `C > 0` such that
for all `z ≥ 3` and `U ≥ 4`:
`|∑_{d=1}^U μ(d) R_z(d) / d| ≤ C * ((1 + log U) * (log(2z))^3 * exp(-log U / (2 log z)) + log(2z) * U^(-c/2))`. -/
theorem qrh_rough_moebius_inv_sum_bound {σ₀ : ℝ} (hQRH : QRH σ₀) :
    let c : ℝ := (1 - (1 + σ₀) / 2) / 2
    ∃ C > 0, ∀ (z U : ℕ), 3 ≤ z → 4 ≤ U →
      |∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)| ≤
        C * ((1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
              Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2))) := by
  intro c
  have hc_pos : 0 < c := by dsimp [c]; linarith [hQRH.2.1]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := qrh_moebius_tail_bounds hQRH
  set C : ℝ := max (4 * C₁ * (2 : ℝ) ^ c) 10000
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC_pos, fun z U hz hU => ?_⟩
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  set Y : ℝ := Real.sqrt (U : ℝ)
  have hY_ge2 : 2 ≤ Y := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hU)
  have hY_pos : 0 < Y := by linarith
  have hconv : ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) =
      ∑ a ∈ (Finset.Icc 1 U).filter (isSmooth z),
        ((1 : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) := by
    have h := sum_rough_moebius_conv_eq z U (fun d => (1 : ℝ) / (d : ℝ))
    have hL : ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * ((1 : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) :=
      Finset.sum_congr rfl fun d _ => by ring
    rw [← hL, h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [hconv]
  -- Split `a` into `a ≤ Y` and `Y < a`.
  let S : Finset ℕ := (Finset.Icc 1 U).filter (isSmooth z)
  let S_lo : Finset ℕ := S.filter (fun a : ℕ => (a : ℝ) ≤ Y)
  let S_hi : Finset ℕ := S.filter (fun a : ℕ => Y < (a : ℝ))
  have hsplit : ∑ a ∈ S, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ) =
      (∑ a ∈ S_lo, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) +
      (∑ a ∈ S_hi, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) := by
    have hnot : S.filter (fun a : ℕ => ¬ (a : ℝ) ≤ Y) = S_hi := by
      congr 1; ext a; simp [not_le]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not S (fun a : ℕ => (a : ℝ) ≤ Y) _).symm
  rw [hsplit]
  -- Bound `S_lo`: `U / a ≥ Y / 2`.
  have hlo : |∑ a ∈ S_lo, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
      4 * C₁ * (2 : ℝ) ^ c * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2)) := by
    have hpt : ∀ a ∈ S_lo,
        |((1 : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
        (C₁ * (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2))) * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_mem := Finset.mem_filter.mp ha
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem.1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
      have hUa_ge_Y : Y ≤ (U : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ ha_pos]
        calc Y * (a : ℝ) ≤ Y * Y := mul_le_mul_of_nonneg_left ha_mem.2 hY_pos.le
          _ = (U : ℝ) := Real.mul_self_sqrt hU_pos.le
      have hdiv_ge : Y / 2 ≤ ((U / a : ℕ) : ℝ) := by
        have hlt : (U : ℝ) / (a : ℝ) - 1 < ((U / a : ℕ) : ℝ) := by
          have h1 : (U : ℝ) < (((U / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
            have hnat : U < (U / a + 1) * a := by
              have := Nat.div_add_mod U a
              have := Nat.mod_lt U ha_Icc.1
              nlinarith
            exact_mod_cast hnat
          have h2 : (U : ℝ) / (a : ℝ) < ((U / a : ℕ) : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr h1
          linarith
        linarith
      have hUa_ge1 : 1 ≤ U / a := by
        have : (1 : ℝ) ≤ ((U / a : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      have htail := (hC₁ (U / a) hUa_ge1).1
      have hpow_le : ((U / a : ℕ) : ℝ) ^ (-c) ≤ (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2)) := by
        calc ((U / a : ℕ) : ℝ) ^ (-c)
            ≤ (Y / 2) ^ (-c) := Real.rpow_le_rpow_of_nonpos (by linarith) hdiv_ge (by linarith)
          _ = Y ^ (-c) / (2 : ℝ) ^ (-c) := Real.div_rpow hY_pos.le (by norm_num) (-c)
          _ = (2 : ℝ) ^ c * ((U : ℝ) ^ (1 / 2 : ℝ)) ^ (-c) := by
              dsimp only [Y]
              rw [Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
          _ = (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2)) := by
              rw [← Real.rpow_mul hU_pos.le]; congr 2; ring
      rw [abs_mul, abs_of_pos (one_div_pos.mpr ha_pos)]
      calc ((1 : ℝ) / (a : ℝ)) * |∑ k ∈ Finset.Icc 1 (U / a),
              ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)|
          ≤ ((1 : ℝ) / (a : ℝ)) * (C₁ * ((2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2)))) :=
            mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le))
              (by positivity)
        _ = (C₁ * (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2))) * ((1 : ℝ) / (a : ℝ)) := by ring
    have hsum_inv : ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) ≤ 4 * Real.log (2 * (z : ℝ)) := by
      calc ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := sum_smooth_inv_le z U
        _ ≤ 4 * Real.log (2 * (z : ℝ)) := prod_one_sub_prime_inv_inv_le (by omega)
    calc |∑ a ∈ S_lo, _|
        ≤ ∑ a ∈ S_lo, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_lo, (C₁ * (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2))) * ((1 : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (C₁ * (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2))) * ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C₁ * (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2))) * (4 * Real.log (2 * (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 4 * C₁ * (2 : ℝ) ^ c * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2)) := by ring
  -- Bound `S_hi`: Rankin smooth tail.
  have hhi : |∑ a ∈ S_hi, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
      10000 * (1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
        Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by
    have hpt : ∀ a ∈ S_hi,
        |((1 : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
        (1 + Real.log (U : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
      rw [abs_mul, abs_of_pos (one_div_pos.mpr ha_pos)]
      have hinner : |∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
          1 + Real.log (U : ℝ) := by
        calc |∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 (U / a), |((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 (U / a), (1 : ℝ) / (k : ℝ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              rw [abs_div, abs_of_pos hk_pos]
              exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) hk_pos.le
          _ ≤ ∑ k ∈ Finset.Icc 1 U, (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self U a))
                fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (U : ℝ) := harmonic_sum_le_one_add_log (by omega)
      calc ((1 : ℝ) / (a : ℝ)) * |_| ≤ ((1 : ℝ) / (a : ℝ)) * (1 + Real.log (U : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (1 + Real.log (U : ℝ)) * ((1 : ℝ) / (a : ℝ)) := mul_comm _ _
    have hS_hi_eq : S_hi = (Finset.Icc 1 U).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)) := by
      ext a; simp only [S_hi, S, Finset.mem_filter]; tauto
    have hlogY : -(Real.log Y) / Real.log (z : ℝ) = -(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)) := by
      dsimp [Y]; rw [Real.log_sqrt hU_pos.le]; ring
    have hrank := rankin_smooth_tail (M := U) hz hY_pos
    rw [← hS_hi_eq, hlogY] at hrank
    have h1logU : 0 ≤ 1 + Real.log (U : ℝ) := by
      linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega) : (1 : ℝ) ≤ U)]
    calc |∑ a ∈ S_hi, _|
        ≤ ∑ a ∈ S_hi, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_hi, (1 + Real.log (U : ℝ)) * ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 + Real.log (U : ℝ)) * ∑ a ∈ S_hi, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + Real.log (U : ℝ)) * (10000 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrank h1logU
      _ = 10000 * (1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by ring
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  have h1logU_nn : 0 ≤ 1 + Real.log (U : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega) : (1 : ℝ) ≤ U)]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ 4 * C₁ * (2 : ℝ) ^ c * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2)) +
          10000 * (1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := add_le_add hlo hhi
    _ ≤ C * (Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2))) +
          C * ((1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)))) := by
        have hC1 : 4 * C₁ * (2 : ℝ) ^ c ≤ C := le_max_left _ _
        have hC2 : (10000 : ℝ) ≤ C := le_max_right _ _
        have ha : 4 * C₁ * (2 : ℝ) ^ c * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2)) ≤
            C * (Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2))) := by
          rw [mul_assoc (4 * C₁ * (2 : ℝ) ^ c)]
          exact mul_le_mul_of_nonneg_right hC1 (by positivity)
        have hb : 10000 * (1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
              Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) ≤
            C * ((1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
              Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)))) := by
          rw [mul_assoc 10000, mul_assoc 10000]
          exact mul_le_mul_of_nonneg_right hC2 (by positivity)
        linarith
    _ = C * ((1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
              Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2))) := by ring

/-- **Rough Möbius Log-Reciprocal Sum Bound** via `μ R_z = 1_{smooth} * μ` + Rankin tail:
under `QRH σ₀`, letting `c = (1 - (1 + σ₀) / 2) / 2 > 0`, there exists `C > 0` such that
for all `z ≥ 3` and `U ≥ 4`:
`|(∑_{d=1}^U μ(d) R_z(d) log(d) / d) + (sieveV z)⁻¹| ≤ C * ((1 + log U)^2 * (log(2z))^3 * exp(-log U / (2 log z)) + (1 + log U) * log(2z) * U^(-c/4))`. -/
theorem qrh_rough_moebius_log_inv_sum_bound {σ₀ : ℝ} (hQRH : QRH σ₀) :
    let c : ℝ := (1 - (1 + σ₀) / 2) / 2
    ∃ C > 0, ∀ (z U : ℕ), 3 ≤ z → 4 ≤ U →
      |(∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) +
          (sieveV z)⁻¹| ≤
        C * ((1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
              Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) +
            (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4))) := by
  intro c
  have hc_pos : 0 < c := by dsimp [c]; linarith [hQRH.2.1]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := qrh_moebius_tail_bounds hQRH
  set C : ℝ := max (8 * C₁ * (2 : ℝ) ^ c) 30000
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC_pos, fun z U hz hU => ?_⟩
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg hU1
  have h1logU_ge1 : 1 ≤ 1 + Real.log (U : ℝ) := by linarith
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  set Y : ℝ := Real.sqrt (U : ℝ)
  have hY_ge2 : 2 ≤ Y := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hU)
  have hY_pos : 0 < Y := by linarith
  have hlogY : -(Real.log Y) / Real.log (z : ℝ) = -(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)) := by
    dsimp [Y]; rw [Real.log_sqrt hU_pos.le]; ring
  -- Expand via `moebius_mul_rough_eq_conv` and `log (a * k) = log a + log k`.
  let S : Finset ℕ := (Finset.Icc 1 U).filter (isSmooth z)
  let S_lo : Finset ℕ := S.filter (fun a : ℕ => (a : ℝ) ≤ Y)
  let S_hi : Finset ℕ := S.filter (fun a : ℕ => Y < (a : ℝ))
  have hconv :
      (∑ d ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) =
      (∑ a ∈ S, (Real.log (a : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) +
      (∑ a ∈ S, ((1 : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a),
            ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) := by
    have h := sum_rough_moebius_conv_eq z U (fun d => Real.log (d : ℝ) / (d : ℝ))
    have hL : ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * (Real.log (d : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ) :=
      Finset.sum_congr rfl fun d _ => by ring
    rw [← hL, h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_pos : (0 : ℝ) < (a : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    push_cast
    rw [Real.log_mul ha_pos.ne' hk_pos.ne']
    ring
  -- Helper for `a ∈ S_lo`: `U / a ≥ Y / 2` and `1 ≤ U / a`.
  have hUa_lo : ∀ a ∈ S_lo, 1 ≤ U / a ∧ Y / 2 ≤ ((U / a : ℕ) : ℝ) := by
    intro a ha
    have ha_mem := Finset.mem_filter.mp ha
    have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem.1).1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
    have hUa_ge_Y : Y ≤ (U : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      calc Y * (a : ℝ) ≤ Y * Y := mul_le_mul_of_nonneg_left ha_mem.2 hY_pos.le
        _ = (U : ℝ) := Real.mul_self_sqrt hU_pos.le
    have hdiv_ge : Y / 2 ≤ ((U / a : ℕ) : ℝ) := by
      have h1 : (U : ℝ) < (((U / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
        have hnat : U < (U / a + 1) * a := by
          have := Nat.div_add_mod U a; have := Nat.mod_lt U ha_Icc.1; nlinarith
        exact_mod_cast hnat
      have h2 : (U : ℝ) / (a : ℝ) < ((U / a : ℕ) : ℝ) + 1 := (div_lt_iff₀ ha_pos).mpr h1
      linarith
    exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ ((U / a : ℕ) : ℝ) by linarith), hdiv_ge⟩
  have hsum_S_lo_inv : ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) ≤ 4 * Real.log (2 * (z : ℝ)) := by
    calc ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ S, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := sum_smooth_inv_le z U
      _ ≤ 4 * Real.log (2 * (z : ℝ)) := prod_one_sub_prime_inv_inv_le (by omega)
  have hrank_Shi : ∑ a ∈ S_hi, (1 : ℝ) / (a : ℝ) ≤
      10000 * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by
    have hS_hi_eq : S_hi = (Finset.Icc 1 U).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)) := by
      ext a; simp only [S_hi, S, Finset.mem_filter]; tauto
    rw [hS_hi_eq, ← hlogY]
    exact rankin_smooth_tail (M := U) hz hY_pos
  -- Notice `S_lo = (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z)`.
  have hS_lo_eq : S_lo = (Finset.Icc 1 ⌊Y⌋₊).filter (isSmooth z) := by
    ext a
    simp only [S_lo, S, Finset.mem_filter, Finset.mem_Icc]
    have hY_le_U : Y ≤ (U : ℝ) := by
      have : (U : ℝ) ≤ (U : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq hU_pos.le])
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, hsm⟩, haY⟩
      exact ⟨⟨ha1, Nat.le_floor haY⟩, hsm⟩
    · rintro ⟨⟨ha1, haY⟩, hsm⟩
      have haY' : (a : ℝ) ≤ Y := (Nat.le_floor_iff hY_pos.le).mp haY
      exact ⟨⟨⟨ha1, by exact_mod_cast (haY'.trans hY_le_U)⟩, hsm⟩, haY'⟩
  -- Decompose `(LHS) + (sieveV z)⁻¹` into 4 pieces:
  -- (A) `S_lo` of first sum, (B) `S_hi` of first sum,
  -- (C) `S_lo` of second sum + `∑_{a ∈ S_lo} 1/a`, (D) `S_hi` of second sum, (E) `(sieveV z)⁻¹ - ∑_{a ∈ S_lo} 1/a`.
  have hsplit_sum : ∀ g : ℕ → ℝ, ∑ a ∈ S, g a = (∑ a ∈ S_lo, g a) + ∑ a ∈ S_hi, g a := fun g => by
    have hnot : S.filter (fun a : ℕ => ¬ (a : ℝ) ≤ Y) = S_hi := by
      congr 1; ext a; simp [not_le]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not S (fun a : ℕ => (a : ℝ) ≤ Y) g).symm
  rw [hconv, hsplit_sum (fun a => (Real.log (a : ℝ) / (a : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)),
    hsplit_sum (fun a => ((1 : ℝ) / (a : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ))]
  set A1 := ∑ a ∈ S_lo, (Real.log (a : ℝ) / (a : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)
  set A2 := ∑ a ∈ S_hi, (Real.log (a : ℝ) / (a : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)
  set B1 := ∑ a ∈ S_lo, ((1 : ℝ) / (a : ℝ)) *
      ((∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) + 1)
  set B2 := ∑ a ∈ S_hi, ((1 : ℝ) / (a : ℝ)) *
      ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)
  set E_V := (sieveV z)⁻¹ - ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ)
  have hident :
      (A1 + A2) + ((∑ a ∈ S_lo, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) + B2) +
        (sieveV z)⁻¹ = A1 + A2 + B1 + B2 + E_V := by
    have hB1 : B1 = (∑ a ∈ S_lo, ((1 : ℝ) / (a : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) +
        ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) := by
      dsimp only [B1]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    dsimp only [E_V]; linarith
  rw [hident]
  -- Bound each of A1, A2, B1, B2, E_V.
  have hA1 : |A1| ≤ 4 * C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4)) := by
    have hpt : ∀ a ∈ S_lo,
        |(Real.log (a : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
        (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
      have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha_Icc.1)
      have hloga_le : Real.log (a : ℝ) ≤ 1 + Real.log (U : ℝ) := by
        have := Real.log_le_log ha_pos (by exact_mod_cast ha_Icc.2 : (a : ℝ) ≤ (U : ℝ)); linarith
      obtain ⟨hUa1, hdiv_ge⟩ := hUa_lo a ha
      have htail := (hC₁ (U / a) hUa1).1
      have hpow_le : ((U / a : ℕ) : ℝ) ^ (-c) ≤ (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4)) := by
        calc ((U / a : ℕ) : ℝ) ^ (-c)
            ≤ (Y / 2) ^ (-c) := Real.rpow_le_rpow_of_nonpos (by linarith) hdiv_ge (by linarith)
          _ = (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 2)) := by
              dsimp only [Y]
              rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hU_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                div_inv_eq_mul, mul_comm]; congr 2; ring
          _ ≤ (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)) (by positivity)
      rw [abs_mul, abs_of_nonneg (div_nonneg hloga_nn ha_pos.le), div_eq_mul_inv]
      calc Real.log (a : ℝ) * (a : ℝ)⁻¹ * |∑ k ∈ Finset.Icc 1 (U / a), _|
          ≤ (1 + Real.log (U : ℝ)) * (a : ℝ)⁻¹ * (C₁ * ((2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4)))) := by
            gcongr
            exact htail.trans (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le)
        _ = (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ((1 : ℝ) / (a : ℝ)) := by
            rw [one_div]; ring
    calc |A1| ≤ ∑ a ∈ S_lo, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_lo, (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ((1 : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * (4 * Real.log (2 * (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_S_lo_inv (by positivity)
      _ = 4 * C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4)) := by ring
  have hB1 : |B1| ≤ 4 * C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4)) := by
    have hpt : ∀ a ∈ S_lo,
        |((1 : ℝ) / (a : ℝ)) *
          ((∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)) + 1)| ≤
        (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
      obtain ⟨hUa1, hdiv_ge⟩ := hUa_lo a ha
      have htail := (hC₁ (U / a) hUa1).2
      have hpow_le : ((U / a : ℕ) : ℝ) ^ (-(c / 2)) ≤ (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4)) := by
        calc ((U / a : ℕ) : ℝ) ^ (-(c / 2))
            ≤ (Y / 2) ^ (-(c / 2)) := Real.rpow_le_rpow_of_nonpos (by linarith) hdiv_ge (by linarith)
          _ = (2 : ℝ) ^ (c / 2) * (U : ℝ) ^ (-(c / 4)) := by
              dsimp only [Y]
              rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hU_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                div_inv_eq_mul, mul_comm]; congr 2; ring
          _ ≤ (2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4)) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
      rw [abs_mul, abs_of_pos (one_div_pos.mpr ha_pos)]
      calc ((1 : ℝ) / (a : ℝ)) * |_ + 1|
          ≤ ((1 : ℝ) / (a : ℝ)) * (C₁ * ((2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4))) * 1) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left hpow_le hC₁_pos.le))
              (by positivity)
        _ ≤ ((1 : ℝ) / (a : ℝ)) * (C₁ * ((2 : ℝ) ^ c * (U : ℝ) ^ (-(c / 4))) * (1 + Real.log (U : ℝ))) := by
            gcongr
        _ = (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ((1 : ℝ) / (a : ℝ)) := by ring
    calc |B1| ≤ ∑ a ∈ S_lo, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_lo, (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ((1 : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * ∑ a ∈ S_lo, (1 : ℝ) / (a : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * (U : ℝ) ^ (-(c / 4))) * (4 * Real.log (2 * (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_S_lo_inv (by positivity)
      _ = 4 * C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4)) := by ring
  have hA2 : |A2| ≤ 10000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
      Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by
    have hpt : ∀ a ∈ S_hi,
        |(Real.log (a : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
        (1 + Real.log (U : ℝ)) ^ 2 * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
      have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha_Icc.1)
      have hloga_le : Real.log (a : ℝ) ≤ 1 + Real.log (U : ℝ) := by
        have := Real.log_le_log ha_pos (by exact_mod_cast ha_Icc.2 : (a : ℝ) ≤ (U : ℝ)); linarith
      have hinner : |∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| ≤
          1 + Real.log (U : ℝ) := by
        calc |_| ≤ ∑ k ∈ Finset.Icc 1 (U / a), |((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 (U / a), (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum fun k hk => by
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              rw [abs_div, abs_of_pos hk_pos]
              exact div_le_div_of_nonneg_right (abs_moebius_real_le_one k) hk_pos.le
          _ ≤ ∑ k ∈ Finset.Icc 1 U, (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self U a))
                fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (U : ℝ) := harmonic_sum_le_one_add_log (by omega)
      rw [abs_mul, abs_of_nonneg (div_nonneg hloga_nn ha_pos.le), div_eq_mul_inv]
      calc Real.log (a : ℝ) * (a : ℝ)⁻¹ * |_|
          ≤ (1 + Real.log (U : ℝ)) * (a : ℝ)⁻¹ * (1 + Real.log (U : ℝ)) := by gcongr
        _ = (1 + Real.log (U : ℝ)) ^ 2 * ((1 : ℝ) / (a : ℝ)) := by rw [one_div]; ring
    calc |A2| ≤ ∑ a ∈ S_hi, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_hi, (1 + Real.log (U : ℝ)) ^ 2 * ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 + Real.log (U : ℝ)) ^ 2 * ∑ a ∈ S_hi, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + Real.log (U : ℝ)) ^ 2 * (10000 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrank_Shi (by positivity)
      _ = 10000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by ring
  have hB2 : |B2| ≤ 10000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
      Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by
    have hpt : ∀ a ∈ S_hi,
        |((1 : ℝ) / (a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (U / a), ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)| ≤
        (1 + Real.log (U : ℝ)) ^ 2 * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      have ha_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_Icc.1
      have hinner : |∑ k ∈ Finset.Icc 1 (U / a),
            ((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)| ≤
          (1 + Real.log (U : ℝ)) ^ 2 := by
        calc |_| ≤ ∑ k ∈ Finset.Icc 1 (U / a),
              |((ArithmeticFunction.moebius k : ℤ) : ℝ) * Real.log (k : ℝ) / (k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 (U / a), (1 + Real.log (U : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              have hkU : k ≤ U := (Finset.mem_Icc.mp hk).2.trans (Nat.div_le_self U a)
              have hlogk : Real.log (k : ℝ) ≤ 1 + Real.log (U : ℝ) := by
                have := Real.log_le_log hk_pos (by exact_mod_cast hkU : (k : ℝ) ≤ (U : ℝ)); linarith
              rw [abs_div, abs_mul, abs_of_pos hk_pos, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)),
                div_eq_mul_inv, mul_one_div, div_eq_mul_inv]
              calc |((ArithmeticFunction.moebius k : ℤ) : ℝ)| * Real.log (k : ℝ) * (k : ℝ)⁻¹
                  ≤ 1 * (1 + Real.log (U : ℝ)) * (k : ℝ)⁻¹ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul (abs_moebius_real_le_one k) hlogk
                        (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)) zero_le_one)
                      (inv_nonneg.mpr hk_pos.le)
                _ = (1 + Real.log (U : ℝ)) * (k : ℝ)⁻¹ := by ring
          _ = (1 + Real.log (U : ℝ)) * ∑ k ∈ Finset.Icc 1 (U / a), (1 : ℝ) / (k : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (1 + Real.log (U : ℝ)) * ∑ k ∈ Finset.Icc 1 U, (1 : ℝ) / (k : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self U a))
                  fun _ _ _ => by positivity) (by linarith)
          _ ≤ (1 + Real.log (U : ℝ)) * (1 + Real.log (U : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log (by omega)) (by linarith)
          _ = (1 + Real.log (U : ℝ)) ^ 2 := (sq _).symm
      rw [abs_mul, abs_of_pos (one_div_pos.mpr ha_pos)]
      calc ((1 : ℝ) / (a : ℝ)) * |_| ≤ ((1 : ℝ) / (a : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = (1 + Real.log (U : ℝ)) ^ 2 * ((1 : ℝ) / (a : ℝ)) := mul_comm _ _
    calc |B2| ≤ ∑ a ∈ S_hi, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ S_hi, (1 + Real.log (U : ℝ)) ^ 2 * ((1 : ℝ) / (a : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 + Real.log (U : ℝ)) ^ 2 * ∑ a ∈ S_hi, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + Real.log (U : ℝ)) ^ 2 * (10000 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrank_Shi (by positivity)
      _ = 10000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by ring
  have hEV : |E_V| ≤ 10000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
      Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by
    have ⟨hnn, hle⟩ := smooth_inv_sub_sieveV_inv_bound hz hY_pos
    rw [← hS_lo_eq] at hnn hle
    rw [hlogY] at hle
    change 0 ≤ E_V at hnn
    change E_V ≤ _ at hle
    rw [abs_of_nonneg hnn]
    have hsq : (1 : ℝ) ≤ (1 + Real.log (U : ℝ)) ^ 2 := by nlinarith only [h1logU_ge1]
    calc E_V ≤ 10000 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := hle
      _ = 10000 * 1 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by ring
      _ ≤ 10000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
            Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) := by gcongr
  have htri : |A1 + A2 + B1 + B2 + E_V| ≤ |A1| + |A2| + |B1| + |B2| + |E_V| := by
    calc |A1 + A2 + B1 + B2 + E_V| ≤ |A1 + A2 + B1 + B2| + |E_V| := abs_add_le _ _
      _ ≤ (|A1 + A2 + B1| + |B2|) + |E_V| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|A1 + A2| + |B1|) + |B2|) + |E_V| := add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ (((|A1| + |A2|) + |B1|) + |B2|) + |E_V| :=
          add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = |A1| + |A2| + |B1| + |B2| + |E_V| := by ring
  have hC1 : 8 * C₁ * (2 : ℝ) ^ c ≤ C := le_max_left _ _
  have hC2 : (30000 : ℝ) ≤ C := le_max_right _ _
  have hpow_part : 8 * C₁ * (2 : ℝ) ^ c * (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) *
        (U : ℝ) ^ (-(c / 4)) ≤
      C * ((1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4))) := by
    rw [mul_assoc (8 * C₁ * (2 : ℝ) ^ c), mul_assoc (8 * C₁ * (2 : ℝ) ^ c)]
    exact mul_le_mul_of_nonneg_right hC1 (by positivity)
  have hexp_part : 30000 * (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
        Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) ≤
      C * ((1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
        Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ)))) := by
    rw [mul_assoc 30000, mul_assoc 30000]
    exact mul_le_mul_of_nonneg_right hC2 (by positivity)
  linarith

/-- Truncated Vaughan Type I weight `W_{U,V,z}(t)` from Section 5.2. -/
noncomputable def W_UVz (N z U V : ℕ) (t : ℝ) : ℝ :=
  (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) * Real.log (t / (d : ℝ))) -
  (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
   ∑ ℓ ∈ (Finset.Icc 1 V).filter (fun ℓ => Nat.Coprime ℓ N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
      roughInd z (d * ℓ) / ((d : ℝ) * (ℓ : ℝ)))

/-- Exact derivative of `W_UVz N z U V` at any `t > 0`. -/
lemma hasDerivAt_W_UVz (N z U V : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (W_UVz N z U V)
      ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)) / t) t := by
  unfold W_UVz
  have hsum : HasDerivAt
      (fun u : ℝ => ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) * Real.log (u / (d : ℝ)))
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) / t) t := by
    refine HasDerivAt.fun_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hlog : HasDerivAt (fun u : ℝ => Real.log (u / (d : ℝ))) (1 / t) t := by
      have hdiv := ((hasDerivAt_id' t).div_const (d : ℝ)).log (div_pos ht hd_pos).ne'
      refine hdiv.congr_deriv ?_
      field_simp [ht.ne', hd_pos.ne']
    have hmul := hlog.const_mul (((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ))
    refine hmul.congr_deriv ?_
    ring
  have hsub := hsum.sub_const
    (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
     ∑ ℓ ∈ (Finset.Icc 1 V).filter (fun ℓ => Nat.Coprime ℓ N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        roughInd z (d * ℓ) / ((d : ℝ) * (ℓ : ℝ)))
  rw [← Finset.sum_div] at hsub
  exact hsub

/-- Stripping non-coprime `z`-rough integers:
`∑_{d ≤ U, isRough z d, ¬ Coprime d N} 1 / d ≤ (ω(N) / z) * (1 + log U)`. -/
lemma sum_rough_not_coprime_inv_le {z U N : ℕ} (hz : 1 ≤ z) (hU : 1 ≤ U) (hN : 1 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N), (1 : ℝ) / (d : ℝ) ≤
      ((N.primeFactors.card : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := by
  let S := (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N)
  let P_big := N.primeFactors.filter (fun p => z < p)
  have hcover : ∀ d ∈ S, ∃ p ∈ P_big, p ∣ d := by
    intro d hd
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
    have hg_ne : Nat.gcd d N ≠ 1 := fun h => hd.2.2 (Nat.coprime_iff_gcd_eq_one.mpr h)
    let p := (Nat.gcd d N).minFac
    have hp : p.Prime := Nat.minFac_prime hg_ne
    have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hpz : z < p := hd.2.1.2 p hp hpd
    exact ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hpz⟩, hpd⟩
  have hle_double : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ≤
      ∑ p ∈ P_big, ∑ d ∈ S.filter (p ∣ ·), (1 : ℝ) / (d : ℝ) := by
    calc ∑ d ∈ S, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ S, ∑ p ∈ P_big, if p ∣ d then (1 : ℝ) / (d : ℝ) else 0 := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨p, hp, hpd⟩ := hcover d hd
          calc (1 : ℝ) / (d : ℝ) = (if p ∣ d then (1 : ℝ) / (d : ℝ) else 0) := by simp [hpd]
            _ ≤ ∑ q ∈ P_big, if q ∣ d then (1 : ℝ) / (d : ℝ) else 0 :=
                Finset.single_le_sum (f := fun q => if q ∣ d then (1 : ℝ) / (d : ℝ) else 0)
                  (fun q _ => by split_ifs <;> positivity) hp
      _ = ∑ p ∈ P_big, ∑ d ∈ S, if p ∣ d then (1 : ℝ) / (d : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ P_big, ∑ d ∈ S.filter (p ∣ ·), (1 : ℝ) / (d : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
  have hfiber : ∀ p ∈ P_big, ∑ d ∈ S.filter (p ∣ ·), (1 : ℝ) / (d : ℝ) ≤
      ((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := by
    intro p hp
    have hpz : z < p := (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hmap : (S.filter (p ∣ ·)).image (fun d => d / p) ⊆ Finset.Icc 1 U := by
      intro m hm
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd.1.1.1 hd.2) hp_prime.pos,
        (Nat.div_le_self d p).trans hd.1.1.2⟩
    have hinj : Set.InjOn (fun d => d / p) ((S.filter (p ∣ ·)) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 : p ∣ d₁ := (Finset.mem_filter.mp hd₁).2
      have h2 : p ∣ d₂ := (Finset.mem_filter.mp hd₂).2
      calc d₁ = p * (d₁ / p) := (Nat.mul_div_cancel' h1).symm
        _ = p * (d₂ / p) := by rw [heq]
        _ = d₂ := Nat.mul_div_cancel' h2
    calc ∑ d ∈ S.filter (p ∣ ·), (1 : ℝ) / (d : ℝ)
        = ((1 : ℝ) / (p : ℝ)) * ∑ d ∈ S.filter (p ∣ ·), (1 : ℝ) / ((d / p : ℕ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hpd : p ∣ d := (Finset.mem_filter.mp hd).2
          have hmul : (d : ℝ) = (p : ℝ) * ((d / p : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hpd).symm
          rw [hmul]; ring
      _ = ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ (S.filter (p ∣ ·)).image (fun d => d / p), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ Finset.Icc 1 U, (1 : ℝ) / (m : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity) (by positivity)
      _ ≤ ((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := by
          have h1p : (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / (z : ℝ) :=
            one_div_le_one_div_of_le hz_pos (by exact_mod_cast hpz.le)
          exact mul_le_mul h1p (harmonic_sum_le_one_add_log hU)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  have hP_card : (P_big.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h1logU : 0 ≤ 1 + Real.log (U : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hU : (1 : ℝ) ≤ U)]
  calc ∑ d ∈ S, (1 : ℝ) / (d : ℝ)
      ≤ ∑ p ∈ P_big, ∑ d ∈ S.filter (p ∣ ·), (1 : ℝ) / (d : ℝ) := hle_double
    _ ≤ ∑ _p ∈ P_big, ((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := Finset.sum_le_sum hfiber
    _ = (P_big.card : ℝ) * (((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ))) := by simp
    _ ≤ (N.primeFactors.card : ℝ) * (((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ))) :=
        mul_le_mul_of_nonneg_right hP_card (by positivity)
    _ = ((N.primeFactors.card : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := by ring

/-- Helper: super-logarithmic decay of the coprime rough-Möbius sums `M0` and `M1 + V(z)⁻¹`. -/
private lemma W_UVz_M0_M1_bounds {σ₀ ζ δ₁ : ℝ} (hQRH : QRH σ₀)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hδ₁ : 0 < δ₁) (B : ℝ) :
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ ζ)⌋₊
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    ∃ C₀ > 0, ∀ᶠ N : ℕ in atTop,
      |(∑ d ∈ (Finset.Icc 1 (U_V N)).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd (z_N N) d / (d : ℝ))| ≤
        C₀ * (Real.log (N : ℝ)) ^ (-B) ∧
      |(∑ d ∈ (Finset.Icc 1 (U_V N)).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd (z_N N) d * Real.log (d : ℝ) / (d : ℝ)) +
          (sieveV (z_N N))⁻¹| ≤
        C₀ * (Real.log (N : ℝ)) ^ (-B) := by
  intro z_N U_V
  set c : ℝ := (1 - (1 + σ₀) / 2) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith [hQRH.2.1]
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := qrh_rough_moebius_inv_sum_bound hQRH
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := qrh_rough_moebius_log_inv_sum_bound hQRH
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set A' : ℝ := max B 0 + 10
  have hdec_exp : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(δ₁ / 4) * (Real.log (N : ℝ)) ^ (1 - ζ)) ≤ (Real.log (N : ℝ)) ^ (-A') :=
    eventually_exp_neg_rpow_le_log_rpow (by positivity) (sub_pos.mpr hζ1) A'
  have hdec_z : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(Real.log (N : ℝ)) ^ ζ) ≤ (Real.log (N : ℝ)) ^ (-A') := by
    simpa using eventually_exp_neg_rpow_le_log_rpow zero_lt_one hζ0 A'
  have hdec_pow : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(δ₁ * c / 8)) ≤ (Real.log (N : ℝ)) ^ (-A') :=
    eventually_rpow_neg_le_log_rpow (by positivity) A'
  have hU_top : Tendsto (fun N : ℕ => (N : ℝ) ^ δ₁) atTop atTop :=
    (tendsto_rpow_atTop hδ₁).comp tendsto_natCast_atTop_atTop
  have hz_top : Tendsto (fun N : ℕ => Real.exp ((Real.log (N : ℝ)) ^ ζ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ0).comp hlog_top)
  set C₀ : ℝ := 16 * (C₁ + C₂ + 4) * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4)
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, ?_⟩
  filter_upwards [hlog_top.eventually (eventually_gt_atTop 4),
      hU_top.eventually (eventually_gt_atTop 8),
      hz_top.eventually (eventually_gt_atTop 8),
      hdec_exp, hdec_z, hdec_pow, eventually_gt_atTop (4 : ℕ)]
    with N hL4 hU8 hz8 hde hdz hdp hN4
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := z_N N
  set U : ℕ := U_V N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hU_ge4 : 4 ≤ U := Nat.le_floor (by norm_num; linarith only [hU8])
  have hz_ge3 : 3 ≤ z := Nat.le_floor (by norm_num; linarith only [hz8])
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ δ₁ := Nat.floor_le (by positivity)
  have hU_ge_half : (N : ℝ) ^ δ₁ / 2 ≤ (U : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ δ₁); linarith only [this, hU8]
  have hz_le : (z : ℝ) ≤ Real.exp (L ^ ζ) := Nat.floor_le (Real.exp_pos _).le
  have hz_ge_half : Real.exp (L ^ ζ) / 2 ≤ (z : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp (L ^ ζ)); linarith only [this, hz8]
  have hlogU_le : Real.log (U : ℝ) ≤ δ₁ * L := by
    calc Real.log (U : ℝ) ≤ Real.log ((N : ℝ) ^ δ₁) := Real.log_le_log hU_pos hU_le
      _ = δ₁ * L := by rw [Real.log_rpow hN_pos]
  have hlogU_ge : (δ₁ / 2) * L ≤ Real.log (U : ℝ) := by
    have h1 : (N : ℝ) ^ (δ₁ / 2) ≤ (U : ℝ) := by
      have hgt2 : (2 : ℝ) ≤ (N : ℝ) ^ (δ₁ / 2) := by
        have h2 : (4 : ℝ) ≤ ((N : ℝ) ^ (δ₁ / 2)) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
          norm_num; linarith only [hU8]
        nlinarith only [h2, Real.rpow_nonneg hN_pos.le (δ₁ / 2)]
      have hmul : (N : ℝ) ^ (δ₁ / 2) * (N : ℝ) ^ (δ₁ / 2) = (N : ℝ) ^ δ₁ := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      nlinarith only [hgt2, hmul, hU_ge_half, Real.rpow_nonneg hN_pos.le (δ₁ / 2)]
    calc (δ₁ / 2) * L = Real.log ((N : ℝ) ^ (δ₁ / 2)) := (Real.log_rpow hN_pos _).symm
      _ ≤ Real.log (U : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) h1
  have hlogz_le : Real.log (z : ℝ) ≤ L ^ ζ := by
    calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ ζ)) := Real.log_le_log hz_pos hz_le
      _ = L ^ ζ := Real.log_exp _
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlog2z_le : Real.log (2 * (z : ℝ)) ≤ 2 * L := by
    have h1 : L ^ ζ ≤ L := by
      calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
        _ = L := Real.rpow_one L
    have h2 : Real.log (2 * (z : ℝ)) = Real.log 2 + Real.log (z : ℝ) :=
      Real.log_mul (by norm_num) hz_pos.ne'
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [h1, h2, hlog2, hlogz_le, hL4]
  have h1logU_le : 1 + Real.log (U : ℝ) ≤ (1 + δ₁) * L := by nlinarith only [hlogU_le, hL4]
  have h1logU_nn : 0 ≤ 1 + Real.log (U : ℝ) := by
    linarith only [Real.log_nonneg (by exact_mod_cast (show 1 ≤ U by omega) : (1 : ℝ) ≤ U)]
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  have hexp_decay : Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) ≤ L ^ (-A') := by
    refine (Real.exp_le_exp.mpr ?_).trans hde
    have hdiv : (δ₁ / 4) * L ^ (1 - ζ) ≤ Real.log (U : ℝ) / (2 * Real.log (z : ℝ)) := by
      have h1 : (δ₁ / 2) * L / (2 * L ^ ζ) ≤ Real.log (U : ℝ) / (2 * Real.log (z : ℝ)) :=
        div_le_div₀ (by positivity) hlogU_ge (by positivity) (by linarith only [hlogz_le])
      have h2 : (δ₁ / 2) * L / (2 * L ^ ζ) = (δ₁ / 4) * L ^ (1 - ζ) := by
        rw [Real.rpow_sub hL_pos, Real.rpow_one]; ring
      linarith only [h1, h2]
    rw [neg_div]; linarith only [hdiv]
  have hpow_c4 : (U : ℝ) ^ (-(c / 4)) ≤ (2 : ℝ) ^ (c / 4) * L ^ (-A') := by
    have hdiv_eq : ((N : ℝ) ^ δ₁ / 2) ^ (-(c / 4)) = (2 : ℝ) ^ (c / 4) * (N : ℝ) ^ (-(δ₁ * c / 4)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hN_pos.le _) (by norm_num),
        ← Real.rpow_mul hN_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, mul_comm]
      congr 2; ring
    calc (U : ℝ) ^ (-(c / 4))
        ≤ ((N : ℝ) ^ δ₁ / 2) ^ (-(c / 4)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hU_ge_half (by linarith only [hc_pos])
      _ = (2 : ℝ) ^ (c / 4) * (N : ℝ) ^ (-(δ₁ * c / 4)) := hdiv_eq
      _ ≤ (2 : ℝ) ^ (c / 4) * (N : ℝ) ^ (-(δ₁ * c / 8)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
              (by nlinarith only [hδ₁, hc_pos]))
            (by positivity)
      _ ≤ (2 : ℝ) ^ (c / 4) * L ^ (-A') := mul_le_mul_of_nonneg_left hdp (by positivity)
  have hpow_c2 : (U : ℝ) ^ (-(c / 2)) ≤ (2 : ℝ) ^ (c / 4) * L ^ (-A') :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ U by omega))
      (by linarith only [hc_pos])).trans hpow_c4
  have hinv_z : (1 : ℝ) / (z : ℝ) ≤ 2 * L ^ (-A') := by
    calc (1 : ℝ) / (z : ℝ) ≤ (1 : ℝ) / (Real.exp (L ^ ζ) / 2) :=
          one_div_le_one_div_of_le (by positivity) hz_ge_half
      _ = 2 * Real.exp (-(L ^ ζ)) := by rw [Real.exp_neg]; field_simp
      _ ≤ 2 * L ^ (-A') := mul_le_mul_of_nonneg_left hdz (by norm_num)
  have hL_absorb : ∀ k : ℕ, k ≤ 6 → L ^ k * L ^ (-A') ≤ L ^ (-B) := by
    intro k hk
    rw [← Real.rpow_natCast L k, ← Real.rpow_add hL_pos]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    dsimp [A']; linarith only [hkR, le_max_left B 0]
  have h1d_ge1 : (1 : ℝ) ≤ 1 + δ₁ := by linarith only [hδ₁]
  have h1d2 : 1 + δ₁ ≤ (1 + δ₁) ^ 2 := by nlinarith only [h1d_ge1]
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c / 4) := Real.one_le_rpow (by norm_num) (by positivity)
  have hL_neg_nn : 0 ≤ L ^ (-A') := Real.rpow_nonneg hL_pos.le _
  have hL_negB_nn : 0 ≤ L ^ (-B) := Real.rpow_nonneg hL_pos.le _
  have hω := omega_le_two_mul_log (show 2 ≤ N by omega)
  -- Strip `(d, N) > 1` errors.
  have hstrip0 : |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)| ≤
      4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 U)
      (fun d => Nat.Coprime d N)
      (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ))
    have hdiff : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) =
        - ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) := by
      linarith only [hsplit]
    rw [hdiff, abs_neg]
    have hle1 : |∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)| ≤
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N), (1 : ℝ) / (d : ℝ) := by
      calc _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
            |((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
            if isRough z d then (1 : ℝ) / (d : ℝ) else 0 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            unfold roughInd; split_ifs with hr
            · rw [mul_one, abs_div, abs_of_pos hd_pos]
              exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) hd_pos.le
            · simp
        _ = ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N), (1 : ℝ) / (d : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext d; simp only [Finset.mem_filter]; tauto
    calc _ ≤ ((N.primeFactors.card : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) :=
          hle1.trans (sum_rough_not_coprime_inv_le (by omega) (by omega) (by omega))
      _ = (N.primeFactors.card : ℝ) * ((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := by ring
      _ ≤ (2 * L) * (2 * L ^ (-A')) * ((1 + δ₁) * L) :=
          mul_le_mul (mul_le_mul hω hinv_z (by positivity) (by positivity))
            h1logU_le h1logU_nn (by positivity)
      _ = 4 * (1 + δ₁) * 1 * (L ^ 2 * L ^ (-A')) := by ring
      _ ≤ 4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
          have h1 : 4 * (1 + δ₁) * 1 ≤ 4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) := by
            nlinarith only [h1d_ge1, h1d2, h2ge1]
          exact mul_le_mul h1 (hL_absorb 2 (by norm_num)) (by positivity) (by positivity)
  have hstrip1 : |(∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)| ≤
      4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 U)
      (fun d => Nat.Coprime d N)
      (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ))
    have hdiff : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ) =
        - ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ) := by
      linarith only [hsplit]
    rw [hdiff, abs_neg]
    have hle1 : |∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)| ≤
        (1 + Real.log (U : ℝ)) *
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N), (1 : ℝ) / (d : ℝ) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
            |((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
            if isRough z d then (1 + Real.log (U : ℝ)) * ((1 : ℝ) / (d : ℝ)) else 0 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_Icc.1
            have hlogd : Real.log (d : ℝ) ≤ 1 + Real.log (U : ℝ) := by
              have := Real.log_le_log hd_pos (by exact_mod_cast hd_Icc.2 : (d : ℝ) ≤ (U : ℝ)); linarith only [this]
            unfold roughInd; split_ifs with hr
            · rw [mul_one, abs_div, abs_mul, abs_of_pos hd_pos,
                abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd_Icc.1)), mul_one_div]
              exact div_le_div_of_nonneg_right
                (by calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * Real.log (d : ℝ)
                      ≤ 1 * (1 + Real.log (U : ℝ)) :=
                        mul_le_mul (abs_moebius_real_le_one d) hlogd
                          (Real.log_nonneg (by exact_mod_cast hd_Icc.1)) zero_le_one
                    _ = 1 + Real.log (U : ℝ) := one_mul _) hd_pos.le
            · simp
        _ = ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N),
              (1 + Real.log (U : ℝ)) * ((1 : ℝ) / (d : ℝ)) := by
            rw [← Finset.sum_filter, Finset.filter_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext d; simp only [Finset.mem_filter]; tauto
    calc _ ≤ (1 + Real.log (U : ℝ)) * (((N.primeFactors.card : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ))) :=
          hle1.trans (mul_le_mul_of_nonneg_left
            (sum_rough_not_coprime_inv_le (by omega) (by omega) (by omega)) h1logU_nn)
      _ = (N.primeFactors.card : ℝ) * ((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 := by ring
      _ ≤ (2 * L) * (2 * L ^ (-A')) * ((1 + δ₁) * L) ^ 2 :=
          mul_le_mul (mul_le_mul hω hinv_z (by positivity) (by positivity))
            (pow_le_pow_left₀ h1logU_nn h1logU_le 2) (sq_nonneg _) (by positivity)
      _ = 4 * (1 + δ₁) ^ 2 * 1 * (L ^ 3 * L ^ (-A')) := by ring
      _ ≤ 4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
          have h1 : 4 * (1 + δ₁) ^ 2 * 1 ≤ 4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) := by
            have : (0 : ℝ) ≤ 4 * (1 + δ₁) ^ 2 := by positivity
            nlinarith only [this, h2ge1]
          exact mul_le_mul h1 (hL_absorb 3 (by norm_num)) (by positivity) (by positivity)
  constructor
  · have hfull := hC₁ z U hz_ge3 hU_ge4
    have ht1 : (1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 *
          Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) ≤
        8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
      have ha : (1 + Real.log (U : ℝ)) * (Real.log (2 * (z : ℝ))) ^ 3 ≤ ((1 + δ₁) * L) * (2 * L) ^ 3 :=
        mul_le_mul h1logU_le (pow_le_pow_left₀ hlog2z_nn hlog2z_le 3) (pow_nonneg hlog2z_nn 3) (by positivity)
      calc _ ≤ (((1 + δ₁) * L) * (2 * L) ^ 3) * L ^ (-A') :=
            mul_le_mul ha hexp_decay (Real.exp_pos _).le (by positivity)
        _ = 8 * (1 + δ₁) * (L ^ 4 * L ^ (-A')) := by ring
        _ ≤ (8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4)) * L ^ (-B) := by
            have hcoef : 8 * (1 + δ₁) ≤ 8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) := by
              nlinarith only [h1d_ge1, h1d2, h2ge1]
            exact mul_le_mul hcoef (hL_absorb 4 (by norm_num)) (by positivity) (by positivity)
    have ht2 : Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 2)) ≤
        2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
      calc _ ≤ (2 * L) * ((2 : ℝ) ^ (c / 4) * L ^ (-A')) :=
            mul_le_mul hlog2z_le hpow_c2 (Real.rpow_nonneg hU_pos.le _) (by positivity)
        _ = 2 * (2 : ℝ) ^ (c / 4) * (L ^ 1 * L ^ (-A')) := by ring
        _ ≤ (2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4)) * L ^ (-B) := by
            have hcoef : 2 * (2 : ℝ) ^ (c / 4) ≤ 2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) := by
              nlinarith only [h1d_ge1, h1d2, h2ge1]
            exact mul_le_mul hcoef (hL_absorb 1 (by norm_num)) (by positivity) (by positivity)
    have hfull_le : |∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)| ≤
        10 * C₁ * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
      calc _ ≤ C₁ * (8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) +
              2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B)) :=
            hfull.trans (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC₁_pos.le)
        _ = 10 * C₁ * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by ring
    have htri := abs_add_le
      ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ))
      (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ))
    rw [sub_add_cancel] at htri
    have hsum : 4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) +
        10 * C₁ * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) ≤ C₀ * L ^ (-B) := by
      have hposF : 0 ≤ (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by positivity
      have hcoef : 4 + 10 * C₁ ≤ 16 * (C₁ + C₂ + 4) := by linarith only [hC₁_pos, hC₂_pos]
      calc _ = (4 + 10 * C₁) * ((1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B)) := by ring
        _ ≤ 16 * (C₁ + C₂ + 4) * ((1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B)) :=
            mul_le_mul_of_nonneg_right hcoef hposF
        _ = C₀ * L ^ (-B) := by dsimp [C₀]; ring
    linarith only [htri, hstrip0, hfull_le, hsum]
  · have hfull := hC₂ z U hz_ge3 hU_ge4
    have ht1 : (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 *
          Real.exp (-(Real.log (U : ℝ)) / (2 * Real.log (z : ℝ))) ≤
        8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
      have ha : (1 + Real.log (U : ℝ)) ^ 2 * (Real.log (2 * (z : ℝ))) ^ 3 ≤
          ((1 + δ₁) * L) ^ 2 * (2 * L) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ h1logU_nn h1logU_le 2)
          (pow_le_pow_left₀ hlog2z_nn hlog2z_le 3) (pow_nonneg hlog2z_nn 3) (by positivity)
      calc _ ≤ (((1 + δ₁) * L) ^ 2 * (2 * L) ^ 3) * L ^ (-A') :=
            mul_le_mul ha hexp_decay (Real.exp_pos _).le (by positivity)
        _ = 8 * (1 + δ₁) ^ 2 * (L ^ 5 * L ^ (-A')) := by ring
        _ ≤ (8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4)) * L ^ (-B) := by
            have hcoef : 8 * (1 + δ₁) ^ 2 ≤ 8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) := by
              have : (0 : ℝ) ≤ 8 * (1 + δ₁) ^ 2 := by positivity
              nlinarith only [this, h2ge1]
            exact mul_le_mul hcoef (hL_absorb 5 (by norm_num)) (by positivity) (by positivity)
    have ht2 : (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) * (U : ℝ) ^ (-(c / 4)) ≤
        2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
      have ha : (1 + Real.log (U : ℝ)) * Real.log (2 * (z : ℝ)) ≤ ((1 + δ₁) * L) * (2 * L) :=
        mul_le_mul h1logU_le hlog2z_le hlog2z_nn (by positivity)
      calc _ ≤ (((1 + δ₁) * L) * (2 * L)) * ((2 : ℝ) ^ (c / 4) * L ^ (-A')) :=
            mul_le_mul ha hpow_c4 (Real.rpow_nonneg hU_pos.le _) (by positivity)
        _ = 2 * (1 + δ₁) * (2 : ℝ) ^ (c / 4) * (L ^ 2 * L ^ (-A')) := by ring
        _ ≤ (2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4)) * L ^ (-B) := by
            have hcoef : 2 * (1 + δ₁) * (2 : ℝ) ^ (c / 4) ≤ 2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) := by
              have : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (c / 4) := by positivity
              nlinarith only [this, h1d2]
            exact mul_le_mul hcoef (hL_absorb 2 (by norm_num)) (by positivity) (by positivity)
    have hfull_le : |(∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) +
          (sieveV z)⁻¹| ≤
        10 * C₂ * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by
      calc _ ≤ C₂ * (8 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) +
              2 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B)) :=
            hfull.trans (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC₂_pos.le)
        _ = 10 * C₂ * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by ring
    have htri := abs_add_le
      ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ))
      ((∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) +
        (sieveV z)⁻¹)
    have htri_eq : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) -
          (∑ d ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) +
        ((∑ d ∈ Finset.Icc 1 U,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) +
          (sieveV z)⁻¹) =
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)) +
          (sieveV z)⁻¹ := by ring
    rw [htri_eq] at htri
    have hsum : 4 * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) +
        10 * C₂ * (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) ≤ C₀ * L ^ (-B) := by
      have hposF : 0 ≤ (1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B) := by positivity
      have hcoef : 4 + 10 * C₂ ≤ 16 * (C₁ + C₂ + 4) := by linarith only [hC₁_pos, hC₂_pos]
      calc _ = (4 + 10 * C₂) * ((1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B)) := by ring
        _ ≤ 16 * (C₁ + C₂ + 4) * ((1 + δ₁) ^ 2 * (2 : ℝ) ^ (c / 4) * L ^ (-B)) :=
            mul_le_mul_of_nonneg_right hcoef hposF
        _ = C₀ * L ^ (-B) := by dsimp [C₀]; ring
    linarith only [htri, hstrip1, hfull_le, hsum]

/-- **Asymptotic and Derivative Bounds for `W_{U,V,z}` (Equation (5.5))**:
Under `QRH σ₀`, for fixed `0 < ζ < 1`, `0 < δ₁`, `0 < η ≤ 1 / 10`, and any `A : ℝ`:
letting `z_N N = ⌊exp((log N)^ζ)⌋₊` and `U_V N = ⌊N^δ₁⌋₊`, there exists `C > 0` such that
eventually for all `N` and all `t ∈ [(η/2) N, (1 - η/2) N]`:
1. `|W_UVz N (z_N N) (U_V N) (U_V N) t - (sieveV (z_N N))⁻¹| ≤ C * (log N)^(-A)`,
2. `|deriv (W_UVz N (z_N N) (U_V N) (U_V N)) t| ≤ C * (log N)^(-A) / t`. -/
theorem W_UVz_asymp_and_deriv {σ₀ ζ δ₁ η : ℝ} (hQRH : QRH σ₀)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hδ₁ : 0 < δ₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (A : ℝ) :
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ ζ)⌋₊
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      |W_UVz N (z_N N) (U_V N) (U_V N) t - (sieveV (z_N N))⁻¹| ≤ C * (Real.log (N : ℝ)) ^ (-A) ∧
      |deriv (W_UVz N (z_N N) (U_V N) (U_V N)) t| ≤ C * (Real.log (N : ℝ)) ^ (-A) / t := by
  intro z_N U_V
  have _ := hη1
  set B : ℝ := max A 0 + 4
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := W_UVz_M0_M1_bounds hQRH hζ0 hζ1 hδ₁ B
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU_top : Tendsto (fun N : ℕ => (N : ℝ) ^ δ₁) atTop atTop :=
    (tendsto_rpow_atTop hδ₁).comp tendsto_natCast_atTop_atTop
  set C : ℝ := 3 * C₀ * (1 + δ₁) ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hC₀, hlog_top.eventually (eventually_gt_atTop 4),
      hU_top.eventually (eventually_gt_atTop 4),
      eventually_gt_atTop (4 : ℕ), eventually_gt_atTop (⌈2 / η⌉₊)]
    with N hM hL4 hU4 hN4 hNη
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := z_N N
  set U : ℕ := U_V N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith only [hU4])
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
  have hlogU_le : Real.log (U : ℝ) ≤ δ₁ * L := by
    calc Real.log (U : ℝ) ≤ Real.log ((N : ℝ) ^ δ₁) := Real.log_le_log hU_pos (Nat.floor_le (by positivity))
      _ = δ₁ * L := by rw [Real.log_rpow hN_pos]
  have h1logU_le : 1 + Real.log (U : ℝ) ≤ (1 + δ₁) * L := by nlinarith only [hlogU_le, hL4]
  set M0 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)
  set M1 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * Real.log (d : ℝ) / (d : ℝ)
  set LV : ℝ := ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
      ArithmeticFunction.vonMangoldt ℓ * roughInd z ℓ / (ℓ : ℝ)
  have hM0_bd : |M0| ≤ C₀ * L ^ (-B) := hM.1
  have hM1_bd : |M1 + (sieveV z)⁻¹| ≤ C₀ * L ^ (-B) := hM.2
  have hLV_le : |LV| ≤ (1 + δ₁) ^ 2 * L ^ 2 := by
    have hLV_nn : 0 ≤ LV := Finset.sum_nonneg fun ℓ hℓ => by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
      have hr_nn : 0 ≤ roughInd z ℓ := by unfold roughInd; split_ifs <;> norm_num
      exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hr_nn) hℓ_pos.le
    rw [abs_of_nonneg hLV_nn]
    calc LV ≤ ∑ ℓ ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) := by
          calc LV ≤ ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
                ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) := by
                refine Finset.sum_le_sum fun ℓ hℓ => ?_
                have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
                have hr_le : roughInd z ℓ ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
                exact div_le_div_of_nonneg_right
                  (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hr_le) hℓ_pos.le
            _ ≤ ∑ ℓ ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ℓ _ _ =>
                  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg ℓ)
      _ ≤ (1 + Real.log (U : ℝ)) * Real.log (U : ℝ) := sum_vonMangoldt_div_le hU1
      _ ≤ ((1 + δ₁) * L) * ((1 + δ₁) * L) :=
          mul_le_mul h1logU_le (by nlinarith only [hlogU_le, hL4])
            (Real.log_nonneg (by exact_mod_cast hU1)) (by positivity)
      _ = (1 + δ₁) ^ 2 * L ^ 2 := by ring
  have hL2_abs : L ^ 2 * L ^ (-B) ≤ L ^ (-A) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    dsimp [B]; linarith only [le_max_left A 0]
  have hL0_abs : L ^ (-B) ≤ L ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B]; linarith only [le_max_left A 0])
  have h1d_ge1 : (1 : ℝ) ≤ (1 + δ₁) ^ 2 := by
    have : (1 : ℝ) ≤ 1 + δ₁ := by linarith only [hδ₁]
    nlinarith only [this]
  intro t ht
  have ht_ge1 : (1 : ℝ) ≤ t := by
    have h1 : 2 / η ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNη.le)
    have h2 : (1 : ℝ) ≤ (η / 2) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ η / 2)
      have hsimp : (η / 2) * (2 / η) = 1 := by field_simp [hη0.ne']
      linarith only [this, hsimp]
    linarith only [h2, ht.1]
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have hlogt_abs : |Real.log t| ≤ L := by
    have ht_le_N : t ≤ (N : ℝ) := by nlinarith only [ht.2, hη0, hN_pos]
    rw [abs_of_nonneg (Real.log_nonneg ht_ge1)]
    exact Real.log_le_log ht_pos ht_le_N
  have hW_eq : W_UVz N z U U t = M0 * (Real.log t - LV) - M1 := by
    unfold W_UVz
    have h1 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) * Real.log (t / (d : ℝ))) =
        M0 * Real.log t - M1 := by
      dsimp only [M0, M1]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [Real.log_div ht_pos.ne' hd_pos.ne']; ring
    have h2 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
         ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
            roughInd z (d * ℓ) / ((d : ℝ) * (ℓ : ℝ))) = M0 * LV := by
      dsimp only [M0, LV]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [roughInd_mul]; ring
    rw [h1, h2]; ring
  constructor
  · rw [hW_eq, show M0 * (Real.log t - LV) - M1 - (sieveV z)⁻¹ =
        M0 * (Real.log t - LV) - (M1 + (sieveV z)⁻¹) by ring]
    have hlog_LV : |Real.log t - LV| ≤ 2 * (1 + δ₁) ^ 2 * L ^ 2 := by
      have hL_le2 : L ≤ (1 + δ₁) ^ 2 * L ^ 2 := by nlinarith only [h1d_ge1, hL4]
      calc |Real.log t - LV| ≤ |Real.log t| + |LV| := abs_sub _ _
        _ ≤ L + (1 + δ₁) ^ 2 * L ^ 2 := add_le_add hlogt_abs hLV_le
        _ ≤ 2 * (1 + δ₁) ^ 2 * L ^ 2 := by linarith only [hL_le2]
    have ht1 : |M0 * (Real.log t - LV)| ≤ 2 * C₀ * (1 + δ₁) ^ 2 * L ^ (-A) := by
      rw [abs_mul]
      calc |M0| * |Real.log t - LV|
          ≤ (C₀ * L ^ (-B)) * (2 * (1 + δ₁) ^ 2 * L ^ 2) :=
            mul_le_mul hM0_bd hlog_LV (abs_nonneg _) (by positivity)
        _ = 2 * C₀ * (1 + δ₁) ^ 2 * (L ^ 2 * L ^ (-B)) := by ring
        _ ≤ 2 * C₀ * (1 + δ₁) ^ 2 * L ^ (-A) := mul_le_mul_of_nonneg_left hL2_abs (by positivity)
    have ht2 : |M1 + (sieveV z)⁻¹| ≤ C₀ * (1 + δ₁) ^ 2 * L ^ (-A) := by
      calc |M1 + (sieveV z)⁻¹| ≤ C₀ * L ^ (-B) := hM1_bd
        _ ≤ C₀ * L ^ (-A) := mul_le_mul_of_nonneg_left hL0_abs hC₀_pos.le
        _ = C₀ * 1 * L ^ (-A) := by ring
        _ ≤ C₀ * (1 + δ₁) ^ 2 * L ^ (-A) := by
            have h1 : C₀ * 1 ≤ C₀ * (1 + δ₁) ^ 2 := by nlinarith only [hC₀_pos, h1d_ge1]
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
    calc |M0 * (Real.log t - LV) - (M1 + (sieveV z)⁻¹)|
        ≤ |M0 * (Real.log t - LV)| + |M1 + (sieveV z)⁻¹| := abs_sub _ _
      _ ≤ 2 * C₀ * (1 + δ₁) ^ 2 * L ^ (-A) + C₀ * (1 + δ₁) ^ 2 * L ^ (-A) := add_le_add ht1 ht2
      _ = 3 * C₀ * (1 + δ₁) ^ 2 * L ^ (-A) := by ring
      _ ≤ C * L ^ (-A) := by
          have : 3 * C₀ * (1 + δ₁) ^ 2 ≤ C := by dsimp [C]; linarith
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL_pos.le _)
  · rw [(hasDerivAt_W_UVz N z U U ht_pos).deriv, abs_div, abs_of_pos ht_pos]
    refine div_le_div_of_nonneg_right ?_ ht_pos.le
    calc |M0| ≤ C₀ * L ^ (-B) := hM0_bd
      _ ≤ C₀ * L ^ (-A) := mul_le_mul_of_nonneg_left hL0_abs hC₀_pos.le
      _ ≤ C * L ^ (-A) := by
          have : C₀ ≤ C := by dsimp [C]; nlinarith only [hC₀_pos, h1d_ge1]
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL_pos.le _)

/-- Asymptotic evaluation of `W_{U,V,z}(t)` (Eq. (5.5), first part). -/
theorem W_UVz_asymp {σ₀ ζ δ₁ η : ℝ} (hQRH : QRH σ₀)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hδ₁ : 0 < δ₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (A : ℝ) :
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ ζ)⌋₊
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      |W_UVz N (z_N N) (U_V N) (U_V N) t - (sieveV (z_N N))⁻¹| ≤ C * (Real.log (N : ℝ)) ^ (-A) := by
  obtain ⟨C, hC_pos, hC⟩ := W_UVz_asymp_and_deriv hQRH hζ0 hζ1 hδ₁ hη0 hη1 A
  exact ⟨C, hC_pos, hC.mono fun N hN t ht => (hN t ht).1⟩

/-- Derivative bound for `W_{U,V,z}(t)` (Eq. (5.5), second part). -/
theorem W_UVz_deriv_bound {σ₀ ζ δ₁ η : ℝ} (hQRH : QRH σ₀)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hδ₁ : 0 < δ₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (A : ℝ) :
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ ζ)⌋₊
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      |deriv (W_UVz N (z_N N) (U_V N) (U_V N)) t| ≤ C * (Real.log (N : ℝ)) ^ (-A) / t := by
  obtain ⟨C, hC_pos, hC⟩ := W_UVz_asymp_and_deriv hQRH hζ0 hζ1 hδ₁ hη0 hη1 A
  exact ⟨C, hC_pos, hC.mono fun N hN t ht => (hN t ht).2⟩

end WeightW

end GoldbachE9
