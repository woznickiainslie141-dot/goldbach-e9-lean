import GoldbachE9.Parameters
import GoldbachE9.MinorArc.Lifetimes
import GoldbachE9.MinorArc.Unlink
import GoldbachE9.MinorArc.PathMesh
import GoldbachE9.MinorArc.Interpolation
import GoldbachE9.Reduction.BilinearSplit
import GoldbachE9.Analysis.Sieve

/-!
# Prime Lifetime Model Space: Energy Envelope, Good-State Union Bound, Single-Step Operator Norms, and Zero-`+5` Collision Rank Closure

This module provides the model-space operator engine and prime Vaughan energy upper envelope
from Sections 3.1–3.2 of `2026-12-03-grh-exact-e9-goldbach-and-chowla-engine-final-paper.md`
(independent of `GoldbachE9.MinorArc.RootAverage`), generalized cleanly for heterogeneous
shims `J : Fin k → ℕ` (with `HeteroShim.homogeneous` specialization `fun _ => J₀`), explicit
dyadic ratio `D / d ∈ (1/2, 1]`, and abstract real energy exponent `θ₀ : ℝ`:

- **Section 0 (Elementary Exponential-Power & Log Bounds)**:
  Explicit non-asymptotic helpers (`rpow_mul_exp_neg_rpow_le`, `exp_neg_rpow_le_const_mul_rpow`,
  `log_le_rpow_div`, `exists_large_L_mul_rpow_le`).
- **Section 1 (Lemma 3.2(1) Prime Vaughan Energy Upper Envelope)**:
  `prime_vaughan_energy_bound_explicit`, `prime_vaughan_energy_bound`,
  `prime_vaughan_energy_bound_rpow_explicit`, `prime_vaughan_energy_bound_rpow`, and
  `prime_vaughan_dyadic_collapse`.
- **Section 2 (Heterogeneous Shim Parameters & Explicit `D/d` Factor)**:
  `HeteroShim`, `HeteroShim.shimProduct`, `HeteroShim.homogeneous`,
  `gasket_edge_weight_identity_hetero`, `dyadic_ratio_bounds`, and
  `weighted_schur_test_dyadic_ratio`.
- **Section 3 (Good-State Failure Measure Union Bound, Tests 1 & 2)**:
  `sum_geom_sep_le`, `card_DZ_le_exp_sep`, `goodStateTest1_fail_measure_rpow`,
  `good_state_total_fail_measure_le`, `good_state_fail_measure_exp_decay`, and
  `good_state_fail_measure_rpow_decay`.
- **Section 4 (Single-Step Model Operator Norms: `unlink-min`, `link-raw`, `link-maj`)**:
  - `WeightedOpNormLe` weighted `L²(μ)` operator norm interface.
  - `unlink-min`: `isMinorArc_of_notMem_majorArcs`, `unlink_min_integrated_fiber_bound`,
    `unlink_min_fiber_from_test1`, `unlink_min_step_norm_le`, `unlink_min_step_norm_le_third`.
  - `link-raw`: `link_raw_nonexceptional_card_le_one`, `link_raw_nonexceptional_row_sum_le`,
    `multiwindow_adjoint_swap_ratio`, `link_raw_step_norm_le`, `link_raw_step_norm_le_third`,
    `link_raw_step_norm_le_third_homogeneous`.
  - `link-maj`: `ProjLine.pullbackSL2`, `card_projLine_in_box_nat`, `card_projLine_in_box`,
    `link_maj_box_mul_H_maj_le`, `link_maj_step_norm_le`, `link_maj_step_norm_le_third`.
  - Combined bound: `model_step_operator_norm_le`, `model_step_operator_norm_le_eventually`,
    `model_step_operator_norm_le_paramSet`.
- **Section 5 (Zero `+5`-Loss Collision Rank Closure & Proposition 3.3 Continuous Moment Bound)**:
  `birth_slots_card_le_L`, `collision_rank_closure_verify_hypotheses`,
  `collision_rank_closure_from_params`, `collision_rank_closure_sharp_uniform_R`, and
  `proposition_3_3_model_moment_bound`.
-/

open scoped BigOperators Classical ENNReal
open Finset MeasureTheory

namespace GoldbachE9

/-! ## Section 0: Elementary Exponential-Power and Logarithm Bounds -/

section ElementaryBounds

/-- For `p ≥ 0`, `α > 0`, `c > 0`, there is an explicit constant `C > 0` such that
`L ^ p * exp (-c * L ^ α) ≤ C` for all `L ≥ 1`. -/
lemma rpow_mul_exp_neg_rpow_le {p α c : ℝ} (_hp : 0 ≤ p) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → L ^ p * Real.exp (-c * L ^ α) ≤ C := by
  let m : ℕ := Nat.ceil (p / α)
  refine ⟨(m.factorial : ℝ) / c ^ m, div_pos (by exact_mod_cast Nat.factorial_pos m) (pow_pos hc m), ?_⟩
  intro L hL
  have hL_pos : 0 < L := by linarith
  have hm_ge : p ≤ (m : ℝ) * α := by
    have h1 : p / α ≤ (m : ℝ) := Nat.le_ceil (p / α)
    exact (div_le_iff₀ hα).mp h1
  have hLp : L ^ p ≤ (L ^ α) ^ m := by
    calc L ^ p
        ≤ L ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hL hm_ge
      _ = L ^ (α * (m : ℝ)) := by ring_nf
      _ = (L ^ α) ^ (m : ℝ) := Real.rpow_mul hL_pos.le α (m : ℝ)
      _ = (L ^ α) ^ m := Real.rpow_natCast (L ^ α) m
  have ht_nonneg : 0 ≤ c * L ^ α := mul_nonneg hc.le (Real.rpow_nonneg hL_pos.le α)
  have hfact := pow_le_factorial_mul_exp ht_nonneg m
  rw [mul_pow] at hfact
  have hcm_pos : 0 < c ^ m := pow_pos hc m
  have hexp_pos : 0 < Real.exp (-c * L ^ α) := Real.exp_pos _
  have hmul : c ^ m * ((L ^ α) ^ m * Real.exp (-c * L ^ α)) ≤ (m.factorial : ℝ) := by
    calc c ^ m * ((L ^ α) ^ m * Real.exp (-c * L ^ α))
        = (c ^ m * (L ^ α) ^ m) * Real.exp (-c * L ^ α) := by ring
      _ ≤ ((m.factorial : ℝ) * Real.exp (c * L ^ α)) * Real.exp (-c * L ^ α) :=
          mul_le_mul_of_nonneg_right hfact hexp_pos.le
      _ = (m.factorial : ℝ) * (Real.exp (c * L ^ α) * Real.exp (-c * L ^ α)) := by ring
      _ = (m.factorial : ℝ) * Real.exp (c * L ^ α + -c * L ^ α) := by rw [← Real.exp_add]
      _ = (m.factorial : ℝ) := by ring_nf; simp
  have hdiv : (L ^ α) ^ m * Real.exp (-c * L ^ α) ≤ (m.factorial : ℝ) / c ^ m :=
    (le_div_iff₀' hcm_pos).mpr hmul
  exact le_trans (mul_le_mul_of_nonneg_right hLp hexp_pos.le) hdiv

/-- Stretched-exponential decay beats every polynomial power: for `α > 0`, `c > 0`, and any `A : ℝ`,
there exists `C > 0` such that `exp (-c * L ^ α) ≤ C * L ^ (-A)` for all `L ≥ 1`. -/
lemma exp_neg_rpow_le_const_mul_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → Real.exp (-c * L ^ α) ≤ C * L ^ (-A) := by
  by_cases hA : 0 ≤ A
  · obtain ⟨C, hC_pos, hC⟩ := rpow_mul_exp_neg_rpow_le hA hα hc
    refine ⟨C, hC_pos, fun L hL => ?_⟩
    have hL_pos : 0 < L := by linarith
    have hpow_pos : 0 < L ^ A := Real.rpow_pos_of_pos hL_pos A
    have h1 := hC L hL
    have h2 : Real.exp (-c * L ^ α) ≤ C / L ^ A := (le_div_iff₀' hpow_pos).mpr h1
    rwa [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le] at h2
  · refine ⟨1, zero_lt_one, fun L hL => ?_⟩
    have hL_pos : 0 < L := by linarith
    have hexp : Real.exp (-c * L ^ α) ≤ 1 := by
      have harg : -c * L ^ α ≤ 0 := by
        have : 0 ≤ c * L ^ α := mul_nonneg hc.le (Real.rpow_nonneg hL_pos.le α)
        linarith
      exact Real.exp_le_one_iff.mpr harg
    have hpow : 1 ≤ L ^ (-A) := Real.one_le_rpow hL (by linarith)
    linarith

/-- Elementary logarithm-vs-power bound: for `ε > 0` and `x ≥ 1`, `log x ≤ x ^ ε / ε`. -/
lemma log_le_rpow_div {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ ε / ε := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx_pos ε
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀' hε]
  linarith

/-- For any `C ≥ 0` and `δ > 0`, `C * L ^ (-δ) ≤ 1` for all sufficiently large `L ≥ 2`. -/
lemma exists_large_L_mul_rpow_le {C δ : ℝ} (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ (-δ) ≤ 1 := by
  let B : ℝ := max C 1
  have hB_ge1 : 1 ≤ B := le_max_right C 1
  have hC_le_B : C ≤ B := le_max_left C 1
  let L₀ : ℝ := max 2 (B ^ (1 / δ))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL_ge2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL_geB : B ^ (1 / δ) ≤ L := le_trans (le_max_right _ _) hL
  have hpow_ge : B ≤ L ^ δ := by
    have h1 : (B ^ (1 / δ)) ^ δ ≤ L ^ δ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hL_geB hδ.le
    rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
    exact h1
  have hpow_pos : 0 < L ^ δ := Real.rpow_pos_of_pos hL_pos δ
  rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_le_one hpow_pos]
  exact le_trans hC_le_B hpow_ge

end ElementaryBounds

/-! ## Section 1: Lemma 3.2(1) Prime Vaughan Energy Upper Envelope -/

section PrimeVaughanEnergy

/-- Explicit constant form of Lemma 3.2(1) (`C_ener = 169`):
using `rough_count_upper_1d`, any coefficients `α, β` bounded by `roughInd z` and `L * roughInd z`
on fine boxes `(M, M'] × (N₀, N₀'] ⊆ (M, 2M] × (N₀, 2N₀]` satisfy
`(∑ ‖α m‖²)(∑ ‖β n‖²) / (M N₀) ≤ 169 * L² / (log z)²`. -/
theorem prime_vaughan_energy_bound_explicit
    {z M M' N₀ N₀' : ℕ} {L : ℝ}
    (hz : 3 ≤ z) (hM : z ^ 4 ≤ M) (hN₀ : z ^ 4 ≤ N₀)
    (hMM' : M ≤ M') (hM'2 : M' ≤ 2 * M)
    (hNN' : N₀ ≤ N₀') (hN'2 : N₀' ≤ 2 * N₀)
    (hL : 2 ≤ L)
    (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Finset.Ioc M M', ‖α m‖ ≤ roughInd z m)
    (hβ : ∀ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ≤ L * roughInd z n) :
    ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
        ((M : ℝ) * (N₀ : ℝ)) ≤
      169 * L ^ 2 / (Real.log (z : ℝ)) ^ 2 := by
  have _ := hMM'
  have _ := hNN'
  have hz2 : 2 ≤ z := by omega
  have hz_sq_le_pow4 : z ^ 2 ≤ z ^ 4 := by
    have : 1 ≤ z ^ 2 := by nlinarith
    nlinarith
  have hz2M : z ^ 2 ≤ M := le_trans hz_sq_le_pow4 hM
  have hz2N : z ^ 2 ≤ N₀ := le_trans hz_sq_le_pow4 hN₀
  have hM1 : 1 ≤ M := le_trans (by nlinarith : 1 ≤ z ^ 2) hz2M
  have hN1 : 1 ≤ N₀ := le_trans (by nlinarith : 1 ≤ z ^ 2) hz2N
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hN_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN1
  have hrough_sq : ∀ n : ℕ, (roughInd z n) ^ 2 = roughInd z n := by
    intro n; unfold roughInd; split_ifs <;> norm_num
  have hrough_nn : ∀ n : ℕ, 0 ≤ roughInd z n := by
    intro n; unfold roughInd; split_ifs <;> norm_num
  have hsum_rough : ∀ K : ℕ,
      ∑ n ∈ Finset.Ioc K (2 * K), roughInd z n =
        (((Finset.Ioc K (2 * K)).filter
            (fun m => 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ) := by
    intro K
    have h1 : ∑ n ∈ Finset.Ioc K (2 * K), roughInd z n =
        ∑ _n ∈ (Finset.Ioc K (2 * K)).filter
          (fun m => 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold roughInd isRough
      split_ifs <;> rfl
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_α : ∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2 ≤ 13 * (M : ℝ) / Real.log (z : ℝ) := by
    calc ∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2
        ≤ ∑ m ∈ Finset.Ioc M M', roughInd z m := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [← hrough_sq m]
          exact pow_le_pow_left₀ (norm_nonneg _) (hα m hm) 2
      _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), roughInd z m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hM'2)
            (fun m _ _ => hrough_nn m)
      _ = (((Finset.Ioc M (2 * M)).filter
            (fun m => 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ) := hsum_rough M
      _ ≤ 13 * (M : ℝ) / Real.log (z : ℝ) := rough_count_upper_1d hM1 hz2 hz2M
  have hsum_β : ∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2 ≤
      L ^ 2 * (13 * (N₀ : ℝ) / Real.log (z : ℝ)) := by
    calc ∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2
        ≤ ∑ n ∈ Finset.Ioc N₀ N₀', L ^ 2 * roughInd z n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 : ‖β n‖ ^ 2 ≤ (L * roughInd z n) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hβ n hn) 2
          rw [mul_pow, hrough_sq n] at h1
          exact h1
      _ = L ^ 2 * ∑ n ∈ Finset.Ioc N₀ N₀', roughInd z n := (Finset.mul_sum _ _ _).symm
      _ ≤ L ^ 2 * ∑ n ∈ Finset.Ioc N₀ (2 * N₀), roughInd z n :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hN'2)
              (fun n _ _ => hrough_nn n))
            (sq_nonneg L)
      _ = L ^ 2 * (((Finset.Ioc N₀ (2 * N₀)).filter
            (fun m => 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ) := by rw [hsum_rough N₀]
      _ ≤ L ^ 2 * (13 * (N₀ : ℝ) / Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_left (rough_count_upper_1d hN1 hz2 hz2N) (sq_nonneg L)
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hprod : (∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2) ≤
      (13 * (M : ℝ) / Real.log (z : ℝ)) * (L ^ 2 * (13 * (N₀ : ℝ) / Real.log (z : ℝ))) :=
    mul_le_mul hsum_α hsum_β
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)
  calc ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
          ((M : ℝ) * (N₀ : ℝ))
      ≤ ((13 * (M : ℝ) / Real.log (z : ℝ)) * (L ^ 2 * (13 * (N₀ : ℝ) / Real.log (z : ℝ)))) /
          ((M : ℝ) * (N₀ : ℝ)) :=
        div_le_div_of_nonneg_right hprod (mul_pos hM_pos hN_pos).le
    _ = 169 * L ^ 2 / (Real.log (z : ℝ)) ^ 2 := by
        field_simp [hM_pos.ne', hN_pos.ne', hlog_pos.ne']
        ring

/-- **Lemma 3.2(1) Prime Vaughan Energy Upper Envelope**:
there exists an absolute constant `C_ener > 0` such that for all `z ≥ 3`, `M, N₀ ≥ z^4`,
`M ≤ M' ≤ 2 M`, `N₀ ≤ N₀' ≤ 2 N₀`, `L ≥ 2`, and `‖α m‖ ≤ roughInd z m`, `‖β n‖ ≤ L * roughInd z n`,
`((∑ m ∈ Ioc M M', ‖α m‖²) * (∑ n ∈ Ioc N₀ N₀', ‖β n‖²)) / (M * N₀) ≤ C_ener * L² / (log z)²`. -/
theorem prime_vaughan_energy_bound :
    ∃ C_ener : ℝ, 0 < C_ener ∧
      ∀ (z M M' N₀ N₀' : ℕ) (L : ℝ),
        3 ≤ z → z ^ 4 ≤ M → z ^ 4 ≤ N₀ →
        M ≤ M' → M' ≤ 2 * M → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ → 2 ≤ L →
        ∀ (α β : ℕ → ℂ),
          (∀ m ∈ Finset.Ioc M M', ‖α m‖ ≤ roughInd z m) →
          (∀ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ≤ L * roughInd z n) →
          ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
              ((M : ℝ) * (N₀ : ℝ)) ≤
            C_ener * L ^ 2 / (Real.log (z : ℝ)) ^ 2 :=
  ⟨169, by norm_num, fun _ _ _ _ _ _ hz hM hN hMM' hM'2 hNN' hN'2 hL α β hα hβ =>
    prime_vaughan_energy_bound_explicit hz hM hN hMM' hM'2 hNN' hN'2 hL α β hα hβ⟩

/-- Explicit specialization of Lemma 3.2(1) to `z = ⌊exp (L ^ ζ)⌋₊` whenever `2 ≤ L` and
`2 ≤ L ^ ζ`, yielding `≤ 676 * L ^ (2 - 2 * ζ)`. -/
theorem prime_vaughan_energy_bound_rpow_explicit
    {ζ L : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hL : 2 ≤ L) (hLζ : 2 ≤ L ^ ζ)
    {M M' N₀ N₀' : ℕ}
    (hM : (⌊Real.exp (L ^ ζ)⌋₊) ^ 4 ≤ M) (hN₀ : (⌊Real.exp (L ^ ζ)⌋₊) ^ 4 ≤ N₀)
    (hMM' : M ≤ M') (hM'2 : M' ≤ 2 * M)
    (hNN' : N₀ ≤ N₀') (hN'2 : N₀' ≤ 2 * N₀)
    (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Finset.Ioc M M', ‖α m‖ ≤ roughInd ⌊Real.exp (L ^ ζ)⌋₊ m)
    (hβ : ∀ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ≤ L * roughInd ⌊Real.exp (L ^ ζ)⌋₊ n) :
    ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
        ((M : ℝ) * (N₀ : ℝ)) ≤
      676 * L ^ (2 - 2 * ζ) := by
  have _ := hζ0
  have _ := hζ1
  set z : ℕ := ⌊Real.exp (L ^ ζ)⌋₊
  have hL_pos : 0 < L := by linarith
  have hu_ge2 : (2 : ℝ) ≤ Real.exp (L ^ ζ / 2) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
  have hexp_sq : Real.exp (L ^ ζ) = (Real.exp (L ^ ζ / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp (L ^ ζ) := by
    rw [hexp_sq]; nlinarith
  have hz3 : 3 ≤ z := by
    have hz4 : 4 ≤ z := Nat.le_floor hexp_ge4
    omega
  have hz_ge_half_exp : Real.exp (L ^ ζ / 2) ≤ (z : ℝ) := by
    have hlt : Real.exp (L ^ ζ) - 1 < (z : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (L ^ ζ))
      linarith
    have hquad : Real.exp (L ^ ζ / 2) ≤ Real.exp (L ^ ζ) - 1 := by
      rw [hexp_sq]; nlinarith
    exact le_trans hquad hlt.le
  have hlogz_ge : L ^ ζ / 2 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos (L ^ ζ / 2)) hz_ge_half_exp
    rwa [Real.log_exp] at h1
  have hbase := prime_vaughan_energy_bound_explicit hz3 hM hN₀ hMM' hM'2 hNN' hN'2 hL α β hα hβ
  have hLζ_pos : 0 < L ^ ζ := by linarith
  have hlog_sq_ge : (L ^ ζ / 2) ^ 2 ≤ (Real.log (z : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlogz_ge 2
  have hL_pow : L ^ (2 - 2 * ζ) = L ^ 2 / (L ^ ζ) ^ 2 := by
    rw [Real.rpow_sub hL_pos, Real.rpow_two,
        show (2 : ℝ) * ζ = ζ * ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hL_pos.le, Real.rpow_natCast]
  calc ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
          ((M : ℝ) * (N₀ : ℝ))
      ≤ 169 * L ^ 2 / (Real.log (z : ℝ)) ^ 2 := hbase
    _ ≤ 169 * L ^ 2 / (L ^ ζ / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sq_ge
    _ = 676 * (L ^ 2 / (L ^ ζ) ^ 2) := by ring
    _ = 676 * L ^ (2 - 2 * ζ) := by rw [← hL_pow]

/-- **Lemma 3.2(1) Power-of-Log Specialization**:
for `0 < ζ < 1`, there exist `C_ener' > 0` and `L₀ ≥ 2` such that for all `L ≥ L₀` and
`z = ⌊exp (L ^ ζ)⌋₊`, the prime Vaughan energy satisfies `E_αβ ≤ C_ener' * L ^ (2 - 2 * ζ)`. -/
theorem prime_vaughan_energy_bound_rpow {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ C_ener' : ℝ, 0 < C_ener' ∧ ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L →
        let z := ⌊Real.exp (L ^ ζ)⌋₊
        ∀ (M M' N₀ N₀' : ℕ),
          z ^ 4 ≤ M → z ^ 4 ≤ N₀ →
          M ≤ M' → M' ≤ 2 * M → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ →
          ∀ (α β : ℕ → ℂ),
            (∀ m ∈ Finset.Ioc M M', ‖α m‖ ≤ roughInd z m) →
            (∀ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ≤ L * roughInd z n) →
            ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
                ((M : ℝ) * (N₀ : ℝ)) ≤
              C_ener' * L ^ (2 - 2 * ζ) := by
  let L₀ : ℝ := max 2 ((2 : ℝ) ^ (1 / ζ))
  refine ⟨676, by norm_num, L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge : (2 : ℝ) ^ (1 / ζ) ≤ L := le_trans (le_max_right _ _) hL
  have hLζ : 2 ≤ L ^ ζ := by
    have h1 : ((2 : ℝ) ^ (1 / ζ)) ^ ζ ≤ L ^ ζ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hL_ge hζ0.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hζ0.ne',
        Real.rpow_one] at h1
    exact h1
  intro z M M' N₀ N₀' hM hN hMM' hM'2 hNN' hN'2 α β hα hβ
  exact prime_vaughan_energy_bound_rpow_explicit hζ0 hζ1 hL2 hLζ hM hN hMM' hM'2 hNN' hN'2
    α β hα hβ

/-- Direct connection of Lemma 3.2(1) (`θ₀ = 2 - 2 * ζ`) with `dyadic_holder_collapse_of_theta0`
from `GoldbachE9.MinorArc.Interpolation`. -/
theorem prime_vaughan_dyadic_collapse {ι : Type*} (D_scales : Finset ι)
    (B ϖ : ι → ℝ) {C_main X Y F_fac ζ L : ℝ} {R : ℕ}
    (hR : 1 ≤ R) (hC : 0 ≤ C_main) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F_fac)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hL : 2 ≤ L) (hLζ : 2 ≤ L ^ ζ)
    {M M' N₀ N₀' : ℕ}
    (hM : (⌊Real.exp (L ^ ζ)⌋₊) ^ 4 ≤ M) (hN₀ : (⌊Real.exp (L ^ ζ)⌋₊) ^ 4 ≤ N₀)
    (hMM' : M ≤ M') (hM'2 : M' ≤ 2 * M) (hNN' : N₀ ≤ N₀') (hN'2 : N₀' ≤ 2 * N₀)
    (α β : ℕ → ℂ)
    (hα : ∀ m ∈ Finset.Ioc M M', ‖α m‖ ≤ roughInd ⌊Real.exp (L ^ ζ)⌋₊ m)
    (hβ : ∀ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ≤ L * roughInd ⌊Real.exp (L ^ ζ)⌋₊ n)
    (hϖ_nonneg : ∀ D ∈ D_scales, 0 ≤ ϖ D)
    (hϖ_sum : ∑ D ∈ D_scales, ϖ D ≤ 6)
    (hB : ∀ D ∈ D_scales,
      let E_αβ := ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
          ((M : ℝ) * (N₀ : ℝ))
      B D ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) *
        E_αβ ^ (1 - 1 / (2 * (R : ℝ))) * F_fac) :
    ∑ D ∈ D_scales, B D ≤
      6 * C_main * X * Y * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
        (676 * L ^ (2 - 2 * ζ)) ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := by
  let E_αβ := ((∑ m ∈ Finset.Ioc M M', ‖α m‖ ^ 2) * (∑ n ∈ Finset.Ioc N₀ N₀', ‖β n‖ ^ 2)) /
      ((M : ℝ) * (N₀ : ℝ))
  have hE_nn : 0 ≤ E_αβ := by
    dsimp only [E_αβ]
    exact div_nonneg
      (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hE_le : E_αβ ≤ 676 * L ^ (2 - 2 * ζ) :=
    prime_vaughan_energy_bound_rpow_explicit hζ0 hζ1 hL hLζ hM hN₀ hMM' hM'2 hNN' hN'2
      α β hα hβ
  exact dyadic_holder_collapse_of_theta0 D_scales B ϖ hR hC hX hY hF
    (by norm_num : (0 : ℝ) < 676) (by linarith) hE_nn hE_le hϖ_nonneg hϖ_sum hB

end PrimeVaughanEnergy

/-! ## Section 2: Heterogeneous Shim Parameters & Explicit `D/d` Factor -/

section HeteroShimAndDyadicRatio

/-- Heterogeneous shim multiplicity configuration `J : Fin k → ℕ` across `k` prime windows. -/
structure HeteroShim (k : ℕ) where
  J : Fin k → ℕ

namespace HeteroShim

/-- Total divisor branching factor `P_shim = ∏_{i=1}^k (J_i + 1)`. -/
def shimProduct {k : ℕ} (h : HeteroShim k) : ℕ :=
  ∏ i : Fin k, (h.J i + 1)

/-- Total initial active prime count `∑_{i=1}^k (J_i + 1)`. -/
def totalActive {k : ℕ} (h : HeteroShim k) : ℕ :=
  ∑ i : Fin k, (h.J i + 1)

/-- Homogeneous specialization `J i = J₀` for all `i : Fin k` (used in `1 + E_9`). -/
def homogeneous (k J₀ : ℕ) : HeteroShim k where
  J := fun _ => J₀

lemma shimProduct_pos {k : ℕ} (h : HeteroShim k) : 0 < h.shimProduct :=
  Finset.prod_pos fun i _ => Nat.succ_pos (h.J i)

lemma shimProduct_homogeneous (k J₀ : ℕ) :
    (HeteroShim.homogeneous k J₀).shimProduct = (J₀ + 1) ^ k := by
  simp [shimProduct, homogeneous]

lemma totalActive_homogeneous (k J₀ : ℕ) :
    (HeteroShim.homogeneous k J₀).totalActive = k * (J₀ + 1) := by
  simp [totalActive, homogeneous]

end HeteroShim

/-- Heterogeneous extension of `gasket_edge_weight_identity` with explicit `D / d` factor. -/
theorem gasket_edge_weight_identity_hetero {k : ℕ} (h : HeteroShim k) (V : Fin k → ℝ)
    (hV : ∀ i, V i ≠ 0) {D d : ℝ} (hD : D ≠ 0) (hd : d ≠ 0) :
    D⁻¹ * (∏ i : Fin k, (((h.J i + 1).factorial : ℝ) / (V i) ^ (h.J i + 1))) *
        ((h.shimProduct : ℝ)⁻¹) * ((∏ i : Fin k, V i)⁻¹) * (D / d) =
      ((∏ i : Fin k, V i) ^ (-2 : ℤ)) *
        ((∏ i : Fin k, (((h.J i).factorial : ℝ) / (V i) ^ (h.J i))) / d) := by
  have hVprod_ne : (∏ i : Fin k, V i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hV i
  have hP_cast : (h.shimProduct : ℝ) = ∏ i : Fin k, ((h.J i : ℝ) + 1) := by
    unfold HeteroShim.shimProduct
    push_cast
    rfl
  have hP_ne : (h.shimProduct : ℝ) ≠ 0 := by exact_mod_cast h.shimProduct_pos.ne'
  have hnum_factor :
      (∏ i : Fin k, (((h.J i + 1).factorial : ℝ) / (V i) ^ (h.J i + 1))) =
        (∏ i : Fin k, ((h.J i : ℝ) + 1)) * (∏ i : Fin k, V i)⁻¹ *
          (∏ i : Fin k, (((h.J i).factorial : ℝ) / (V i) ^ (h.J i))) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfac : ((h.J i + 1).factorial : ℝ) = ((h.J i : ℝ) + 1) * ((h.J i).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, pow_succ]
    have hVi : V i ≠ 0 := hV i
    have hVp : (V i) ^ (h.J i) ≠ 0 := pow_ne_zero _ hVi
    field_simp [hVi, hVp]
  rw [hnum_factor, ← hP_cast, zpow_neg, zpow_ofNat]
  field_simp [hD, hd, hVprod_ne, hP_ne]

/-- Exact dyadic ratio bounds: if `0 < D` and `d ∈ [D, 2D)`, then `1/2 < D / d ≤ 1`. -/
theorem dyadic_ratio_bounds {D d : ℝ} (hD : 0 < D) (hlo : D ≤ d) (hhi : d < 2 * D) :
    (1 : ℝ) / 2 < D / d ∧ D / d ≤ 1 := by
  have hd : 0 < d := lt_of_lt_of_le hD hlo
  refine ⟨?_, (div_le_one hd).mpr hlo⟩
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd]
  linarith

/-- Norm bound `‖((D / d : ℝ) : ℂ)‖ ≤ 1` for `0 < D ≤ d`. -/
lemma norm_dyadic_ratio_le_one {D d : ℝ} (hD : 0 < D) (hlo : D ≤ d) :
    ‖((D / d : ℝ) : ℂ)‖ ≤ 1 := by
  have hd : 0 < d := lt_of_lt_of_le hD hlo
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hD hd)]
  exact (div_le_one hd).mpr hlo

/-- Entrywise dominance preserves the weighted Schur test bound. -/
theorem weighted_schur_test_entry_le {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    (K K' : S → S → ℂ) {R_row C_col : ℝ}
    (hdom : ∀ x y, ‖K' x y‖ ≤ ‖K x y‖)
    (hrow : ∀ x, ∑ y : S, ‖K x y‖ ≤ R_row)
    (hcol : ∀ y, ∑ x : S, (μ x / μ y) * ‖K x y‖ ≤ C_col)
    (f : S → ℂ) :
    weightedNormSq μ (kernelOp K' f) ≤ R_row * C_col * weightedNormSq μ f := by
  refine weighted_schur_test hμ K' ?_ ?_ f
  · intro x
    exact le_trans (Finset.sum_le_sum fun y _ => hdom x y) (hrow x)
  · intro y
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hcol y)
    exact mul_le_mul_of_nonneg_left (hdom x y) (div_nonneg (hμ x).le (hμ y).le)

/-- Multiplying kernel entries `K x y` by the explicit dyadic factor `D / d(x, y)` with
`d(x, y) ∈ [D, 2D)` preserves the exact `weighted_schur_test` bound with zero exponent loss. -/
theorem weighted_schur_test_dyadic_ratio {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    (K : S → S → ℂ) (d : S → S → ℝ) {D R_row C_col : ℝ} (hD : 0 < D)
    (hd_lo : ∀ x y, D ≤ d x y) (hd_hi : ∀ x y, d x y < 2 * D)
    (hrow : ∀ x, ∑ y : S, ‖K x y‖ ≤ R_row)
    (hcol : ∀ y, ∑ x : S, (μ x / μ y) * ‖K x y‖ ≤ C_col)
    (f : S → ℂ) :
    weightedNormSq μ (kernelOp (fun x y => ((D / d x y : ℝ) : ℂ) * K x y) f) ≤
      R_row * C_col * weightedNormSq μ f := by
  refine weighted_schur_test_entry_le hμ K (fun x y => ((D / d x y : ℝ) : ℂ) * K x y) ?_ hrow hcol f
  intro x y
  have hrat := dyadic_ratio_bounds hD (hd_lo x y) (hd_hi x y)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hrat.1])]
  exact mul_le_of_le_one_left (norm_nonneg _) hrat.2

end HeteroShimAndDyadicRatio

/-! ## Section 3: Good-State Failure Measure Union Bound (Good State Tests 1 & 2) -/

section GoodStateUnionBound

/-- Geometric separation tail sum bound:
if adjacent window scales satisfy `r_sep * lam i ≤ lam (i + 1)` with `r_sep > 1` and
`0 ≤ c_win i ≤ c_max`, then `lam 0 ≤ lam i_*` and
`∑_{i < i_*} c_win i * lam i ≤ (c_max / (r_sep - 1)) * lam i_*`. -/
lemma sum_geom_sep_le {k : ℕ} (hk : 0 < k) (lam c_win : Fin k → ℝ)
    {c_max r_sep : ℝ} (hc_max : 0 ≤ c_max) (hr_sep : 1 < r_sep)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hc_le : ∀ i, c_win i ≤ c_max)
    (hgeom : ∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩)
    (i_star : Fin k) :
    lam ⟨0, hk⟩ ≤ lam i_star ∧
    ∑ i ∈ Finset.univ.filter (· < i_star), c_win i * lam i ≤
      (c_max / (r_sep - 1)) * lam i_star := by
  have hr_pos : 0 < r_sep := by linarith
  have hstep : ∀ d : ℕ, ∀ (i j : Fin k), j.val = i.val + d → r_sep ^ d * lam i ≤ lam j := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have hEq : i = j := Fin.ext (by omega)
      subst hEq; simp
    | succ d ih =>
      intro i j hij
      let m : Fin k := ⟨i.val + d, by omega⟩
      have hm : r_sep ^ d * lam i ≤ lam m := ih i m rfl
      have hnext : r_sep * lam m ≤ lam ⟨m.val + 1, by dsimp only [m]; omega⟩ :=
        hgeom m (by dsimp only [m]; omega)
      have hmj : (⟨m.val + 1, by dsimp only [m]; omega⟩ : Fin k) = j := Fin.ext (by dsimp only [m]; omega)
      rw [hmj] at hnext
      calc r_sep ^ (d + 1) * lam i
          = r_sep * (r_sep ^ d * lam i) := by rw [pow_succ']; ring
        _ ≤ r_sep * lam m := mul_le_mul_of_nonneg_left hm hr_pos.le
        _ ≤ lam j := hnext
  have hlam0_le : lam ⟨0, hk⟩ ≤ lam i_star := by
    have h1 := hstep i_star.val ⟨0, hk⟩ i_star (by simp)
    have hpow : (1 : ℝ) ≤ r_sep ^ i_star.val := one_le_pow₀ hr_sep.le
    calc lam ⟨0, hk⟩ = 1 * lam ⟨0, hk⟩ := (one_mul _).symm
      _ ≤ r_sep ^ i_star.val * lam ⟨0, hk⟩ := mul_le_mul_of_nonneg_right hpow (hlam_nn _)
      _ ≤ lam i_star := h1
  refine ⟨hlam0_le, ?_⟩
  let q : ℝ := r_sep⁻¹
  have hq_pos : 0 < q := inv_pos.mpr hr_pos
  have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ hr_sep
  have hgeom_sum : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, q ^ m ≤ 1 / (r_sep - 1) := by
    intro n
    have htel : (1 - q) * ∑ m ∈ Finset.Icc 1 n, q ^ m = q - q ^ (n + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
        rw [pow_succ]
        ring
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hle_q : (1 - q) * ∑ m ∈ Finset.Icc 1 n, q ^ m ≤ q := by
      rw [htel]
      linarith [pow_nonneg hq_pos.le (n + 1)]
    have hdiv : ∑ m ∈ Finset.Icc 1 n, q ^ m ≤ q / (1 - q) :=
      (le_div_iff₀' h1q_pos).mpr hle_q
    have heq : q / (1 - q) = 1 / (r_sep - 1) := by
      dsimp only [q]
      have hne1 : r_sep - 1 ≠ 0 := by linarith
      field_simp [hr_pos.ne', hne1]
    rwa [heq] at hdiv
  have hterm : ∀ i ∈ Finset.univ.filter (· < i_star),
      c_win i * lam i ≤ c_max * lam i_star * q ^ (i_star.val - i.val) := by
    intro i hi
    have hlt : i < i_star := (Finset.mem_filter.mp hi).2
    have hle := hstep (i_star.val - i.val) i i_star (by omega)
    have hlam_bound : lam i ≤ lam i_star * q ^ (i_star.val - i.val) := by
      have hpow_pos : 0 < r_sep ^ (i_star.val - i.val) := pow_pos hr_pos _
      have hdiv : lam i ≤ lam i_star / r_sep ^ (i_star.val - i.val) :=
        (le_div_iff₀' hpow_pos).mpr hle
      simpa [q, div_eq_mul_inv, inv_pow] using hdiv
    calc c_win i * lam i
        ≤ c_max * lam i := mul_le_mul_of_nonneg_right (hc_le i) (hlam_nn i)
      _ ≤ c_max * (lam i_star * q ^ (i_star.val - i.val)) :=
          mul_le_mul_of_nonneg_left hlam_bound hc_max
      _ = c_max * lam i_star * q ^ (i_star.val - i.val) := by ring
  let S_lt := Finset.univ.filter (fun i : Fin k => i < i_star)
  have hinj : Set.InjOn (fun i : Fin k => i_star.val - i.val) (S_lt : Set (Fin k)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁.val < i_star.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have h2 : i₂.val < i_star.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    exact Fin.ext (by dsimp only at heq; omega)
  have hsub : S_lt.image (fun i : Fin k => i_star.val - i.val) ⊆ Finset.Icc 1 i_star.val := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have hlt : i.val < i_star.val := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
  calc ∑ i ∈ S_lt, c_win i * lam i
      ≤ ∑ i ∈ S_lt, c_max * lam i_star * q ^ (i_star.val - i.val) := Finset.sum_le_sum hterm
    _ = (c_max * lam i_star) * ∑ i ∈ S_lt, q ^ (i_star.val - i.val) := (Finset.mul_sum _ _ _).symm
    _ = (c_max * lam i_star) * ∑ m ∈ S_lt.image (fun i : Fin k => i_star.val - i.val), q ^ m := by
        rw [Finset.sum_image hinj]
    _ ≤ (c_max * lam i_star) * ∑ m ∈ Finset.Icc 1 i_star.val, q ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hq_pos.le _)
          (mul_nonneg hc_max (hlam_nn i_star))
    _ ≤ (c_max * lam i_star) * (1 / (r_sep - 1)) :=
        mul_le_mul_of_nonneg_left (hgeom_sum i_star.val) (mul_nonneg hc_max (hlam_nn i_star))
    _ = (c_max / (r_sep - 1)) * lam i_star := by ring

/-- Cardinality bound on the Test 2 product set `DZ` for any nonempty return subset `I`:
if `D_set.card ≤ P_shim` and `(P i).card ≤ exp (c_win i * lam i)` with geometric separation, then
`((DZ).card : ℝ) ≤ P_shim * exp ((c_max / (r_sep - 1)) * lam (I.max' hI))`. -/
lemma card_DZ_le_exp_sep {k P_shim : ℕ} (hk : 0 < k)
    (D_set : Finset ℕ) (hD_card : D_set.card ≤ P_shim)
    (P : Fin k → Finset ℕ) (lam c_win : Fin k → ℝ)
    {c_max r_sep : ℝ} (hc_max : 0 ≤ c_max) (hr_sep : 1 < r_sep)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hc_nn : ∀ i, 0 ≤ c_win i) (hc_le : ∀ i, c_win i ≤ c_max)
    (hgeom : ∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩)
    (hP_card : ∀ i, ((P i).card : ℝ) ≤ Real.exp (c_win i * lam i))
    (I : Finset (Fin k)) (hI : I.Nonempty) :
    let i_star := I.max' hI
    let J_rem := I.erase i_star
    let DZ := (D_set ×ˢ Fintype.piFinset (fun i : J_rem => P i.1)).image
      (fun x => x.1 * ∏ i : J_rem, x.2 i)
    (DZ.card : ℝ) ≤ (P_shim : ℝ) * Real.exp ((c_max / (r_sep - 1)) * lam i_star) := by
  intro i_star J_rem DZ
  have hcard_nat : DZ.card ≤ D_set.card * ∏ i : J_rem, (P i.1).card := by
    calc DZ.card
        ≤ (D_set ×ˢ Fintype.piFinset (fun i : J_rem => P i.1)).card := Finset.card_image_le
      _ = D_set.card * (Fintype.piFinset (fun i : J_rem => P i.1)).card := Finset.card_product _ _
      _ = D_set.card * ∏ i : J_rem, (P i.1).card := by rw [Fintype.card_piFinset]
  have hsub_lt : J_rem ⊆ Finset.univ.filter (· < i_star) := by
    intro i hi
    have hne : i ≠ i_star := (Finset.mem_erase.mp hi).1
    have hmem : i ∈ I := (Finset.mem_erase.mp hi).2
    have hle : i ≤ i_star := Finset.le_max' I i hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne hle hne⟩
  have hprod_le : (∏ i : J_rem, ((P i.1).card : ℝ)) ≤
      Real.exp ((c_max / (r_sep - 1)) * lam i_star) := by
    calc ∏ i : J_rem, ((P i.1).card : ℝ)
        ≤ ∏ i : J_rem, Real.exp (c_win i.1 * lam i.1) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hP_card i.1)
      _ = Real.exp (∑ i : J_rem, c_win i.1 * lam i.1) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ i ∈ J_rem, c_win i * lam i) := by
          congr 1; exact Finset.sum_coe_sort J_rem (fun i => c_win i * lam i)
      _ ≤ Real.exp (∑ i ∈ Finset.univ.filter (· < i_star), c_win i * lam i) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub_lt
            fun i _ _ => mul_nonneg (hc_nn i) (hlam_nn i))
      _ ≤ Real.exp ((c_max / (r_sep - 1)) * lam i_star) :=
          Real.exp_le_exp.mpr
            (sum_geom_sep_le hk lam c_win hc_max hr_sep hlam_nn hc_le hgeom i_star).2
  calc (DZ.card : ℝ)
      ≤ ((D_set.card * ∏ i : J_rem, (P i.1).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (D_set.card : ℝ) * ∏ i : J_rem, ((P i.1).card : ℝ) := by push_cast; rfl
    _ ≤ (P_shim : ℝ) * Real.exp ((c_max / (r_sep - 1)) * lam i_star) :=
        mul_le_mul (by exact_mod_cast hD_card) hprod_le
          (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Good-State Test 1 failure measure bound expressed directly in terms of `GoodStateTest1` and
`Y ^ (-1/2)`:
`volume {r ∈ [0, 1) | ¬ ∀ d ∈ D_set, GoodStateTest1 Y d r} ≤ ofReal (2 * P_shim * Y ^ (-1/2))`. -/
theorem goodStateTest1_fail_measure_rpow
    (D_set : Finset ℕ) (hD : ∀ d ∈ D_set, d ≠ 0) {P_shim : ℕ} (hD_card : D_set.card ≤ P_shim)
    {Y : ℝ} (hY : 0 < Y) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 | ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r)} ≤
      ENNReal.ofReal (2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ))) := by
  let L_t : ℕ := ⌊Y ^ (1 / 5 : ℝ)⌋₊
  have hY15_nn : 0 ≤ Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg hY.le _
  have hset_eq :
      {r ∈ Set.Ico (0 : ℝ) 1 | ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r)} =
      {r ∈ Set.Ico (0 : ℝ) 1 |
        ¬ (∀ d ∈ D_set, ∀ l ∈ Finset.Icc 1 L_t,
            Y ^ (-0.7 : ℝ) < circDist ((l : ℝ) * (d : ℝ) * r))} := by
    ext r
    simp only [Set.mem_ofPred_eq, GoodStateTest1, Finset.mem_Icc]
    have hexp : (-0.7 : ℝ) = -7 / 10 := by norm_num
    rw [hexp]
    constructor <;> rintro ⟨hr, hfail⟩ <;> refine ⟨hr, fun h => hfail ?_⟩
    · intro d hd l hl1 hl_le
      exact h d hd l ⟨hl1, (Nat.le_floor_iff hY15_nn).mpr hl_le⟩
    · intro d hd l ⟨hl1, hl_le⟩
      exact h d hd l hl1 ((Nat.le_floor_iff hY15_nn).mp hl_le)
  rw [hset_eq]
  have hbase := goodStateTest1_fail_measure D_set hD L_t hY
  refine le_trans hbase (ENNReal.ofReal_le_ofReal ?_)
  have hLt_le : (L_t : ℝ) ≤ Y ^ (1 / 5 : ℝ) := Nat.floor_le hY15_nn
  have hD_le : (D_set.card : ℝ) ≤ (P_shim : ℝ) := by exact_mod_cast hD_card
  have hpow_comb : Y ^ (1 / 5 : ℝ) * Y ^ (-0.7 : ℝ) = Y ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hY]
    congr 1; norm_num
  calc 2 * (D_set.card : ℝ) * (L_t : ℝ) * Y ^ (-0.7 : ℝ)
      ≤ 2 * (P_shim : ℝ) * Y ^ (1 / 5 : ℝ) * Y ^ (-0.7 : ℝ) := by
        have h1 : 2 * (D_set.card : ℝ) * (L_t : ℝ) ≤ 2 * (P_shim : ℝ) * Y ^ (1 / 5 : ℝ) := by
          gcongr
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hY.le _)
    _ = 2 * (P_shim : ℝ) * (Y ^ (1 / 5 : ℝ) * Y ^ (-0.7 : ℝ)) := by ring
    _ = 2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by rw [hpow_comb]

/-- Phase failure set for Good-State Test 2 at a subset `I : Finset (Fin k)` (empty when `I = ∅`). -/
def badTest2Set {k : ℕ} (Tf_set DZ : Finset (Fin k) → Finset ℕ) (w : Finset (Fin k) → ℕ → ℝ)
    (lam : Fin k → ℝ) (I : Finset (Fin k)) : Set ℝ :=
  if hI : I.Nonempty then
    {r ∈ Set.Ico (0 : ℝ) 1 |
      Real.exp (-lam (I.max' hI) / 4) <
        ∑ T_f ∈ badTfSet (Tf_set I) (DZ I) (lam (I.max' hI)) r, w I T_f}
  else ∅

/-- **Good-State Total Failure Measure Union Bound (Tests 1 & 2 across all `2^k - 1` nonempty `I`)**:
when windows satisfy geometric separation `r_sep > 1 + (8/3) * c_max`
(`γ_sep = 3/4 - 2 * c_max / (r_sep - 1) > 0`), the total Lebesgue measure in `[0, 1)` of phases
failing Test 1 or Test 2 for any nonempty `I ⊆ Fin k` is at most
`2 * P_shim * Y^(-1/2) + 2^k * 200 * P_shim^2 * exp (-γ_sep * λ₁)`. -/
theorem good_state_total_fail_measure_le {k P_shim : ℕ} (hk : 0 < k)
    (D_set : Finset ℕ) (hD : ∀ d ∈ D_set, d ≠ 0) (hD_card : D_set.card ≤ P_shim)
    {Y : ℝ} (hY : 0 < Y)
    (lam : Fin k → ℝ) {c_max r_sep : ℝ} (hc_max : 0 ≤ c_max)
    (hr_sep : 1 + (8 / 3 : ℝ) * c_max < r_sep)
    (hlam_ge : ∀ i : Fin k, lam ⟨0, hk⟩ ≤ lam i)
    (Tf_set DZ : Finset (Fin k) → Finset ℕ) (w : Finset (Fin k) → ℕ → ℝ)
    (hTf_pos : ∀ (I : Finset (Fin k)), I.Nonempty → ∀ T_f ∈ Tf_set I, T_f ≠ 0)
    (hw_nn : ∀ (I : Finset (Fin k)), I.Nonempty → ∀ T_f ∈ Tf_set I, 0 ≤ w I T_f)
    (hw_sum : ∀ (I : Finset (Fin k)), I.Nonempty → ∑ T_f ∈ Tf_set I, w I T_f = 1)
    (hDZ_card : ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
      ((DZ I).card : ℝ) ≤ (P_shim : ℝ) * Real.exp ((c_max / (r_sep - 1)) * lam (I.max' hI))) :
    let γ_sep : ℝ := 3 / 4 - 2 * c_max / (r_sep - 1)
    let lam₁ : ℝ := lam ⟨0, hk⟩
    0 < γ_sep ∧
    volume {r ∈ Set.Ico (0 : ℝ) 1 |
      ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r) ∨
      ∃ (I : Finset (Fin k)) (hI : I.Nonempty),
        Real.exp (-lam (I.max' hI) / 4) <
          ∑ T_f ∈ badTfSet (Tf_set I) (DZ I) (lam (I.max' hI)) r, w I T_f} ≤
      ENNReal.ofReal
        (2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
          (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
  intro γ_sep lam₁
  have hr_sub_pos : 0 < r_sep - 1 := by linarith
  have hγ_pos : 0 < γ_sep := by
    dsimp only [γ_sep]
    rw [sub_pos, div_lt_iff₀ hr_sub_pos]
    linarith
  refine ⟨hγ_pos, ?_⟩
  let NonemptyI : Finset (Finset (Fin k)) := Finset.univ.filter Finset.Nonempty
  have hsub :
      {r ∈ Set.Ico (0 : ℝ) 1 |
        ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r) ∨
        ∃ (I : Finset (Fin k)) (hI : I.Nonempty),
          Real.exp (-lam (I.max' hI) / 4) <
            ∑ T_f ∈ badTfSet (Tf_set I) (DZ I) (lam (I.max' hI)) r, w I T_f} ⊆
      {r ∈ Set.Ico (0 : ℝ) 1 | ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r)} ∪
        ⋃ I ∈ NonemptyI, badTest2Set Tf_set DZ w lam I := by
    intro r ⟨hr_mem, hfail⟩
    rcases hfail with h1 | ⟨I, hI, h2⟩
    · exact Or.inl ⟨hr_mem, h1⟩
    · right
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩) ?_
      simp only [badTest2Set, hI, ↓reduceDIte]
      exact ⟨hr_mem, h2⟩
  have hTest2_each : ∀ I ∈ NonemptyI,
      volume (badTest2Set Tf_set DZ w lam I) ≤
        ENNReal.ofReal (200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
    intro I hImem
    have hI : I.Nonempty := (Finset.mem_filter.mp hImem).2
    simp only [badTest2Set, hI, ↓reduceDIte]
    have hbase := goodStateTest2_fail_measure (Tf_set I) (DZ I) (w I) (lam (I.max' hI))
      (hTf_pos I hI) (hw_nn I hI) (hw_sum I hI)
    refine le_trans hbase (ENNReal.ofReal_le_ofReal ?_)
    have hDZsq : ((DZ I).card : ℝ) ^ 2 ≤
        (P_shim : ℝ) ^ 2 * Real.exp (2 * (c_max / (r_sep - 1)) * lam (I.max' hI)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hDZ_card I hI) 2
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      convert h1 using 3
      push_cast; ring
    have hexp_comb :
        Real.exp (2 * (c_max / (r_sep - 1)) * lam (I.max' hI)) *
            Real.exp (-3 * lam (I.max' hI) / 4) =
          Real.exp (-γ_sep * lam (I.max' hI)) := by
      rw [← Real.exp_add]
      congr 1; dsimp only [γ_sep]; ring
    have hexp_mono : Real.exp (-γ_sep * lam (I.max' hI)) ≤ Real.exp (-γ_sep * lam₁) := by
      apply Real.exp_le_exp.mpr
      have := hlam_ge (I.max' hI)
      dsimp only [lam₁]
      nlinarith
    calc 200 * ((DZ I).card : ℝ) ^ 2 * Real.exp (-3 * lam (I.max' hI) / 4)
        ≤ 200 * ((P_shim : ℝ) ^ 2 * Real.exp (2 * (c_max / (r_sep - 1)) * lam (I.max' hI))) *
            Real.exp (-3 * lam (I.max' hI) / 4) := by
          gcongr
      _ = 200 * (P_shim : ℝ) ^ 2 *
            (Real.exp (2 * (c_max / (r_sep - 1)) * lam (I.max' hI)) *
              Real.exp (-3 * lam (I.max' hI) / 4)) := by ring
      _ = 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam (I.max' hI)) := by rw [hexp_comb]
      _ ≤ 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁) := by gcongr
  have hcard_le : NonemptyI.card ≤ 2 ^ k := by
    calc NonemptyI.card ≤ (Finset.univ : Finset (Finset (Fin k))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ k := by simp [Fintype.card_finset]
  have hTest2_sum :
      volume (⋃ I ∈ NonemptyI, badTest2Set Tf_set DZ w lam I) ≤
        ENNReal.ofReal ((2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
    calc volume (⋃ I ∈ NonemptyI, badTest2Set Tf_set DZ w lam I)
        ≤ ∑ I ∈ NonemptyI, volume (badTest2Set Tf_set DZ w lam I) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _I ∈ NonemptyI, ENNReal.ofReal (200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) :=
          Finset.sum_le_sum hTest2_each
      _ = (NonemptyI.card : ℝ≥0∞) *
            ENNReal.ofReal (200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
          simp [Finset.sum_const]
      _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
          gcongr
      _ = ENNReal.ofReal ((2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; ring
  calc volume {r ∈ Set.Ico (0 : ℝ) 1 |
          ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r) ∨
          ∃ (I : Finset (Fin k)) (hI : I.Nonempty),
            Real.exp (-lam (I.max' hI) / 4) <
              ∑ T_f ∈ badTfSet (Tf_set I) (DZ I) (lam (I.max' hI)) r, w I T_f}
      ≤ volume ({r ∈ Set.Ico (0 : ℝ) 1 | ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r)} ∪
          ⋃ I ∈ NonemptyI, badTest2Set Tf_set DZ w lam I) := measure_mono hsub
    _ ≤ volume {r ∈ Set.Ico (0 : ℝ) 1 | ¬ (∀ d ∈ D_set, GoodStateTest1 Y (d : ℝ) r)} +
          volume (⋃ I ∈ NonemptyI, badTest2Set Tf_set DZ w lam I) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ))) +
          ENNReal.ofReal ((2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) :=
        add_le_add (goodStateTest1_fail_measure_rpow D_set hD hD_card hY) hTest2_sum
    _ = ENNReal.ofReal
          (2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
            (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
        rw [← ENNReal.ofReal_add]
        · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Real.rpow_nonneg hY.le _)
        · positivity

/-- **Explicit Stretched-Exponential Decay of Good-State Failure Measure**:
with `c_sep := min (1/8) (γ_sep / 2) > 0`, whenever `P_shim ≤ L^k`, `λ₁ ≥ L^α`, and
`Y ≥ (1/4) * exp λ₁` (e.g. `Y ≥ exp λ₁`), the failure measure bound is
`≤ C * exp (-c_sep * L^α)` for all `L ≥ 1`. -/
theorem good_state_fail_measure_exp_decay (k : ℕ) {α γ_sep : ℝ}
    (hα : 0 < α) (hγ : 0 < γ_sep) :
    let c_sep : ℝ := min (1 / 8) (γ_sep / 2)
    0 < c_sep ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ (P_shim : ℕ) (L Y lam₁ : ℝ),
        1 ≤ L → (P_shim : ℝ) ≤ L ^ k → L ^ α ≤ lam₁ →
        (1 / 4 : ℝ) * Real.exp lam₁ ≤ Y →
        2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
            (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁) ≤
          C * Real.exp (-c_sep * L ^ α) := by
  intro c_sep
  have hc_sep_pos : 0 < c_sep := lt_min (by norm_num) (by linarith)
  have hc_sep_le1 : c_sep ≤ 1 / 8 := min_le_left _ _
  have hc_sep_le2 : c_sep ≤ γ_sep / 2 := min_le_right _ _
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := rpow_mul_exp_neg_rpow_le (p := (k : ℝ)) (Nat.cast_nonneg k) hα
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := rpow_mul_exp_neg_rpow_le (p := (2 * k : ℝ)) (by positivity) hα
    (by linarith : (0 : ℝ) < γ_sep / 2)
  refine ⟨hc_sep_pos, 4 * C₁ + (2 ^ k : ℝ) * 200 * C₂, by positivity, ?_⟩
  intro P_shim L Y lam₁ hL hP hlam hY
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hY_rpow : Y ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.exp (-lam₁ / 2) := by
    have h1 : Y ^ (-(1 / 2 : ℝ)) ≤ ((1 / 4 : ℝ) * Real.exp lam₁) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hY (by norm_num)
    have h2 : ((1 / 4 : ℝ) * Real.exp lam₁) ^ (-(1 / 2 : ℝ)) = 2 * Real.exp (-lam₁ / 2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (Real.exp_pos lam₁).le]
      have hq : ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) = 2 := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have he : (Real.exp lam₁) ^ (-(1 / 2 : ℝ)) = Real.exp (-lam₁ / 2) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [hq, he]
    linarith
  have hterm1 : 2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) ≤
      (4 * C₁) * Real.exp (-c_sep * L ^ α) := by
    have hLk : (P_shim : ℝ) ≤ L ^ (k : ℝ) := by rwa [Real.rpow_natCast]
    have hexp1 : Real.exp (-lam₁ / 2) ≤ Real.exp (-(1 / 4 : ℝ) * L ^ α) * Real.exp (-c_sep * L ^ α) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hLa_nn : 0 ≤ L ^ α := Real.rpow_nonneg hL_pos.le α
      nlinarith
    calc 2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ))
        ≤ 2 * L ^ (k : ℝ) * (2 * Real.exp (-lam₁ / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLk (by norm_num)) hY_rpow
            (Real.rpow_nonneg hY_pos.le _) (by positivity)
      _ = 4 * (L ^ (k : ℝ) * Real.exp (-lam₁ / 2)) := by ring
      _ ≤ 4 * (L ^ (k : ℝ) * (Real.exp (-(1 / 4 : ℝ) * L ^ α) * Real.exp (-c_sep * L ^ α))) := by
          gcongr
      _ = 4 * (L ^ (k : ℝ) * Real.exp (-(1 / 4 : ℝ) * L ^ α)) * Real.exp (-c_sep * L ^ α) := by ring
      _ ≤ (4 * C₁) * Real.exp (-c_sep * L ^ α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hC₁ L hL) (by norm_num))
            (Real.exp_pos _).le
  have hterm2 : (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁) ≤
      ((2 ^ k : ℝ) * 200 * C₂) * Real.exp (-c_sep * L ^ α) := by
    have hP2 : (P_shim : ℝ) ^ 2 ≤ L ^ ((2 * k : ℝ)) := by
      calc (P_shim : ℝ) ^ 2
          ≤ (L ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2
        _ = L ^ (2 * k) := by rw [← pow_mul, mul_comm]
        _ = L ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast L (2 * k)).symm
        _ = L ^ (2 * (k : ℝ)) := by push_cast; rfl
    have hexp2 : Real.exp (-γ_sep * lam₁) ≤
        Real.exp (-(γ_sep / 2) * L ^ α) * Real.exp (-c_sep * L ^ α) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hLa_nn : 0 ≤ L ^ α := Real.rpow_nonneg hL_pos.le α
      nlinarith
    calc (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)
        ≤ (2 ^ k : ℝ) * 200 * L ^ (2 * (k : ℝ)) *
            (Real.exp (-(γ_sep / 2) * L ^ α) * Real.exp (-c_sep * L ^ α)) := by
          gcongr
      _ = (2 ^ k : ℝ) * 200 * (L ^ (2 * (k : ℝ)) * Real.exp (-(γ_sep / 2) * L ^ α)) *
            Real.exp (-c_sep * L ^ α) := by ring
      _ ≤ ((2 ^ k : ℝ) * 200 * C₂) * Real.exp (-c_sep * L ^ α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hC₂ L hL) (by positivity))
            (Real.exp_pos _).le
  linarith

/-- Super-polynomial decay corollary: the good-state failure measure is `≪_A L ^ (-A)` for
every `A : ℝ`. -/
theorem good_state_fail_measure_rpow_decay (k : ℕ) {α γ_sep : ℝ}
    (hα : 0 < α) (hγ : 0 < γ_sep) (A : ℝ) :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ (P_shim : ℕ) (L Y lam₁ : ℝ),
        1 ≤ L → (P_shim : ℝ) ≤ L ^ k → L ^ α ≤ lam₁ →
        (1 / 4 : ℝ) * Real.exp lam₁ ≤ Y →
        2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
            (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁) ≤
          C_A * L ^ (-A) := by
  obtain ⟨hc_sep_pos, C, hC_pos, hdec⟩ := good_state_fail_measure_exp_decay k hα hγ
  obtain ⟨C', hC'_pos, hpow⟩ := exp_neg_rpow_le_const_mul_rpow hα hc_sep_pos A
  refine ⟨C * C', mul_pos hC_pos hC'_pos, fun P_shim L Y lam₁ hL hP hlam hY => ?_⟩
  calc 2 * (P_shim : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
          (2 ^ k : ℝ) * 200 * (P_shim : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)
      ≤ C * Real.exp (-(min (1 / 8) (γ_sep / 2)) * L ^ α) := hdec P_shim L Y lam₁ hL hP hlam hY
    _ ≤ C * (C' * L ^ (-A)) := mul_le_mul_of_nonneg_left (hpow L hL) hC_pos.le
    _ = (C * C') * L ^ (-A) := by ring

end GoodStateUnionBound

/-! ## Section 4: Single-Step Model Operator Norms (`unlink-min`, `link-raw`, `link-maj`) -/

section SingleStepOperators

/-! ### 4.0 Weighted `L²(μ)` Operator Norm Interface -/

/-- Operator norm bound `‖T‖_{L²(μ)} ≤ B` expressed as `0 ≤ B` and
`‖T f‖_μ² ≤ B² * ‖f‖_μ²` for all `f : S → ℂ`. -/
def WeightedOpNormLe {S : Type*} [Fintype S] (μ : S → ℝ) (T : (S → ℂ) → (S → ℂ)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ f : S → ℂ, weightedNormSq μ (T f) ≤ B ^ 2 * weightedNormSq μ f

lemma weightedNormSq_nonneg {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (f : S → ℂ) :
    0 ≤ weightedNormSq μ f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hμ s) (sq_nonneg _)

lemma WeightedOpNormLe.mono {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {T : (S → ℂ) → (S → ℂ)} {B B' : ℝ} (hT : WeightedOpNormLe μ T B) (hBB' : B ≤ B') :
    WeightedOpNormLe μ T B' := by
  refine ⟨le_trans hT.1 hBB', fun f => ?_⟩
  calc weightedNormSq μ (T f)
      ≤ B ^ 2 * weightedNormSq μ f := hT.2 f
    _ ≤ B' ^ 2 * weightedNormSq μ f :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.1 hBB' 2) (weightedNormSq_nonneg hμ f)

lemma WeightedOpNormLe.zero {S : Type*} [Fintype S] {μ : S → ℝ} :
    WeightedOpNormLe μ (fun _ _ => (0 : ℂ)) 0 := by
  refine ⟨le_rfl, fun f => ?_⟩
  unfold weightedNormSq
  simp

lemma WeightedOpNormLe.add {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {T₁ T₂ : (S → ℂ) → (S → ℂ)} {B₁ B₂ : ℝ}
    (h₁ : WeightedOpNormLe μ T₁ B₁) (h₂ : WeightedOpNormLe μ T₂ B₂) :
    WeightedOpNormLe μ (fun f s => T₁ f s + T₂ f s) (B₁ + B₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun f => ?_⟩
  let a : S → ℝ := fun s => Real.sqrt (μ s) * ‖T₁ f s‖
  let b : S → ℝ := fun s => Real.sqrt (μ s) * ‖T₂ f s‖
  have ha_sq : ∑ s : S, a s ^ 2 = weightedNormSq μ (T₁ f) := by
    unfold weightedNormSq
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hμ s)]
  have hb_sq : ∑ s : S, b s ^ 2 = weightedNormSq μ (T₂ f) := by
    unfold weightedNormSq
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (hμ s)]
  have hab_nn : 0 ≤ ∑ s : S, a s * b s :=
    Finset.sum_nonneg fun s _ => mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hcs : ∑ s : S, a s * b s ≤ B₁ * B₂ * weightedNormSq μ f := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) a b
    rw [ha_sq, hb_sq] at h1
    have hE := weightedNormSq_nonneg hμ f
    have h2 : (∑ s : S, a s * b s) ^ 2 ≤ (B₁ * B₂ * weightedNormSq μ f) ^ 2 := by
      calc (∑ s : S, a s * b s) ^ 2
          ≤ weightedNormSq μ (T₁ f) * weightedNormSq μ (T₂ f) := h1
        _ ≤ (B₁ ^ 2 * weightedNormSq μ f) * (B₂ ^ 2 * weightedNormSq μ f) :=
            mul_le_mul (h₁.2 f) (h₂.2 f) (weightedNormSq_nonneg hμ _) (by positivity)
        _ = (B₁ * B₂ * weightedNormSq μ f) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg h₁.1 h₂.1) hE]
  have hpt : ∀ s : S, μ s * ‖T₁ f s + T₂ f s‖ ^ 2 ≤ a s ^ 2 + 2 * (a s * b s) + b s ^ 2 := by
    intro s
    have htri : ‖T₁ f s + T₂ f s‖ ^ 2 ≤ (‖T₁ f s‖ + ‖T₂ f s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hmul := mul_le_mul_of_nonneg_left htri (hμ s)
    have hid : μ s * (‖T₁ f s‖ + ‖T₂ f s‖) ^ 2 = a s ^ 2 + 2 * (a s * b s) + b s ^ 2 := by
      dsimp only [a, b]
      have hsq : Real.sqrt (μ s) * Real.sqrt (μ s) = μ s := Real.mul_self_sqrt (hμ s)
      calc μ s * (‖T₁ f s‖ + ‖T₂ f s‖) ^ 2
          = (Real.sqrt (μ s) * Real.sqrt (μ s)) * (‖T₁ f s‖ + ‖T₂ f s‖) ^ 2 := by rw [hsq]
        _ = (Real.sqrt (μ s) * ‖T₁ f s‖) ^ 2 +
            2 * ((Real.sqrt (μ s) * ‖T₁ f s‖) * (Real.sqrt (μ s) * ‖T₂ f s‖)) +
            (Real.sqrt (μ s) * ‖T₂ f s‖) ^ 2 := by ring
    linarith
  calc weightedNormSq μ (fun s => T₁ f s + T₂ f s)
      ≤ ∑ s : S, (a s ^ 2 + 2 * (a s * b s) + b s ^ 2) := Finset.sum_le_sum fun s _ => hpt s
    _ = (∑ s : S, a s ^ 2) + 2 * (∑ s : S, a s * b s) + (∑ s : S, b s ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = weightedNormSq μ (T₁ f) + 2 * (∑ s : S, a s * b s) + weightedNormSq μ (T₂ f) := by
        rw [ha_sq, hb_sq]
    _ ≤ B₁ ^ 2 * weightedNormSq μ f + 2 * (B₁ * B₂ * weightedNormSq μ f) +
          B₂ ^ 2 * weightedNormSq μ f := by linarith [h₁.2 f, h₂.2 f, hcs]
    _ = (B₁ + B₂) ^ 2 * weightedNormSq μ f := by ring

lemma WeightedOpNormLe.neg {S : Type*} [Fintype S] {μ : S → ℝ}
    {T : (S → ℂ) → (S → ℂ)} {B : ℝ} (hT : WeightedOpNormLe μ T B) :
    WeightedOpNormLe μ (fun f s => -T f s) B := by
  refine ⟨hT.1, fun f => ?_⟩
  have heq : weightedNormSq μ (fun s => -T f s) = weightedNormSq μ (T f) := by
    unfold weightedNormSq
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [heq]; exact hT.2 f

lemma WeightedOpNormLe.sub {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    {T₁ T₂ : (S → ℂ) → (S → ℂ)} {B₁ B₂ : ℝ}
    (h₁ : WeightedOpNormLe μ T₁ B₁) (h₂ : WeightedOpNormLe μ T₂ B₂) :
    WeightedOpNormLe μ (fun f s => T₁ f s - T₂ f s) (B₁ + B₂) := by
  simpa [sub_eq_add_neg] using h₁.add hμ h₂.neg

lemma WeightedOpNormLe.finset_sum {S ι : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (I : Finset ι) (T : ι → (S → ℂ) → (S → ℂ)) (B : ι → ℝ)
    (hT : ∀ i ∈ I, WeightedOpNormLe μ (T i) (B i)) :
    WeightedOpNormLe μ (fun f s => ∑ i ∈ I, T i f s) (∑ i ∈ I, B i) := by
  induction I using Finset.induction_on with
  | empty => simpa using WeightedOpNormLe.zero
  | @insert a I ha ih =>
    have hhead : WeightedOpNormLe μ (T a) (B a) := hT a (Finset.mem_insert_self a I)
    have htail : WeightedOpNormLe μ (fun f s => ∑ i ∈ I, T i f s) (∑ i ∈ I, B i) :=
      ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    have hcomb := hhead.add hμ htail
    simpa [Finset.sum_insert ha] using hcomb

lemma WeightedOpNormLe.of_schur {S : Type*} [Fintype S] {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    (K : S → S → ℂ) {R_row C_col : ℝ} (hR : 0 ≤ R_row) (hC : 0 ≤ C_col)
    (hrow : ∀ s, ∑ s' : S, ‖K s s'‖ ≤ R_row)
    (hcol : ∀ s', ∑ s : S, (μ s / μ s') * ‖K s s'‖ ≤ C_col) :
    WeightedOpNormLe μ (kernelOp K) (Real.sqrt (R_row * C_col)) := by
  refine ⟨Real.sqrt_nonneg _, fun f => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg hR hC)]
  exact weighted_schur_test hμ K hrow hcol f

/-! ### 4.1 `unlink-min` Single-Step Operator Norm Bound -/

/-- Bridge between `BilinearSplit.majorArcs` and `Unlink.IsMinorArc`:
every point `θ ∈ [0, 1) \ majorArcs L A₀ Y` satisfies `IsMinorArc (L ^ A₀) Y θ`. -/
theorem isMinorArc_of_notMem_majorArcs {L_val A₀ Y θ : ℝ}
    (hL : 0 < L_val) (hY : 0 < Y)
    (hIco : θ ∈ Set.Ico (0 : ℝ) 1) (hnot : θ ∉ majorArcs L_val A₀ Y) :
    IsMinorArc (L_val ^ A₀) Y θ := by
  intro a q hq1 hqL hcop
  have hq_pos : 0 < q := by omega
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let j : ℕ := (a % (q : ℤ)).toNat
  have hrem_nn : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a hqZ_pos.ne'
  have hrem_lt : a % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a hqZ_pos
  have hj_cast : (j : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hj_lt : j < q := by omega
  have hdiv_mod : a = (q : ℤ) * (a / (q : ℤ)) + (j : ℤ) := by
    rw [hj_cast, Int.mul_ediv_add_emod]
  have hcop_j : Nat.Coprime j q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd j q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpj : p ∣ j := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left j q)
    have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right j q)
    have hpjZ : (p : ℤ) ∣ (j : ℤ) := Int.natCast_dvd_natCast.mpr hpj
    have hpqZ : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hpq
    have hpaZ : (p : ℤ) ∣ a := by
      rw [hdiv_mod]
      exact dvd_add (dvd_mul_of_dvd_left hpqZ _) hpjZ
    have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp hpaZ
    have hpg : p ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd hpa hpq
    rw [hcop.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hnot_arc : θ ∉ majorArc L_val A₀ Y q j := by
    intro hmem
    apply hnot
    unfold majorArcs
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqL⟩) ?_
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hcop_j⟩) hmem
  have htd_gt : 2 * L_val ^ A₀ / Y < torusDist (θ - (j : ℝ) / (q : ℝ)) := by
    by_contra hle
    push Not at hle
    exact hnot_arc ⟨hIco, hle⟩
  have hrat_shift : θ - (j : ℝ) / (q : ℝ) = (θ - (a : ℝ) / (q : ℝ)) + ((a / (q : ℤ) : ℤ) : ℝ) := by
    have hdivR : (a : ℝ) = (q : ℝ) * ((a / (q : ℤ) : ℤ) : ℝ) + (j : ℝ) := by exact_mod_cast hdiv_mod
    rw [hdivR]
    field_simp [hqR_pos.ne']
    ring
  have htd_le_abs : torusDist (θ - (j : ℝ) / (q : ℝ)) ≤ |θ - (a : ℝ) / (q : ℝ)| := by
    rw [hrat_shift, torusDist_add_int]
    simpa using torusDist_le_abs_sub_int (θ - (a : ℝ) / (q : ℝ)) 0
  have hLA_pos : 0 < L_val ^ A₀ := Real.rpow_pos_of_pos hL A₀
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hlt_2 : L_val ^ A₀ / ((q : ℝ) * Y) < 2 * L_val ^ A₀ / Y := by
    have h1 : L_val ^ A₀ / ((q : ℝ) * Y) ≤ L_val ^ A₀ / Y :=
      div_le_div_of_nonneg_left hLA_pos.le hY (by nlinarith)
    have h2 : L_val ^ A₀ / Y < 2 * L_val ^ A₀ / Y := by
      rw [div_lt_div_iff₀ hY hY]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  exact lt_of_lt_of_le (lt_trans hlt_2 htd_gt) htd_le_abs

/-- Self-contained `L²` Cauchy-Schwarz inequality for Bochner integrals of continuous complex
functions over measurable subsets `S ⊆ [0, 1)`. -/
lemma norm_setIntegral_sq_le_setIntegral_norm_sq {S : Set ℝ}
    (hS_sub : S ⊆ Set.Ico (0 : ℝ) 1) {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ θ in S, g θ‖ ^ 2 ≤ ∫ θ in S, ‖g θ‖ ^ 2 := by
  have hvol_le : volume S ≤ 1 := by
    calc volume S ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hS_sub
      _ = 1 := by rw [Real.volume_Ico]; simp
  have hvol_lt : volume S < ∞ := lt_of_le_of_lt hvol_le ENNReal.one_lt_top
  have hvol_real_le : volume.real S ≤ 1 := by
    rw [Measure.real_def]
    calc (volume S).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
      _ = 1 := by simp
  let f : ℝ → ℝ := fun θ => ‖g θ‖
  have hf_cont : Continuous f := hg.norm
  have hf_int : IntegrableOn f S volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set (hS_sub.trans Set.Ico_subset_Icc_self)
  have hf2_int : IntegrableOn (fun θ => f θ ^ 2) S volume :=
    (hf_cont.pow 2).continuousOn.integrableOn_Icc.mono_set (hS_sub.trans Set.Ico_subset_Icc_self)
  have hnorm_le : ‖∫ θ in S, g θ‖ ≤ ∫ θ in S, f θ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have hsq_le : ‖∫ θ in S, g θ‖ ^ 2 ≤ (∫ θ in S, f θ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs : (∫ θ in S, f θ) ^ 2 ≤ volume.real S * ∫ θ in S, f θ ^ 2 := by
    by_cases hvol0 : volume.real S = 0
    · have hv0 : volume S = 0 := by
        rw [Measure.real_def] at hvol0
        exact (ENNReal.toReal_eq_zero_iff (volume S)).mp hvol0 |>.resolve_right hvol_lt.ne
      rw [MeasureTheory.setIntegral_measure_zero _ hv0]
      simp [hvol0]
    · have hvol_pos : 0 < volume.real S := lt_of_le_of_ne MeasureTheory.measureReal_nonneg (Ne.symm hvol0)
      let t : ℝ := (∫ θ in S, f θ) / volume.real S
      have hquad_nn : 0 ≤ ∫ θ in S, (f θ - t) ^ 2 :=
        MeasureTheory.integral_nonneg fun θ => sq_nonneg (f θ - t)
      have hconst_int : IntegrableOn (fun _ : ℝ => t ^ 2) S volume :=
        integrableOn_const hvol_lt.ne
      have hlin_int : IntegrableOn (fun θ : ℝ => 2 * t * f θ) S volume := hf_int.const_mul (2 * t)
      have hsub_int : IntegrableOn (fun θ : ℝ => f θ ^ 2 - 2 * t * f θ) S volume :=
        hf2_int.sub hlin_int
      have hexpand : ∫ θ in S, (f θ - t) ^ 2 =
          (∫ θ in S, f θ ^ 2) - 2 * t * (∫ θ in S, f θ) + t ^ 2 * volume.real S := by
        have hfun : (fun θ : ℝ => (f θ - t) ^ 2) =
            (fun θ => (f θ ^ 2 - 2 * t * f θ) + t ^ 2) := by ext θ; ring
        rw [hfun, MeasureTheory.integral_add hsub_int hconst_int,
            MeasureTheory.integral_sub hf2_int hlin_int,
            MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
        ring
      rw [hexpand] at hquad_nn
      have hident : (∫ θ in S, f θ ^ 2) - 2 * t * (∫ θ in S, f θ) + t ^ 2 * volume.real S =
          (∫ θ in S, f θ ^ 2) - (∫ θ in S, f θ) ^ 2 / volume.real S := by
        dsimp only [t]
        field_simp [hvol_pos.ne']
        ring
      rw [hident, sub_nonneg, div_le_iff₀ hvol_pos, mul_comm] at hquad_nn
      exact hquad_nn
  have hf2_nn : 0 ≤ ∫ θ in S, f θ ^ 2 := MeasureTheory.integral_nonneg fun θ => sq_nonneg (f θ)
  calc ‖∫ θ in S, g θ‖ ^ 2
      ≤ (∫ θ in S, f θ) ^ 2 := hsq_le
    _ ≤ volume.real S * ∫ θ in S, f θ ^ 2 := hcs
    _ ≤ 1 * ∫ θ in S, f θ ^ 2 := mul_le_mul_of_nonneg_right hvol_real_le hf2_nn
    _ = ∫ θ in S, ‖g θ‖ ^ 2 := one_mul _

/-- **Integrated Minor-Arc Determinant Fiber Bound (with explicit `D / d ≤ 1` factor)**:
integrating `((D / d) * unlinkDetKernel Y θ)` over the minor arcs `Set.Ico 0 1 \ majorArcs L A₀ Y`
preserves the exact `unlink_min_operator_bound` norm bound. -/
theorem unlink_min_integrated_fiber_bound {Y L A₀ β C_box C_log D d_val : ℝ} {A' B' : ℕ}
    (hY : 16 ≤ Y) (hL : 2 ≤ L) (hA₀ : 0 < A₀) (hC_box : 1 ≤ C_box)
    (hD : 0 < D) (hd : D ≤ d_val)
    (hLQY : L ^ A₀ ≤ Y) (hlogY : 1 + Real.log Y ≤ C_log * L ^ β)
    (hA' : 1 ≤ A') (hB' : 1 ≤ B')
    (hAB : (A' : ℝ) * (B' : ℝ) ≤ C_box * Y)
    (hA_le : (A' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hB_le : (B' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (x : Vec2 → ℂ) :
    let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
    let minor : Set ℝ := Set.Ico (0 : ℝ) 1 \ majorArcs L A₀ Y
    ∑ k ∈ R_box,
        ‖∑ l ∈ R_box, (∫ θ in minor, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l) * x l‖ ^ 2 ≤
      (192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)) ^ 2 *
        ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
  intro R_box minor
  have hY_pos : 0 < Y := by linarith
  have hL_pos : 0 < L := by linarith
  have hminor_sub : minor ⊆ Set.Ico (0 : ℝ) 1 := Set.sdiff_subset
  have hvol_le : volume minor ≤ 1 := by
    calc volume minor ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono hminor_sub
      _ = 1 := by rw [Real.volume_Ico]; simp
  have hvol_real_le : volume.real minor ≤ 1 := by
    rw [Measure.real_def]
    calc (volume minor).toReal ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
      _ = 1 := by simp
  have hcont_ker : ∀ k l : Vec2,
      Continuous (fun θ : ℝ => ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l) := by
    intro k l
    unfold unlinkDetKernel eReal
    fun_prop
  have hint_ker : ∀ k l : Vec2,
      IntegrableOn (fun θ : ℝ => ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l) minor volume :=
    fun k l => (hcont_ker k l).continuousOn.integrableOn_Icc.mono_set
      (hminor_sub.trans Set.Ico_subset_Icc_self)
  have hcont_row : ∀ k : Vec2,
      Continuous (fun θ : ℝ => ∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l) :=
    fun k => continuous_finsetSum R_box fun l _ => hcont_ker k l
  have hswap_k : ∀ k ∈ R_box,
      ∑ l ∈ R_box, (∫ θ in minor, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l) * x l =
        ∫ θ in minor, ∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l := by
    intro k _
    have hmul : ∀ l ∈ R_box,
        (∫ θ in minor, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l) * x l =
          ∫ θ in minor, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l :=
      fun l _ => (MeasureTheory.integral_mul_const (x l) _).symm
    rw [Finset.sum_congr rfl hmul, MeasureTheory.integral_finsetSum R_box (fun l _ => hint_ker k l)]
  have hnorm_rat : ‖((D / d_val : ℝ) : ℂ)‖ ≤ 1 := norm_dyadic_ratio_le_one hD hd
  let B_val : ℝ := 192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)
  have hpt_θ : ∀ θ ∈ minor,
      ∑ k ∈ R_box, ‖∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2 ≤
        B_val ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
    intro θ hθ
    have hminor_θ : IsMinorArc (L ^ A₀) Y θ :=
      isMinorArc_of_notMem_majorArcs hL_pos hY_pos hθ.1 hθ.2
    have hbase := unlink_min_operator_bound hY hL hA₀ hC_box hLQY hlogY hA' hB' hAB hA_le hB_le
      hminor_θ x
    have hfac : ∀ k ∈ R_box,
        ‖∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2 ≤
          ‖∑ l ∈ R_box, unlinkDetKernel Y θ k l * x l‖ ^ 2 := by
      intro k _
      have hpull : ∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l =
          ((D / d_val : ℝ) : ℂ) * ∑ l ∈ R_box, unlinkDetKernel Y θ k l * x l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hpull, norm_mul, mul_pow]
      have hsq1 : ‖((D / d_val : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
        calc ‖((D / d_val : ℝ) : ℂ)‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_rat 2
          _ = 1 := one_pow 2
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    exact le_trans (Finset.sum_le_sum hfac) hbase
  have hint_sq : ∀ k ∈ R_box,
      IntegrableOn (fun θ : ℝ =>
        ‖∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2) minor volume :=
    fun k _ => (((hcont_row k).norm).pow 2).continuousOn.integrableOn_Icc.mono_set
      (hminor_sub.trans Set.Ico_subset_Icc_self)
  have hconst_int : IntegrableOn (fun _ : ℝ => B_val ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2) minor volume :=
    integrableOn_const (lt_of_le_of_lt hvol_le ENNReal.one_lt_top).ne
  have hsum_int : IntegrableOn (fun θ : ℝ =>
      ∑ k ∈ R_box, ‖∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2)
      minor volume :=
    MeasureTheory.integrable_finsetSum R_box fun k hk => hint_sq k hk
  calc ∑ k ∈ R_box,
          ‖∑ l ∈ R_box, (∫ θ in minor, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l) * x l‖ ^ 2
      = ∑ k ∈ R_box,
          ‖∫ θ in minor, ∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [hswap_k k hk]
    _ ≤ ∑ k ∈ R_box,
          ∫ θ in minor, ‖∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => norm_setIntegral_sq_le_setIntegral_norm_sq hminor_sub (hcont_row k)
    _ = ∫ θ in minor, ∑ k ∈ R_box,
          ‖∑ l ∈ R_box, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l * x l‖ ^ 2 :=
        (MeasureTheory.integral_finsetSum R_box hint_sq).symm
    _ ≤ ∫ _θ in minor, (B_val ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2) := by
        refine MeasureTheory.setIntegral_mono_on hsum_int hconst_int
          (measurableSet_Ico.diff (measurableSet_majorArcs L A₀ Y)) hpt_θ
    _ = volume.real minor * (B_val ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ 1 * (B_val ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hvol_real_le
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = B_val ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 := one_mul _

/-- Combining `Unlink.unlink_lattice_box_bounds` (under `GoodStateTest1`) with
`unlink_min_integrated_fiber_bound` yields a reduced `SL₂(ℤ)` box on which the integrated
minor-arc determinant fiber operator has norm `≤ 192 C_box (C_log L^(β - A₀) + Y^(-1/10) log Y)`. -/
theorem unlink_min_fiber_from_test1 {Y L A₀ β C_log D d_val r_plus C₁ C₂ : ℝ}
    (hY : 16 ≤ Y) (hL : 2 ≤ L) (hA₀ : 0 < A₀)
    (hD : 0 < D) (hd_ge1 : 1 ≤ d_val) (hd : D ≤ d_val)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hLQY : L ^ A₀ ≤ Y) (hlogY : 1 + Real.log Y ≤ C_log * L ^ β)
    (htest1 : GoodStateTest1 Y d_val r_plus) :
    let C' : ℝ := max 2 (2 * (C₁ + C₂))
    let C_box : ℝ := 4 * C' ^ 2
    ∃ (A' B' : ℕ), 1 ≤ A' ∧ 1 ≤ B' ∧
      (A' : ℝ) * (B' : ℝ) ≤ C_box * Y ∧
      (A' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ) ∧
      (B' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ) ∧
      ∀ x : Vec2 → ℂ,
        let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
        let minor : Set ℝ := Set.Ico (0 : ℝ) 1 \ majorArcs L A₀ Y
        ∑ k ∈ R_box,
            ‖∑ l ∈ R_box, (∫ θ in minor, ((D / d_val : ℝ) : ℂ) * unlinkDetKernel Y θ k l) * x l‖ ^ 2 ≤
          (192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)) ^ 2 *
            ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
  obtain ⟨_, _, _, _, A', B', _, _, _, _, _, _, _, hA', hB', hAB, hA_le, hB_le, _⟩ :=
    unlink_lattice_box_bounds hY hd_ge1 hC₁ hC₂ htest1
  have hC'_ge2 : 2 ≤ max 2 (2 * (C₁ + C₂)) := le_max_left _ _
  have hCbox_ge1 : 1 ≤ 4 * (max 2 (2 * (C₁ + C₂))) ^ 2 := by nlinarith
  exact ⟨A', B', hA', hB', hAB, hA_le, hB_le, fun x =>
    unlink_min_integrated_fiber_bound hY hL hA₀ hCbox_ge1 hD hd hLQY hlogY hA' hB' hAB hA_le hB_le x⟩

/-- **Single-Step `unlink-min` Operator Norm Bound**:
wraps `cauchy_schwarz_divisor_operator_norm_le` (canceling `P_shim = h.shimProduct` divisors)
with the `(a, b) > 1` diagonal collision error `O((1 + L^{3 A₀}) * Δ)` to yield
`‖E_unlink‖ ≤ C * (L^(β - A₀) + Y^(-1/10) * log Y + (1 + L^(3 A₀)) * Δ)`. -/
theorem unlink_min_step_norm_le {S δ : Type*} [Fintype S] [DecidableEq δ]
    {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    {k : ℕ} (h : HeteroShim k)
    (D_all : Finset δ) (D_of : S → Finset δ)
    (hsub : ∀ s : S, D_of s ⊆ D_all)
    (hcard : ∀ s : S, (D_of s).card ≤ h.shimProduct)
    (g_fiber : δ → (S → ℂ) → (S → ℂ)) (E_coll : (S → ℂ) → (S → ℂ))
    {L Y A₀ β Δ C_main C_log C_coll : ℝ}
    (hL : 0 < L) (hY : 1 ≤ Y) (hΔ : 0 ≤ Δ)
    (hC_main : 0 ≤ C_main) (hC_log : 0 ≤ C_log)
    (hfiber : ∀ f : S → ℂ, ∃ E_fib : δ → ℝ,
      (∀ d ∈ D_all,
        ∑ s ∈ Finset.univ.filter (fun s : S => d ∈ D_of s), μ s * ‖g_fiber d f s‖ ^ 2 ≤
          (C_main * (C_log * L ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)) ^ 2 * E_fib d) ∧
      ∑ d ∈ D_all, E_fib d ≤ (h.shimProduct : ℝ) * weightedNormSq μ f)
    (hcoll : WeightedOpNormLe μ E_coll (C_coll * (1 + L ^ (3 * A₀)) * Δ)) :
    let E_unlink : (S → ℂ) → (S → ℂ) :=
      fun f s => (1 / (h.shimProduct : ℂ)) * (∑ d ∈ D_of s, g_fiber d f s) + E_coll f s
    let C_tot : ℝ := max (C_main * max C_log 1) C_coll
    WeightedOpNormLe μ E_unlink
      (C_tot * (L ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y + (1 + L ^ (3 * A₀)) * Δ)) := by
  intro E_unlink C_tot
  let B_main : ℝ := C_main * (C_log * L ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)
  have hY_pos : 0 < Y := by linarith
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hB_main_nn : 0 ≤ B_main := by
    dsimp only [B_main]
    exact mul_nonneg hC_main
      (add_nonneg (mul_nonneg hC_log (Real.rpow_nonneg hL.le _))
        (mul_nonneg (Real.rpow_nonneg hY_pos.le _) hlogY_nn))
  have hmain : WeightedOpNormLe μ
      (fun f s => (1 / (h.shimProduct : ℂ)) * ∑ d ∈ D_of s, g_fiber d f s) B_main := by
    refine ⟨hB_main_nn, fun f => ?_⟩
    obtain ⟨E_fib, hfib_d, hfib_sum⟩ := hfiber f
    have hcs := cauchy_schwarz_divisor_operator_norm_le
      (Finset.univ : Finset S) D_all D_of h.shimProduct h.shimProduct_pos
      (fun s _ => hsub s) (fun s _ => hcard s)
      (fun d s => ((Real.sqrt (μ s) : ℝ) : ℂ) * g_fiber d f s)
      E_fib B_main (weightedNormSq μ f)
      (fun d hd => by
        have hrew : ∑ s ∈ Finset.univ.filter (fun s : S => d ∈ D_of s),
            ‖((Real.sqrt (μ s) : ℝ) : ℂ) * g_fiber d f s‖ ^ 2 =
            ∑ s ∈ Finset.univ.filter (fun s : S => d ∈ D_of s), μ s * ‖g_fiber d f s‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hμ s).le]
        rw [hrew]; exact hfib_d d hd)
      hfib_sum
    have hlhs : weightedNormSq μ (fun s => (1 / (h.shimProduct : ℂ)) * ∑ d ∈ D_of s, g_fiber d f s) =
        ∑ s : S, ‖(1 / (h.shimProduct : ℂ)) *
          ∑ d ∈ D_of s, ((Real.sqrt (μ s) : ℝ) : ℂ) * g_fiber d f s‖ ^ 2 := by
      unfold weightedNormSq
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfactor : (1 / (h.shimProduct : ℂ)) *
            ∑ d ∈ D_of s, ((Real.sqrt (μ s) : ℝ) : ℂ) * g_fiber d f s =
          ((Real.sqrt (μ s) : ℝ) : ℂ) *
            ((1 / (h.shimProduct : ℂ)) * ∑ d ∈ D_of s, g_fiber d f s) := by
        rw [← Finset.mul_sum]; ring
      symm
      rw [hfactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hμ s).le]
    rw [hlhs]
    exact hcs
  have hcomb := hmain.add (fun s => (hμ s).le) hcoll
  refine hcomb.mono (fun s => (hμ s).le) ?_
  have h1 : C_main * C_log ≤ C_tot := by
    dsimp only [C_tot]
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_left C_log 1) hC_main) (le_max_left _ _)
  have h2 : C_main ≤ C_tot := by
    calc C_main = C_main * 1 := (mul_one _).symm
      _ ≤ C_main * max C_log 1 := mul_le_mul_of_nonneg_left (le_max_right C_log 1) hC_main
      _ ≤ C_tot := le_max_left _ _
  have h3 : C_coll ≤ C_tot := le_max_right _ _
  have hterm_a : 0 ≤ L ^ (β - A₀) := Real.rpow_nonneg hL.le _
  have hterm_b : 0 ≤ Y ^ (-(1 / 10 : ℝ)) * Real.log Y :=
    mul_nonneg (Real.rpow_nonneg hY_pos.le _) hlogY_nn
  have hterm_c : 0 ≤ (1 + L ^ (3 * A₀)) * Δ :=
    mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hL.le _)) hΔ
  dsimp only [B_main]
  nlinarith

/-- Asymptotic `≤ (1/3) * L ^ (-E₁)` bound for `unlink-min` when `A₀ > E₁ + β`,
`Y ≥ exp (L ^ α)`, and `Δ ≤ C_Δ * exp (-L ^ α)`. -/
theorem unlink_min_step_norm_le_third {α β A₀ E₁ C_tot C_Δ : ℝ}
    (hα : 0 < α) (hA₀ : E₁ + β < A₀) (hC_tot : 0 ≤ C_tot) (hC_Δ : 0 ≤ C_Δ) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L Y Δ : ℝ), L₀ ≤ L → Real.exp (L ^ α) ≤ Y → 0 ≤ Δ → Δ ≤ C_Δ * Real.exp (-L ^ α) →
        C_tot * (L ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y + (1 + L ^ (3 * A₀)) * Δ) ≤
          (1 / 3 : ℝ) * L ^ (-E₁) := by
  let δ₁ : ℝ := A₀ - (E₁ + β)
  have hδ₁ : 0 < δ₁ := sub_pos.mpr hA₀
  obtain ⟨L₁, hL₁, hbound₁⟩ := exists_large_L_mul_rpow_le (C := 9 * C_tot) (by positivity) hδ₁
  -- Bound `Y^(-1/10) * log Y ≤ 20 * exp(-(1/20) * L^α)` via `log Y ≤ 20 * Y^(1/20)`.
  obtain ⟨C₂, hC₂_pos, hbound₂_exp⟩ :=
    exp_neg_rpow_le_const_mul_rpow hα (by norm_num : (0 : ℝ) < 1 / 20) (E₁ + 1)
  obtain ⟨L₂, hL₂, hbound₂⟩ :=
    exists_large_L_mul_rpow_le (C := 9 * C_tot * (20 * C₂)) (by positivity) zero_lt_one
  -- Bound `(1 + L^(3 * A₀)) * C_Δ * exp(-L^α)` via `exp(-L^α) ≤ C₃ * L^(-(max (3 * A₀) 0 + E₁ + 1))`.
  let p₃ : ℝ := max (3 * A₀) 0
  have hp₃_nn : 0 ≤ p₃ := le_max_right _ _
  have h3A₀_le : 3 * A₀ ≤ p₃ := le_max_left _ _
  obtain ⟨C₃, hC₃_pos, hbound₃_exp⟩ :=
    exp_neg_rpow_le_const_mul_rpow hα zero_lt_one (p₃ + E₁ + 1)
  obtain ⟨L₃, hL₃, hbound₃⟩ :=
    exists_large_L_mul_rpow_le (C := 9 * C_tot * (2 * C_Δ * C₃)) (by positivity) zero_lt_one
  refine ⟨max L₁ (max L₂ L₃), le_trans hL₁ (le_max_left _ _), fun L Y Δ hL hY hΔ_nn hΔ => ?_⟩
  have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_ge3 : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL2_val : 2 ≤ L := le_trans hL₁ hL_ge1
  have hL_ge_one : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hY_ge1 : 1 ≤ Y := le_trans (Real.one_le_exp (Real.rpow_nonneg hL_pos.le α)) hY
  have hY_pos : 0 < Y := by linarith
  have hLE₁_pos : 0 < L ^ (-E₁) := Real.rpow_pos_of_pos hL_pos (-E₁)
  -- Term 1: `C_tot * L^(β - A₀) ≤ (1/9) * L^(-E₁)`.
  have ht1 : C_tot * L ^ (β - A₀) ≤ (1 / 9 : ℝ) * L ^ (-E₁) := by
    have hsplit : L ^ (β - A₀) = L ^ (-δ₁) * L ^ (-E₁) := by
      rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [δ₁]; ring
    rw [hsplit]
    have h1 := hbound₁ L hL_ge1
    nlinarith
  -- Term 2: `C_tot * (Y^(-1/10) * log Y) ≤ (1/9) * L^(-E₁)`.
  have ht2 : C_tot * (Y ^ (-(1 / 10 : ℝ)) * Real.log Y) ≤ (1 / 9 : ℝ) * L ^ (-E₁) := by
    have hlogY : Real.log Y ≤ Y ^ (1 / 20 : ℝ) / (1 / 20 : ℝ) :=
      log_le_rpow_div (by norm_num) hY_ge1
    have hY_comb : Y ^ (-(1 / 10 : ℝ)) * Real.log Y ≤ 20 * Real.exp (-(1 / 20 : ℝ) * L ^ α) := by
      calc Y ^ (-(1 / 10 : ℝ)) * Real.log Y
          ≤ Y ^ (-(1 / 10 : ℝ)) * (Y ^ (1 / 20 : ℝ) / (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogY (Real.rpow_nonneg hY_pos.le _)
        _ = 20 * (Y ^ (-(1 / 10 : ℝ)) * Y ^ (1 / 20 : ℝ)) := by ring
        _ = 20 * Y ^ (-(1 / 20 : ℝ)) := by rw [← Real.rpow_add hY_pos]; congr 2; norm_num
        _ ≤ 20 * (Real.exp (L ^ α)) ^ (-(1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hY (by norm_num)) (by norm_num)
        _ = 20 * Real.exp (-(1 / 20 : ℝ) * L ^ α) := by
            rw [← Real.exp_mul]; congr 2; ring
    have hexp_le : Real.exp (-(1 / 20 : ℝ) * L ^ α) ≤ C₂ * L ^ (-(E₁ + 1)) := by
      have := hbound₂_exp L hL_ge_one
      simpa using this
    have hsplit : L ^ (-(E₁ + 1)) = L ^ (-1 : ℝ) * L ^ (-E₁) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have h2 := hbound₂ L hL_ge2
    calc C_tot * (Y ^ (-(1 / 10 : ℝ)) * Real.log Y)
        ≤ C_tot * (20 * Real.exp (-(1 / 20 : ℝ) * L ^ α)) :=
          mul_le_mul_of_nonneg_left hY_comb hC_tot
      _ ≤ C_tot * (20 * (C₂ * L ^ (-(E₁ + 1)))) := by gcongr
      _ = (C_tot * (20 * C₂) * L ^ (-1 : ℝ)) * L ^ (-E₁) := by rw [hsplit]; ring
      _ ≤ (1 / 9 : ℝ) * L ^ (-E₁) := by nlinarith
  -- Term 3: `C_tot * ((1 + L^(3 A₀)) * Δ) ≤ (1/9) * L^(-E₁)`.
  have ht3 : C_tot * ((1 + L ^ (3 * A₀)) * Δ) ≤ (1 / 9 : ℝ) * L ^ (-E₁) := by
    have h1L : 1 + L ^ (3 * A₀) ≤ 2 * L ^ p₃ := by
      have h1 : (1 : ℝ) ≤ L ^ p₃ := Real.one_le_rpow hL_ge_one hp₃_nn
      have h2 : L ^ (3 * A₀) ≤ L ^ p₃ := Real.rpow_le_rpow_of_exponent_le hL_ge_one h3A₀_le
      linarith
    have hexp_le : Real.exp (-L ^ α) ≤ C₃ * L ^ (-(p₃ + E₁ + 1)) := by
      simpa using hbound₃_exp L hL_ge_one
    have hsplit : L ^ p₃ * L ^ (-(p₃ + E₁ + 1)) = L ^ (-1 : ℝ) * L ^ (-E₁) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
    have h3 := hbound₃ L hL_ge3
    calc C_tot * ((1 + L ^ (3 * A₀)) * Δ)
        ≤ C_tot * ((2 * L ^ p₃) * (C_Δ * Real.exp (-L ^ α))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul h1L hΔ hΔ_nn (by positivity)) hC_tot
      _ ≤ C_tot * ((2 * L ^ p₃) * (C_Δ * (C₃ * L ^ (-(p₃ + E₁ + 1))))) := by gcongr
      _ = C_tot * (2 * C_Δ * C₃) * (L ^ p₃ * L ^ (-(p₃ + E₁ + 1))) := by ring
      _ = (C_tot * (2 * C_Δ * C₃) * L ^ (-1 : ℝ)) * L ^ (-E₁) := by rw [hsplit]; ring
      _ ≤ (1 / 9 : ℝ) * L ^ (-E₁) := by nlinarith
  linarith

/-! ### 4.2 `link-raw` Single-Step Operator Norm Bound (Arbitrary `1 ≤ |I| ≤ k`) -/

/-- Direct cardinality consequence of `Lifetimes.partial_return_unique_transition`:
for any nonempty `I ⊆ Fin k`, fixed `(p_*, ℓ_*) ∈ m_{i_*}`, and non-exceptional `T_f`,
at most ONE valid partial-return transition survives across ALL `P_shim` divisors `b ∣ c`
and ALL choices of `q_i` (`i ∈ I \ {i_*}`). -/
theorem link_raw_nonexceptional_card_le_one {k : ℕ}
    {P C_act : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hC_sub : ∀ i, C_act i ⊆ P i)
    {w w_hat : Vec2} (hbez : det2 w w_hat = 1) {ρ lam_star : ℝ}
    (I : Finset (Fin k)) (hI : I.Nonempty)
    {p_star : ℕ} (hp_star_mem : p_star ∈ P (I.max' hI))
    (hp_star_gt : 16 < p_star) (hp_star_exp : Real.exp lam_star < (p_star : ℝ))
    (hp_star_ndvd : ¬ p_star ∣ ValidPartialReturn.activeProd C_act)
    (ℓ_star : ProjLine p_star)
    {T_f : ℕ} (hTf_pos : 0 < T_f)
    (hTf_coprime : Nat.Coprime T_f (ValidPartialReturn.activeProd C_act))
    (hTest2 : ∀ (T₁ T₂ : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f),
      T₁.d * T₁.Z ≠ T₂.d * T₂.Z →
        100 * Real.exp (-lam_star) ≤
          circDist ((((T₁.d * T₁.Z : ℕ) : ℤ) - ((T₂.d * T₂.Z : ℕ) : ℤ) : ℝ) * (T_f : ℝ) * ρ))
    (Transitions : Finset (ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f))
    (hinj : ∀ T₁ ∈ Transitions, ∀ T₂ ∈ Transitions,
      (∀ i, T₁.b_i i = T₂.b_i i) →
      (∀ i ∈ I.erase (I.max' hI), T₁.q_i i = T₂.q_i i) →
      T₁.j₀ = T₂.j₀ → T₁.w' = T₂.w' → T₁ = T₂) :
    Transitions.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun T₁ hT₁ T₂ hT₂ => ?_
  have huniq := partial_return_unique_transition hP_prime hP_disj hC_sub hbez I hI
    hp_star_mem hp_star_gt hp_star_exp hp_star_ndvd ℓ_star hTf_pos hTf_coprime T₁ T₂
    (hTest2 T₁ T₂)
  exact hinj T₁ hT₁ T₂ hT₂ huniq.2.2.2.1 huniq.2.2.2.2.2.1 huniq.2.2.2.2.2.2.1 huniq.2.2.2.2.2.2.2

/-- Non-exceptional `link-raw` row-sum bound for `I ≠ ∅`:
summing a per-transition bound `≤ C_1 / P_shim` over `≤ M₀_mem` memory pairs `(p_*, ℓ_*) ∈ m_{i_*}`,
non-exceptional birth products `T_f` (with probability weights summing to `≤ 1`), and at most `1`
surviving transition per `(p_*, ℓ_*, T_f)` (from `link_raw_nonexceptional_card_le_one`) gives
total non-exceptional row sum `≤ C_1 * (M₀_mem : ℝ) / (P_shim : ℝ)`. -/
lemma link_raw_nonexceptional_row_sum_le {ι_mem ι_tf ι_tr : Type*}
    (Mem : Finset ι_mem) (M₀_mem P_shim : ℕ) (hMem_card : Mem.card ≤ M₀_mem)
    (Tf_good : Finset ι_tf) (w_tf : ι_tf → ℝ)
    (hw_nn : ∀ t ∈ Tf_good, 0 ≤ w_tf t) (hw_sum : ∑ t ∈ Tf_good, w_tf t ≤ 1)
    (Surv : ι_mem → ι_tf → Finset ι_tr)
    (hSurv_card : ∀ m ∈ Mem, ∀ t ∈ Tf_good, (Surv m t).card ≤ 1)
    (kerW : ι_mem → ι_tf → ι_tr → ℝ) {C_1 : ℝ} (hC_1 : 0 ≤ C_1)
    (hker_le : ∀ m ∈ Mem, ∀ t ∈ Tf_good, ∀ tr ∈ Surv m t,
      kerW m t tr ≤ C_1 * w_tf t / (P_shim : ℝ)) :
    ∑ m ∈ Mem, ∑ t ∈ Tf_good, ∑ tr ∈ Surv m t, kerW m t tr ≤
      C_1 * (M₀_mem : ℝ) / (P_shim : ℝ) := by
  have hinner : ∀ m ∈ Mem, ∀ t ∈ Tf_good,
      ∑ tr ∈ Surv m t, kerW m t tr ≤ C_1 * w_tf t / (P_shim : ℝ) := by
    intro m hm t ht
    calc ∑ tr ∈ Surv m t, kerW m t tr
        ≤ ∑ _tr ∈ Surv m t, (C_1 * w_tf t / (P_shim : ℝ)) :=
          Finset.sum_le_sum fun tr htr => hker_le m hm t ht tr htr
      _ = ((Surv m t).card : ℝ) * (C_1 * w_tf t / (P_shim : ℝ)) := by simp [Finset.sum_const]
      _ ≤ 1 * (C_1 * w_tf t / (P_shim : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSurv_card m hm t ht)
            (div_nonneg (mul_nonneg hC_1 (hw_nn t ht)) (Nat.cast_nonneg _))
      _ = C_1 * w_tf t / (P_shim : ℝ) := one_mul _
  have htf : ∀ m ∈ Mem, ∑ t ∈ Tf_good, ∑ tr ∈ Surv m t, kerW m t tr ≤ C_1 / (P_shim : ℝ) := by
    intro m hm
    calc ∑ t ∈ Tf_good, ∑ tr ∈ Surv m t, kerW m t tr
        ≤ ∑ t ∈ Tf_good, (C_1 * w_tf t / (P_shim : ℝ)) :=
          Finset.sum_le_sum fun t ht => hinner m hm t ht
      _ = (C_1 / (P_shim : ℝ)) * ∑ t ∈ Tf_good, w_tf t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ (C_1 / (P_shim : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hw_sum (div_nonneg hC_1 (Nat.cast_nonneg _))
      _ = C_1 / (P_shim : ℝ) := mul_one _
  calc ∑ m ∈ Mem, ∑ t ∈ Tf_good, ∑ tr ∈ Surv m t, kerW m t tr
      ≤ ∑ _m ∈ Mem, (C_1 / (P_shim : ℝ)) := Finset.sum_le_sum htf
    _ = (Mem.card : ℝ) * (C_1 / (P_shim : ℝ)) := by simp [Finset.sum_const]
    _ ≤ (M₀_mem : ℝ) * (C_1 / (P_shim : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hMem_card) (div_nonneg hC_1 (Nat.cast_nonneg _))
    _ = C_1 * (M₀_mem : ℝ) / (P_shim : ℝ) := by ring

/-- Multi-window adjoint swap ratio identity and uniform bound via `Lifetimes.lifetime_adjoint_swap`:
the product across all `k` windows of the state-and-step adjoint ratio equals
`(∏_{i ∈ S} V_i) / (∏_{i ∈ I} V_i) ≤ (max V_max V_min⁻¹) ^ k`. -/
theorem multiwindow_adjoint_swap_ratio {k : ℕ} (S I : Finset (Fin k))
    (V : Fin k → ℝ) {V_min V_max : ℝ} (hV_min : 0 < V_min)
    (hV_lo : ∀ i, V_min ≤ V i) (hV_hi : ∀ i, V i ≤ V_max)
    (c m : Fin k → Finset ℕ) (a b : Fin k → ℕ)
    (hb : ∀ i, b i ∈ c i) (ha : ∀ i, a i ∉ c i) (hdisj : ∀ i, Disjoint (c i) (m i))
    (hI_iff : ∀ i, i ∈ I ↔ a i ∈ m i) :
    let c' : Fin k → Finset ℕ := fun i => insert (a i) ((c i).erase (b i))
    let m' : Fin k → Finset ℕ := fun i =>
      (if i ∈ S then insert (b i) else id) (if i ∈ I then (m i).erase (a i) else m i)
    (∏ i : Fin k,
      (windowStateWeight (V i) (c i) (m i) * windowStepWeight (V i) (i ∈ S) (i ∈ I) (a i)) /
      (windowStateWeight (V i) (c' i) (m' i) * windowStepWeight (V i) (i ∈ I) (i ∈ S) (b i))) =
      (∏ i ∈ S, V i) / (∏ i ∈ I, V i) ∧
    (∏ i ∈ S, V i) / (∏ i ∈ I, V i) ≤ (max V_max V_min⁻¹) ^ k := by
  intro c' m'
  have hV_pos : ∀ i, 0 < V i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hV_ne : ∀ i, V i ≠ 0 := fun i => (hV_pos i).ne'
  have hswap : ∀ i : Fin k,
      (windowStateWeight (V i) (c i) (m i) * windowStepWeight (V i) (i ∈ S) (i ∈ I) (a i)) /
      (windowStateWeight (V i) (c' i) (m' i) * windowStepWeight (V i) (i ∈ I) (i ∈ S) (b i)) =
      if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1 := fun i =>
    lifetime_adjoint_swap (hV_ne i) (hb i) (ha i) (hdisj i) (i ∈ S) (i ∈ I) (hI_iff i)
  have hprod_eq :
      (∏ i : Fin k, if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1) =
        (∏ i ∈ S, V i) / (∏ i ∈ I, V i) := by
    have hcancel := adjoint_swap_block_cancel S I V hV_ne
    have hS_ne : (∏ i ∈ S, V i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hV_ne i
    have hinvS : ∏ i ∈ S, (V i)⁻¹ = (∏ i ∈ S, V i)⁻¹ := by rw [Finset.prod_inv_distrib]
    have hinvI : ∏ i ∈ I, (V i)⁻¹ = (∏ i ∈ I, V i)⁻¹ := by rw [Finset.prod_inv_distrib]
    rw [hinvS, hinvI] at hcancel
    calc (∏ i : Fin k, if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1)
        = (∏ i : Fin k, if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1) *
            ((∏ i ∈ S, V i)⁻¹ * (∏ i ∈ S, V i)) := by rw [inv_mul_cancel₀ hS_ne, mul_one]
      _ = ((∏ i : Fin k, if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1) *
            (∏ i ∈ S, V i)⁻¹) * (∏ i ∈ S, V i) := by ring
      _ = (∏ i ∈ I, V i)⁻¹ * (∏ i ∈ S, V i) := by rw [hcancel]
      _ = (∏ i ∈ S, V i) / (∏ i ∈ I, V i) := by rw [div_eq_inv_mul]
  refine ⟨by rw [Finset.prod_congr rfl fun i _ => hswap i, hprod_eq], ?_⟩
  rw [← hprod_eq]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hV_le : V_min ≤ V_max :=
      le_trans (hV_lo ⟨0, Nat.pos_of_ne_zero hk0⟩) (hV_hi ⟨0, Nat.pos_of_ne_zero hk0⟩)
    have h1_le : (1 : ℝ) ≤ max V_max V_min⁻¹ := by
      rcases le_total 1 V_max with h1 | h1
      · exact le_trans h1 (le_max_left _ _)
      · have hmin_le1 : V_min ≤ 1 := le_trans hV_le h1
        have hinv_ge1 : 1 ≤ V_min⁻¹ := (one_le_inv₀ hV_min).mpr hmin_le1
        exact le_trans hinv_ge1 (le_max_right _ _)
    calc (∏ i : Fin k, if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1)
        ≤ ∏ _i : Fin k, max V_max V_min⁻¹ := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · split_ifs
            · exact (hV_pos i).le
            · exact inv_nonneg.mpr (hV_pos i).le
            · exact zero_le_one
          · split_ifs
            · exact le_trans (hV_hi i) (le_max_left _ _)
            · exact le_trans (inv_anti₀ hV_min (hV_lo i)) (le_max_right _ _)
            · exact h1_le
      _ = (max V_max V_min⁻¹) ^ k := by simp [Finset.prod_const]

/-- Single `(S, I)` block Schur-test norm bound for `link-raw` (any `S ∪ I ≠ ∅`) using
adjoint swap (`S ↔ I`). -/
lemma link_raw_block_norm_le {S_st : Type*} [Fintype S_st] {μ : S_st → ℝ} (hμ : ∀ s, 0 < μ s)
    {k : ℕ} (K : Finset (Fin k) → Finset (Fin k) → S_st → S_st → ℂ)
    {C_V C_0 ε_link : ℝ} (hC_V : 0 ≤ C_V) (hC_0 : 0 ≤ C_0) (hε_nn : 0 ≤ ε_link)
    (hε_le : ε_link ≤ C_0)
    (hrow_I : ∀ S I : Finset (Fin k), I.Nonempty → ∀ x : S_st, ∑ y : S_st, ‖K S I x y‖ ≤ ε_link)
    (hrow_empty : ∀ S : Finset (Fin k), ∀ x : S_st, ∑ y : S_st, ‖K S ∅ x y‖ ≤ C_0)
    (hadj_col : ∀ S I : Finset (Fin k), ∀ y : S_st,
      ∑ x : S_st, (μ x / μ y) * ‖K S I x y‖ ≤ C_V * ∑ x : S_st, ‖K I S y x‖)
    {S I : Finset (Fin k)} (hSI : (S ∪ I).Nonempty) :
    WeightedOpNormLe μ (kernelOp (K S I)) (Real.sqrt (C_V * C_0 * ε_link)) := by
  by_cases hI : I.Nonempty
  · have hcol : ∀ y : S_st, ∑ x : S_st, (μ x / μ y) * ‖K S I x y‖ ≤ C_V * C_0 := by
      intro y
      have hswap_row : ∑ x : S_st, ‖K I S y x‖ ≤ C_0 := by
        by_cases hS : S.Nonempty
        · exact le_trans (hrow_I I S hS y) hε_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
          exact hrow_empty I y
      exact le_trans (hadj_col S I y) (mul_le_mul_of_nonneg_left hswap_row hC_V)
    have hschur := WeightedOpNormLe.of_schur hμ (K S I) hε_nn (mul_nonneg hC_V hC_0)
      (hrow_I S I hI) hcol
    convert hschur using 1
    congr 1; ring
  · have hI_eq : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    subst hI_eq
    have hS : S.Nonempty := by simpa using hSI
    have hcol : ∀ y : S_st, ∑ x : S_st, (μ x / μ y) * ‖K S ∅ x y‖ ≤ C_V * ε_link := by
      intro y
      exact le_trans (hadj_col S ∅ y) (mul_le_mul_of_nonneg_left (hrow_I ∅ S hS y) hC_V)
    have hschur := WeightedOpNormLe.of_schur hμ (K S ∅) hC_0 (mul_nonneg hC_V hε_nn)
      (hrow_empty S) hcol
    convert hschur using 1
    congr 1; ring

/-- **Single-Step `link-raw` Operator Norm Bound (`S ∪ I ≠ ∅`)**:
combining non-exceptional partial-return uniqueness (`≤ C_1 * M₀_mem / P_shim`),
exceptional `T_f` tail (`≤ C_2 * M₀_mem^k * exp (-λ₁ / 4)`), empty-return row bound `C_0`,
adjoint swap (`S ↔ I` with factor `C_V`), and weighted Schur test across all `(S, I)` with
`S ∪ I ≠ ∅`:
`‖E_link_raw‖ ≤ C_raw * Real.sqrt (M₀_mem / P_shim + M₀_mem^k * exp (-λ₁ / 4))`. -/
theorem link_raw_step_norm_le {S_st : Type*} [Fintype S_st] {μ : S_st → ℝ} (hμ : ∀ s, 0 < μ s)
    {k M₀_mem P_shim : ℕ}
    (K : Finset (Fin k) → Finset (Fin k) → S_st → S_st → ℂ)
    {C_V C_0 C_1 C_2 lam₁ : ℝ} (hC_V : 0 ≤ C_V) (hC_0 : 0 ≤ C_0) (hC_1 : 0 ≤ C_1) (hC_2 : 0 ≤ C_2)
    (hrow_I : ∀ S I : Finset (Fin k), I.Nonempty → ∀ x : S_st,
      ∑ y : S_st, ‖K S I x y‖ ≤
        C_1 * ((M₀_mem : ℝ) / (P_shim : ℝ)) + C_2 * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)))
    (hrow_empty : ∀ S : Finset (Fin k), ∀ x : S_st, ∑ y : S_st, ‖K S ∅ x y‖ ≤ C_0)
    (hadj_col : ∀ S I : Finset (Fin k), ∀ y : S_st,
      ∑ x : S_st, (μ x / μ y) * ‖K S I x y‖ ≤ C_V * ∑ x : S_st, ‖K I S y x‖)
    (hsmall : C_1 * ((M₀_mem : ℝ) / (P_shim : ℝ)) +
        C_2 * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤ C_0) :
    let Blocks : Finset (Finset (Fin k) × Finset (Fin k)) :=
      Finset.univ.filter fun p => (p.1 ∪ p.2).Nonempty
    let E_link_raw : (S_st → ℂ) → (S_st → ℂ) :=
      fun f s => ∑ p ∈ Blocks, kernelOp (K p.1 p.2) f s
    let C_raw : ℝ := (4 ^ k : ℝ) * Real.sqrt (C_V * C_0 * max C_1 C_2)
    WeightedOpNormLe μ E_link_raw
      (C_raw * Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))) := by
  intro Blocks E_link_raw C_raw
  let ε_link : ℝ :=
    C_1 * ((M₀_mem : ℝ) / (P_shim : ℝ)) + C_2 * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))
  let ε_base : ℝ := (M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)
  have hε_base_nn : 0 ≤ ε_base := by dsimp only [ε_base]; positivity
  have hε_link_nn : 0 ≤ ε_link := by dsimp only [ε_link]; positivity
  have hε_le_max : ε_link ≤ max C_1 C_2 * ε_base := by
    dsimp only [ε_link, ε_base]
    have h1 : C_1 ≤ max C_1 C_2 := le_max_left _ _
    have h2 : C_2 ≤ max C_1 C_2 := le_max_right _ _
    have ha : 0 ≤ (M₀_mem : ℝ) / (P_shim : ℝ) := by positivity
    have hb : 0 ≤ (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4) := by positivity
    nlinarith
  have hsum_op := WeightedOpNormLe.finset_sum (fun s => (hμ s).le) Blocks
    (fun p => kernelOp (K p.1 p.2))
    (fun _ => Real.sqrt (C_V * C_0 * ε_link))
    (fun p hp => link_raw_block_norm_le hμ K hC_V hC_0 hε_link_nn hsmall hrow_I hrow_empty
      hadj_col (Finset.mem_filter.mp hp).2)
  refine hsum_op.mono (fun s => (hμ s).le) ?_
  have hcard_blocks : Blocks.card ≤ 4 ^ k := by
    calc Blocks.card ≤ (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ k * 2 ^ k := by simp [Fintype.card_prod, Fintype.card_finset]
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
  have hsqrt_le : Real.sqrt (C_V * C_0 * ε_link) ≤
      Real.sqrt (C_V * C_0 * max C_1 C_2) * Real.sqrt ε_base := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ C_V * C_0 * max C_1 C_2)]
    apply Real.sqrt_le_sqrt
    calc C_V * C_0 * ε_link
        ≤ C_V * C_0 * (max C_1 C_2 * ε_base) :=
          mul_le_mul_of_nonneg_left hε_le_max (mul_nonneg hC_V hC_0)
      _ = C_V * C_0 * max C_1 C_2 * ε_base := by ring
  calc ∑ _p ∈ Blocks, Real.sqrt (C_V * C_0 * ε_link)
      = (Blocks.card : ℝ) * Real.sqrt (C_V * C_0 * ε_link) := by simp [Finset.sum_const]
    _ ≤ (4 ^ k : ℝ) * Real.sqrt (C_V * C_0 * ε_link) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blocks) (Real.sqrt_nonneg _)
    _ ≤ (4 ^ k : ℝ) * (Real.sqrt (C_V * C_0 * max C_1 C_2) * Real.sqrt ε_base) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = C_raw * Real.sqrt ε_base := by dsimp only [C_raw]; ring

/-- **Explicit Heterogeneous Exponent Corollary for `link-raw`**:
when `P_shim ≥ L^(∑ i, j i)`, `M₀_mem ≤ C_m * L^ρ`, `λ₁ ≥ L^α`, and
`E₁ < ((∑ i, j i) - ρ) / 2`, for all sufficiently large `L` the `link-raw` operator norm
is `≤ (1/3) * L ^ (-E₁)`. -/
theorem link_raw_step_norm_le_third {k : ℕ} (j : Fin k → ℝ)
    {α ρ E₁ C_m C_raw : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hE₁ : 0 < E₁) (hC_m : 0 < C_m) (hC_raw : 0 ≤ C_raw)
    (hlink : E₁ < ((∑ i : Fin k, j i) - ρ) / 2) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L lam₁ : ℝ) (M₀_mem P_shim : ℕ),
        L₀ ≤ L → L ^ α ≤ lam₁ →
        (M₀_mem : ℝ) ≤ C_m * L ^ ρ →
        L ^ (∑ i : Fin k, j i) ≤ (P_shim : ℝ) →
        C_raw * Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤
          (1 / 3 : ℝ) * L ^ (-E₁) := by
  let J_sum : ℝ := ∑ i : Fin k, j i
  let δ : ℝ := (J_sum - ρ) / 2 - E₁
  have hδ : 0 < δ := sub_pos.mpr hlink
  have h2δ : J_sum - ρ = 2 * E₁ + 2 * δ := by dsimp only [δ]; ring
  let p_exp : ℝ := (k : ℝ) * ρ + 2 * E₁ + 2 * δ
  have hp_exp_nn : 0 ≤ p_exp := by dsimp only [p_exp]; positivity
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    rpow_mul_exp_neg_rpow_le hp_exp_nn hα (by norm_num : (0 : ℝ) < 1 / 4)
  let K_tot : ℝ := C_m + C_m ^ k * C_exp
  have hK_pos : 0 < K_tot := by dsimp only [K_tot]; positivity
  obtain ⟨L₀, hL₀, hlarge⟩ :=
    exists_large_L_mul_rpow_le (C := 3 * C_raw * Real.sqrt K_tot) (by positivity) hδ
  refine ⟨L₀, hL₀, fun L lam₁ M₀_mem P_shim hL hlam hM hP => ?_⟩
  have hL2 : 2 ≤ L := le_trans hL₀ hL
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hP_pos : 0 < (P_shim : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) hP
  have hterm1 : (M₀_mem : ℝ) / (P_shim : ℝ) ≤ C_m * L ^ (-2 * δ) * L ^ (-2 * E₁) := by
    have hpow : L ^ ρ / L ^ J_sum = L ^ (-2 * δ) * L ^ (-2 * E₁) := by
      rw [← Real.rpow_sub hL_pos, ← Real.rpow_add hL_pos]
      congr 1; linarith [h2δ]
    calc (M₀_mem : ℝ) / (P_shim : ℝ)
        ≤ (C_m * L ^ ρ) / L ^ J_sum :=
          div_le_div₀ (by positivity) hM (Real.rpow_pos_of_pos hL_pos _) hP
      _ = C_m * (L ^ ρ / L ^ J_sum) := by ring
      _ = C_m * L ^ (-2 * δ) * L ^ (-2 * E₁) := by rw [hpow]; ring
  have hterm2 : (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4) ≤
      (C_m ^ k * C_exp) * L ^ (-2 * δ) * L ^ (-2 * E₁) := by
    have hMk : (M₀_mem : ℝ) ^ k ≤ C_m ^ k * L ^ ((k : ℝ) * ρ) := by
      calc (M₀_mem : ℝ) ^ k
          ≤ (C_m * L ^ ρ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM k
        _ = C_m ^ k * (L ^ ρ) ^ k := mul_pow _ _ _
        _ = C_m ^ k * L ^ ((k : ℝ) * ρ) := by
            rw [← Real.rpow_natCast (L ^ ρ) k, ← Real.rpow_mul hL_pos.le]
            congr 2; ring
    have hexp_mono : Real.exp (-lam₁ / 4) ≤ Real.exp (-(1 / 4 : ℝ) * L ^ α) :=
      Real.exp_le_exp.mpr (by linarith)
    have h1 := hC_exp L hL1
    have hpow_pos : 0 < L ^ p_exp := Real.rpow_pos_of_pos hL_pos p_exp
    have hexp_rpow : Real.exp (-(1 / 4 : ℝ) * L ^ α) ≤ C_exp * L ^ (-p_exp) := by
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' hpow_pos).mpr (by simpa using h1)
    have hpow_comb : L ^ ((k : ℝ) * ρ) * L ^ (-p_exp) = L ^ (-2 * δ) * L ^ (-2 * E₁) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1; dsimp only [p_exp]; ring
    calc (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)
        ≤ (C_m ^ k * L ^ ((k : ℝ) * ρ)) * Real.exp (-(1 / 4 : ℝ) * L ^ α) :=
          mul_le_mul hMk hexp_mono (Real.exp_pos _).le (by positivity)
      _ ≤ (C_m ^ k * L ^ ((k : ℝ) * ρ)) * (C_exp * L ^ (-p_exp)) :=
          mul_le_mul_of_nonneg_left hexp_rpow (by positivity)
      _ = (C_m ^ k * C_exp) * (L ^ ((k : ℝ) * ρ) * L ^ (-p_exp)) := by ring
      _ = (C_m ^ k * C_exp) * L ^ (-2 * δ) * L ^ (-2 * E₁) := by rw [hpow_comb]; ring
  have hsum_in : (M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4) ≤
      K_tot * (L ^ (-δ) * L ^ (-E₁)) ^ 2 := by
    have hsq : (L ^ (-δ) * L ^ (-E₁)) ^ 2 = L ^ (-2 * δ) * L ^ (-2 * E₁) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (-δ)) 2, ← Real.rpow_natCast (L ^ (-E₁)) 2,
          ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hL_pos.le]
      congr 1 <;> congr 1 <;> ring
    rw [hsq]
    dsimp only [K_tot]
    linarith
  have hsqrt_bound :
      Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤
        Real.sqrt K_tot * (L ^ (-δ) * L ^ (-E₁)) := by
    calc Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))
        ≤ Real.sqrt (K_tot * (L ^ (-δ) * L ^ (-E₁)) ^ 2) := Real.sqrt_le_sqrt hsum_in
      _ = Real.sqrt K_tot * Real.sqrt ((L ^ (-δ) * L ^ (-E₁)) ^ 2) := Real.sqrt_mul hK_pos.le _
      _ = Real.sqrt K_tot * (L ^ (-δ) * L ^ (-E₁)) := by
          rw [Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hL_pos.le _))]
  have hL_small := hlarge L hL
  have hLE₁_pos : 0 < L ^ (-E₁) := Real.rpow_pos_of_pos hL_pos (-E₁)
  calc C_raw * Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))
      ≤ C_raw * (Real.sqrt K_tot * (L ^ (-δ) * L ^ (-E₁))) :=
        mul_le_mul_of_nonneg_left hsqrt_bound hC_raw
    _ = ((C_raw * Real.sqrt K_tot) * L ^ (-δ)) * L ^ (-E₁) := by ring
    _ ≤ (1 / 3 : ℝ) * L ^ (-E₁) := by nlinarith

/-- Homogeneous specialization of `link_raw_step_norm_le_third` (`J = fun _ => J₀`,
threshold `E₁ < (j * k - ρ) / 2`). -/
theorem link_raw_step_norm_le_third_homogeneous (k : ℕ)
    {j α ρ E₁ C_m C_raw : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hE₁ : 0 < E₁) (hC_m : 0 < C_m) (hC_raw : 0 ≤ C_raw)
    (hlink : E₁ < (j * (k : ℝ) - ρ) / 2) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L lam₁ : ℝ) (M₀_mem P_shim : ℕ),
        L₀ ≤ L → L ^ α ≤ lam₁ →
        (M₀_mem : ℝ) ≤ C_m * L ^ ρ →
        L ^ (j * (k : ℝ)) ≤ (P_shim : ℝ) →
        C_raw * Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤
          (1 / 3 : ℝ) * L ^ (-E₁) := by
  have hsum : (∑ _i : Fin k, j) = j * (k : ℝ) := by simp [Finset.sum_const, mul_comm]
  have hlink' : E₁ < ((∑ _i : Fin k, j) - ρ) / 2 := by rwa [hsum]
  obtain ⟨L₀, hL₀, h⟩ := link_raw_step_norm_le_third (fun _ : Fin k => j) hα hρ hE₁ hC_m hC_raw hlink'
  refine ⟨L₀, hL₀, fun L lam₁ M₀_mem P_shim hL hlam hM hP => ?_⟩
  exact h L lam₁ M₀_mem P_shim hL hlam hM (by rwa [hsum])

/-! ### 4.3 `link-maj` Modular Projective-Line Counting & Operator Norm Bound -/

/-- Pullback of a projective line `ℓ : ProjLine p` under an `SL₂(ℤ)` change of coordinates:
nondegeneracy is preserved because `det = 1`. -/
def ProjLine.pullbackSL2 {p : ℕ} (ℓ : ProjLine p)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1) : ProjLine p where
  a := ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)
  b := ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)
  nondeg := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hdetZ : (a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod p)) hdet
      simpa using this
    have ha0 : ℓ.a = 0 := by
      calc ℓ.a = ℓ.a * ((a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p)) := by
            rw [hdetZ, mul_one]
        _ = (a₂₂ : ZMod p) * (ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)) -
            (a₂₁ : ZMod p) * (ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have hb0 : ℓ.b = 0 := by
      calc ℓ.b = ℓ.b * ((a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p)) := by
            rw [hdetZ, mul_one]
        _ = -(a₁₂ : ZMod p) * (ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)) +
            (a₁₁ : ZMod p) * (ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact ℓ.nondeg.elim (fun h => h ha0) (fun h => h hb0)

lemma ProjLine.pullbackSL2_mem_iff {p : ℕ} (ℓ : ProjLine p)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ) (hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 1) (w : Vec2) :
    (ℓ.pullbackSL2 a₁₁ a₁₂ a₂₁ a₂₂ hdet).mem w ↔
      ℓ.mem (a₁₁ * w.1 + a₁₂ * w.2, a₂₁ * w.1 + a₂₂ * w.2) := by
  unfold ProjLine.mem ProjLine.pullbackSL2
  dsimp only
  push_cast
  have heq : (ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)) * (w.1 : ZMod p) +
      (ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)) * (w.2 : ZMod p) =
      ℓ.a * ((a₁₁ : ZMod p) * (w.1 : ZMod p) + (a₁₂ : ZMod p) * (w.2 : ZMod p)) +
      ℓ.b * ((a₂₁ : ZMod p) * (w.1 : ZMod p) + (a₂₂ : ZMod p) * (w.2 : ZMod p)) := by ring
  rw [heq]

/-- 1D modular residue counting bound on `[-M, M]`:
for any `p > 0`, `M : ℕ`, and `r : ZMod p`, at most `(2 * M + 1) / p + 1` integers in
`Finset.Icc (-M) M` reduce to `r` mod `p`. -/
lemma card_Icc_zmod_eq {p : ℕ} (_hp : 0 < p) (M : ℕ) (r : ZMod p) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun z : ℤ => (z : ZMod p) = r)).card ≤
      (2 * M + 1) / p + 1 := by
  let S := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun z : ℤ => (z : ZMod p) = r)
  change S.card ≤ (2 * M + 1) / p + 1
  by_cases hS : S.Nonempty
  · let z₀ := S.min' hS
    have hz₀_mem : z₀ ∈ S := Finset.min'_mem S hS
    have hz₀_lo : -(M : ℤ) ≤ z₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz₀_mem).1).1
    have hz₀_r : (z₀ : ZMod p) = r := (Finset.mem_filter.mp hz₀_mem).2
    have hprops : ∀ z ∈ S, 0 ≤ z - z₀ ∧ z - z₀ ≤ (2 * M : ℤ) ∧ p ∣ (z - z₀).toNat := by
      intro z hz
      have hle0 : z₀ ≤ z := Finset.min'_le S z hz
      have hz_hi : z ≤ (M : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
      have hz_r : (z : ZMod p) = r := (Finset.mem_filter.mp hz).2
      have hdvdZ : (p : ℤ) ∣ z - z₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hz_r, hz₀_r, sub_self]
      have hdvdN : p ∣ (z - z₀).toNat := by
        have hcast : (((z - z₀).toNat : ℕ) : ℤ) = z - z₀ := Int.toNat_of_nonneg (by omega)
        rw [← hcast] at hdvdZ
        exact Int.natCast_dvd_natCast.mp hdvdZ
      exact ⟨by omega, by omega, hdvdN⟩
    let f : ℤ → ℕ := fun z => (z - z₀).toNat / p
    have hinj : Set.InjOn f (S : Set ℤ) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hprops z₁ (Finset.mem_coe.mp hz₁)
      have h2 := hprops z₂ (Finset.mem_coe.mp hz₂)
      dsimp only [f] at heq
      have htoNat : (z₁ - z₀).toNat = (z₂ - z₀).toNat := by
        calc (z₁ - z₀).toNat = p * ((z₁ - z₀).toNat / p) := (Nat.mul_div_cancel' h1.2.2).symm
          _ = p * ((z₂ - z₀).toNat / p) := by rw [heq]
          _ = (z₂ - z₀).toNat := Nat.mul_div_cancel' h2.2.2
      have h1c : (((z₁ - z₀).toNat : ℕ) : ℤ) = z₁ - z₀ := Int.toNat_of_nonneg h1.1
      have h2c : (((z₂ - z₀).toNat : ℕ) : ℤ) = z₂ - z₀ := Int.toNat_of_nonneg h2.1
      have hsub : z₁ - z₀ = z₂ - z₀ := by rw [← h1c, ← h2c, htoNat]
      omega
    have hmap : S.image f ⊆ Finset.range ((2 * M + 1) / p + 1) := by
      intro q hq
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
      have h := hprops z hz
      have hto_le : (z - z₀).toNat ≤ 2 * M + 1 := by omega
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hto_le))
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((2 * M + 1) / p + 1)).card := Finset.card_le_card hmap
      _ = (2 * M + 1) / p + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Natural-number projective-line point count in a 2D integer box `[-A', A'] × [-B', B']`. -/
theorem card_projLine_in_box_nat {p : ℕ} (hp : p.Prime) (ℓ : ProjLine p) (A' B' : ℕ) :
    ((Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)).filter
        (fun w => ℓ.mem w)).card ≤
      max ((2 * A' + 1) * ((2 * B' + 1) / p + 1)) ((2 * B' + 1) * ((2 * A' + 1) / p + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  let IA : Finset ℤ := Finset.Icc (-(A' : ℤ)) (A' : ℤ)
  let IB : Finset ℤ := Finset.Icc (-(B' : ℤ)) (B' : ℤ)
  have hcardA : IA.card = 2 * A' + 1 := by dsimp only [IA]; rw [Int.card_Icc]; omega
  have hcardB : IB.card = 2 * B' + 1 := by dsimp only [IB]; rw [Int.card_Icc]; omega
  rcases ℓ.nondeg with ha | hb
  · -- `ℓ.a ≠ 0`: fix `y ∈ IB`, uniquely solving for `(x : ZMod p)`.
    have hsum : ((IA ×ˢ IB).filter (fun w => ℓ.mem w)).card =
        ∑ y ∈ IB, (IA.filter (fun x : ℤ => (x : ZMod p) = -(ℓ.a⁻¹ * ℓ.b * (y : ZMod p)))).card := by
      have h1 : ((IA ×ˢ IB).filter (fun w => ℓ.mem w)).card =
          ∑ w ∈ IA ×ˢ IB, if ℓ.mem w then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hiff : ∀ x : ℤ, ℓ.mem (x, y) ↔ (x : ZMod p) = -(ℓ.a⁻¹ * ℓ.b * (y : ZMod p)) := by
        intro x
        unfold ProjLine.mem
        dsimp only
        constructor
        · intro h0
          have h1 : ℓ.a * (x : ZMod p) = -(ℓ.b * (y : ZMod p)) := eq_neg_of_add_eq_zero_left h0
          calc (x : ZMod p) = ℓ.a⁻¹ * (ℓ.a * (x : ZMod p)) := by
                rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
            _ = ℓ.a⁻¹ * -(ℓ.b * (y : ZMod p)) := by rw [h1]
            _ = -(ℓ.a⁻¹ * ℓ.b * (y : ZMod p)) := by ring
        · intro hx
          rw [hx]
          calc ℓ.a * -(ℓ.a⁻¹ * ℓ.b * (y : ZMod p)) + ℓ.b * (y : ZMod p)
              = -(ℓ.a * ℓ.a⁻¹) * ℓ.b * (y : ZMod p) + ℓ.b * (y : ZMod p) := by ring
            _ = 0 := by rw [mul_inv_cancel₀ ha]; ring
      simp_rw [hiff]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hle : ((IA ×ˢ IB).filter (fun w => ℓ.mem w)).card ≤
        (2 * B' + 1) * ((2 * A' + 1) / p + 1) := by
      rw [hsum]
      calc ∑ y ∈ IB, (IA.filter (fun x : ℤ => (x : ZMod p) = -(ℓ.a⁻¹ * ℓ.b * (y : ZMod p)))).card
          ≤ ∑ _y ∈ IB, ((2 * A' + 1) / p + 1) :=
            Finset.sum_le_sum fun y _ => card_Icc_zmod_eq hp.pos A' _
        _ = IB.card * ((2 * A' + 1) / p + 1) := by simp [Finset.sum_const]
        _ = (2 * B' + 1) * ((2 * A' + 1) / p + 1) := by rw [hcardB]
    exact le_trans hle (le_max_right _ _)
  · -- `ℓ.b ≠ 0`: fix `x ∈ IA`, uniquely solving for `(y : ZMod p)`.
    have hsum : ((IA ×ˢ IB).filter (fun w => ℓ.mem w)).card =
        ∑ x ∈ IA, (IB.filter (fun y : ℤ => (y : ZMod p) = -(ℓ.b⁻¹ * ℓ.a * (x : ZMod p)))).card := by
      have h1 : ((IA ×ˢ IB).filter (fun w => ℓ.mem w)).card =
          ∑ w ∈ IA ×ˢ IB, if ℓ.mem w then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : ∀ y : ℤ, ℓ.mem (x, y) ↔ (y : ZMod p) = -(ℓ.b⁻¹ * ℓ.a * (x : ZMod p)) := by
        intro y
        unfold ProjLine.mem
        dsimp only
        constructor
        · intro h0
          have h1 : ℓ.b * (y : ZMod p) = -(ℓ.a * (x : ZMod p)) := eq_neg_of_add_eq_zero_right h0
          calc (y : ZMod p) = ℓ.b⁻¹ * (ℓ.b * (y : ZMod p)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
            _ = ℓ.b⁻¹ * -(ℓ.a * (x : ZMod p)) := by rw [h1]
            _ = -(ℓ.b⁻¹ * ℓ.a * (x : ZMod p)) := by ring
        · intro hy
          rw [hy]
          calc ℓ.a * (x : ZMod p) + ℓ.b * -(ℓ.b⁻¹ * ℓ.a * (x : ZMod p))
              = ℓ.a * (x : ZMod p) - (ℓ.b * ℓ.b⁻¹) * ℓ.a * (x : ZMod p) := by ring
            _ = 0 := by rw [mul_inv_cancel₀ hb]; ring
      simp_rw [hiff]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hle : ((IA ×ˢ IB).filter (fun w => ℓ.mem w)).card ≤
        (2 * A' + 1) * ((2 * B' + 1) / p + 1) := by
      rw [hsum]
      calc ∑ x ∈ IA, (IB.filter (fun y : ℤ => (y : ZMod p) = -(ℓ.b⁻¹ * ℓ.a * (x : ZMod p)))).card
          ≤ ∑ _x ∈ IA, ((2 * B' + 1) / p + 1) :=
            Finset.sum_le_sum fun x _ => card_Icc_zmod_eq hp.pos B' _
        _ = IA.card * ((2 * B' + 1) / p + 1) := by simp [Finset.sum_const]
        _ = (2 * A' + 1) * ((2 * B' + 1) / p + 1) := by rw [hcardA]
    exact le_trans hle (le_max_left _ _)

/-- **Modular Projective-Line Point Count in a 2D Integer Box**:
for any prime `p`, projective line `ℓ : ProjLine p`, and box `[-A', A'] × [-B', B']`,
`#{(x, y) ∈ [-A', A'] × [-B', B'] | ℓ.mem (x, y)} ≤ 16 * (A' * B' / p + max A' B' + 1)`. -/
theorem card_projLine_in_box {p : ℕ} (hp : p.Prime) (ℓ : ProjLine p) (A' B' : ℕ) :
    (((Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)).filter
        (fun w => ℓ.mem w)).card : ℝ) ≤
      16 * ((A' : ℝ) * (B' : ℝ) / (p : ℝ) + max (A' : ℝ) (B' : ℝ) + 1) := by
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have haux : ∀ X Y : ℕ,
      (((2 * X + 1) * ((2 * Y + 1) / p + 1) : ℕ) : ℝ) ≤
        16 * ((X : ℝ) * (Y : ℝ) / (p : ℝ) + max (X : ℝ) (Y : ℝ) + 1) := by
    intro X Y
    have hdiv : (((2 * Y + 1) / p : ℕ) : ℝ) ≤ (2 * (Y : ℝ) + 1) / (p : ℝ) := by
      have hnat : ((2 * Y + 1) / p : ℕ) * p ≤ 2 * Y + 1 := Nat.div_mul_le_self _ _
      have hreal : (((2 * Y + 1) / p : ℕ) : ℝ) * (p : ℝ) ≤ 2 * (Y : ℝ) + 1 := by exact_mod_cast hnat
      exact (le_div_iff₀ hp_pos).mpr hreal
    have h1 : (((2 * X + 1) * ((2 * Y + 1) / p + 1) : ℕ) : ℝ) ≤
        (2 * (X : ℝ) + 1) * ((2 * (Y : ℝ) + 1) / (p : ℝ) + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * (X : ℝ) + 1) * ((2 * (Y : ℝ) + 1) / (p : ℝ) + 1) =
        4 * ((X : ℝ) * (Y : ℝ) / (p : ℝ)) + (2 * (X : ℝ) + 2 * (Y : ℝ) + 1) / (p : ℝ) +
          (2 * (X : ℝ) + 1) := by
      field_simp [hp_pos.ne']
      ring
    have h3 : (2 * (X : ℝ) + 2 * (Y : ℝ) + 1) / (p : ℝ) ≤ 2 * (X : ℝ) + 2 * (Y : ℝ) + 1 :=
      div_le_self (by positivity) hp_ge1
    have hX : (X : ℝ) ≤ max (X : ℝ) (Y : ℝ) := le_max_left _ _
    have hY : (Y : ℝ) ≤ max (X : ℝ) (Y : ℝ) := le_max_right _ _
    have hXYp : 0 ≤ (X : ℝ) * (Y : ℝ) / (p : ℝ) := by positivity
    linarith
  have hnat := card_projLine_in_box_nat hp ℓ A' B'
  have hcast : (((Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)).filter
      (fun w => ℓ.mem w)).card : ℝ) ≤
      max ((((2 * A' + 1) * ((2 * B' + 1) / p + 1) : ℕ) : ℝ))
          ((((2 * B' + 1) * ((2 * A' + 1) / p + 1) : ℕ) : ℝ)) := by
    have := Nat.cast_le (α := ℝ).mpr hnat
    simpa [Nat.cast_max] using this
  refine le_trans hcast (max_le (haux A' B') ?_)
  have hsym := haux B' A'
  rwa [mul_comm (B' : ℝ) (A' : ℝ), max_comm (B' : ℝ) (A' : ℝ)] at hsym

/-- Cancellation of `Y` between `card_projLine_in_box` and `BilinearSplit.H_maj_norm_le`:
on a Minkowski-reduced box `[-A', A'] × [-B', B']` with `A' B' ≤ C_box Y` and
`A', B' ≤ C_box Y^(9/10)`, summing `‖H_maj‖ ≤ 4 L^(3 A₀) / Y` over points lying on a
projective line `ℓ : ProjLine p` (`p ≥ p_min`) gives `≤ 128 C_box L^(3 A₀) (p_min⁻¹ + Y^(-1/10))`. -/
theorem link_maj_box_mul_H_maj_le {p A' B' : ℕ} (hp : p.Prime) (ℓ : ProjLine p)
    {L A₀ Y C_box p_min : ℝ} (hL : 1 ≤ L) (hA₀ : 0 ≤ A₀) (hY : 16 ≤ Y)
    (hsep : 4 * L ^ (3 * A₀) < Y) (hC_box : 1 ≤ C_box)
    (hAB : (A' : ℝ) * (B' : ℝ) ≤ C_box * Y)
    (hA_le : (A' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hB_le : (B' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hp_min_pos : 0 < p_min) (hp_min : p_min ≤ (p : ℝ))
    {ψ₁ : ℝ → ℝ} (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (t_fn a_fn b_fn : Vec2 → ℤ) :
    let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
    ∑ w ∈ R_box.filter (fun w => ℓ.mem w), ‖H_maj L A₀ Y ψ₁ (t_fn w) (a_fn w) (b_fn w)‖ ≤
      128 * C_box * L ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by
  intro R_box
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  have hL_pos : 0 < L := by linarith
  have hH_le : ∀ w ∈ R_box.filter (fun w => ℓ.mem w),
      ‖H_maj L A₀ Y ψ₁ (t_fn w) (a_fn w) (b_fn w)‖ ≤ 4 * L ^ (3 * A₀) / Y := fun w _ =>
    H_maj_norm_le (t_fn w) (a_fn w) (b_fn w) hL hA₀ hY_pos hsep hψ_bdd
  have hcard := card_projLine_in_box hp ℓ A' B'
  have hmax_le : max (A' : ℝ) (B' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ) := max_le hA_le hB_le
  have h1_le : (1 : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ) := by
    have : (1 : ℝ) ≤ Y ^ (9 / 10 : ℝ) := Real.one_le_rpow hY_ge1 (by norm_num)
    nlinarith
  have hinv_p : (p : ℝ)⁻¹ ≤ p_min⁻¹ := inv_anti₀ hp_min_pos hp_min
  have hpow_div : Y ^ (9 / 10 : ℝ) / Y = Y ^ (-(1 / 10 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hY_pos]
    congr 1; norm_num
  have hterm_ab : (A' : ℝ) * (B' : ℝ) / (p : ℝ) / Y ≤ C_box * p_min⁻¹ := by
    calc (A' : ℝ) * (B' : ℝ) / (p : ℝ) / Y
        = ((A' : ℝ) * (B' : ℝ) / Y) * (p : ℝ)⁻¹ := by ring
      _ ≤ C_box * p_min⁻¹ :=
          mul_le_mul ((div_le_iff₀ hY_pos).mpr hAB) hinv_p (by positivity) (by linarith)
  have hcard_div :
      (((R_box.filter (fun w => ℓ.mem w)).card : ℝ)) / Y ≤
        32 * C_box * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by
    calc (((R_box.filter (fun w => ℓ.mem w)).card : ℝ)) / Y
        ≤ (16 * ((A' : ℝ) * (B' : ℝ) / (p : ℝ) + max (A' : ℝ) (B' : ℝ) + 1)) / Y :=
          div_le_div_of_nonneg_right hcard hY_pos.le
      _ = 16 * ((A' : ℝ) * (B' : ℝ) / (p : ℝ) / Y + (max (A' : ℝ) (B' : ℝ) + 1) / Y) := by ring
      _ ≤ 16 * (C_box * p_min⁻¹ + (2 * C_box * Y ^ (9 / 10 : ℝ)) / Y) := by
          gcongr
          linarith
      _ = 16 * (C_box * p_min⁻¹ + 2 * C_box * (Y ^ (9 / 10 : ℝ) / Y)) := by ring
      _ = 16 * (C_box * p_min⁻¹ + 2 * C_box * Y ^ (-(1 / 10 : ℝ))) := by rw [hpow_div]
      _ ≤ 32 * C_box * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by
          have : 0 ≤ C_box * p_min⁻¹ := by positivity
          linarith
  calc ∑ w ∈ R_box.filter (fun w => ℓ.mem w), ‖H_maj L A₀ Y ψ₁ (t_fn w) (a_fn w) (b_fn w)‖
      ≤ ∑ _w ∈ R_box.filter (fun w => ℓ.mem w), (4 * L ^ (3 * A₀) / Y) :=
        Finset.sum_le_sum hH_le
    _ = (((R_box.filter (fun w => ℓ.mem w)).card : ℝ)) * (4 * L ^ (3 * A₀) / Y) := by
        simp [Finset.sum_const]
    _ = (4 * L ^ (3 * A₀)) * ((((R_box.filter (fun w => ℓ.mem w)).card : ℝ)) / Y) := by ring
    _ ≤ (4 * L ^ (3 * A₀)) * (32 * C_box * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcard_div (by positivity)
    _ = 128 * C_box * L ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by ring

/-- **Single-Step `link-maj` Operator Norm Bound (`S ∪ I ≠ ∅`)**:
combining the projective-line + `H_maj_norm_le` row bound for `I ≠ ∅`
(`≤ C_row * M₀_mem^k * L^(3 A₀) * (p_min⁻¹ + Y^(-1/10))`) with the empty-return row bound
(`≤ C_0 * L^(3 A₀)`), adjoint swap (`C_V`), and `weighted_schur_test` gives
`‖E_link_maj‖ ≤ C_maj * L^(c_maj) * Real.sqrt (p_min⁻¹ + Y^(-1/10))` with `c_maj = k * ρ + 3 * A₀`. -/
theorem link_maj_step_norm_le {S_st : Type*} [Fintype S_st] {μ : S_st → ℝ} (hμ : ∀ s, 0 < μ s)
    {k M₀_mem : ℕ}
    (K : Finset (Fin k) → Finset (Fin k) → S_st → S_st → ℂ)
    {L Y p_min A₀ ρ C_V C_0 C_row C_m : ℝ}
    (hL : 1 ≤ L) (hY : 1 ≤ Y) (hp_min : 1 ≤ p_min) (hM_pos : 1 ≤ M₀_mem)
    (hC_V : 0 ≤ C_V) (hC_0 : 0 ≤ C_0) (hC_row : 0 ≤ C_row) (hC_m : 1 ≤ C_m) (hρ : 0 ≤ ρ)
    (hM_le : (M₀_mem : ℝ) ≤ C_m * L ^ ρ)
    (hrow_I : ∀ S I : Finset (Fin k), I.Nonempty → ∀ x : S_st,
      ∑ y : S_st, ‖K S I x y‖ ≤
        C_row * (M₀_mem : ℝ) ^ k * L ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))))
    (hrow_empty : ∀ S : Finset (Fin k), ∀ x : S_st,
      ∑ y : S_st, ‖K S ∅ x y‖ ≤ C_0 * L ^ (3 * A₀))
    (hadj_col : ∀ S I : Finset (Fin k), ∀ y : S_st,
      ∑ x : S_st, (μ x / μ y) * ‖K S I x y‖ ≤ C_V * ∑ x : S_st, ‖K I S y x‖) :
    let Blocks : Finset (Finset (Fin k) × Finset (Fin k)) :=
      Finset.univ.filter fun p => (p.1 ∪ p.2).Nonempty
    let E_link_maj : (S_st → ℂ) → (S_st → ℂ) :=
      fun f s => ∑ p ∈ Blocks, kernelOp (K p.1 p.2) f s
    let c_maj : ℝ := (k : ℝ) * ρ + 3 * A₀
    let C_maj : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max C_0 (2 * C_row) * C_m ^ k)
    WeightedOpNormLe μ E_link_maj
      (C_maj * L ^ c_maj * Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) := by
  intro Blocks E_link_maj c_maj C_maj
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := by linarith
  have hp_pos : 0 < p_min := by linarith
  let ε_maj : ℝ := p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))
  have hε_nn : 0 ≤ ε_maj := by
    dsimp only [ε_maj]
    exact add_nonneg (inv_nonneg.mpr hp_pos.le) (Real.rpow_nonneg hY_pos.le _)
  have hε_le2 : ε_maj ≤ 2 := by
    dsimp only [ε_maj]
    have h1 : p_min⁻¹ ≤ 1 := (inv_le_one₀ hp_pos).mpr hp_min
    have h2 : Y ^ (-(1 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
    linarith
  let M_maj : ℝ := max C_0 (2 * C_row) * (C_m ^ k * L ^ c_maj)
  have hM_maj_nn : 0 ≤ M_maj := by
    dsimp only [M_maj]
    have : 0 ≤ max C_0 (2 * C_row) := le_trans hC_0 (le_max_left _ _)
    exact mul_nonneg this (mul_nonneg (pow_nonneg (by linarith) k) (Real.rpow_nonneg hL_pos.le _))
  have hMk_le : (M₀_mem : ℝ) ^ k * L ^ (3 * A₀) ≤ C_m ^ k * L ^ c_maj := by
    have h1 : (M₀_mem : ℝ) ^ k ≤ C_m ^ k * L ^ ((k : ℝ) * ρ) := by
      calc (M₀_mem : ℝ) ^ k
          ≤ (C_m * L ^ ρ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le k
        _ = C_m ^ k * (L ^ ρ) ^ k := mul_pow _ _ _
        _ = C_m ^ k * L ^ ((k : ℝ) * ρ) := by
            rw [← Real.rpow_natCast (L ^ ρ) k, ← Real.rpow_mul hL_pos.le]
            congr 2; ring
    calc (M₀_mem : ℝ) ^ k * L ^ (3 * A₀)
        ≤ (C_m ^ k * L ^ ((k : ℝ) * ρ)) * L ^ (3 * A₀) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le _)
      _ = C_m ^ k * (L ^ ((k : ℝ) * ρ) * L ^ (3 * A₀)) := by ring
      _ = C_m ^ k * L ^ c_maj := by rw [← Real.rpow_add hL_pos]
  have h1_le_Ck : (1 : ℝ) ≤ C_m ^ k * L ^ ((k : ℝ) * ρ) := by
    have h1 : (1 : ℝ) ≤ C_m ^ k := one_le_pow₀ hC_m
    have h2 : (1 : ℝ) ≤ L ^ ((k : ℝ) * ρ) := Real.one_le_rpow hL (by positivity)
    nlinarith
  have hrow_I' : ∀ S I : Finset (Fin k), I.Nonempty → ∀ x : S_st,
      ∑ y : S_st, ‖K S I x y‖ ≤ M_maj * ε_maj := by
    intro S I hI x
    have h1 := hrow_I S I hI x
    have hCr : C_row ≤ max C_0 (2 * C_row) := le_trans (by linarith) (le_max_right _ _)
    calc ∑ y : S_st, ‖K S I x y‖
        ≤ C_row * ((M₀_mem : ℝ) ^ k * L ^ (3 * A₀)) * ε_maj := by
          simpa [mul_assoc, ε_maj] using h1
      _ ≤ max C_0 (2 * C_row) * (C_m ^ k * L ^ c_maj) * ε_maj := by
          refine mul_le_mul_of_nonneg_right ?_ hε_nn
          exact mul_le_mul hCr hMk_le (by positivity) (le_trans hC_0 (le_max_left _ _))
      _ = M_maj * ε_maj := rfl
  have hrow_I_crude : ∀ S I : Finset (Fin k), I.Nonempty → ∀ x : S_st,
      ∑ y : S_st, ‖K S I x y‖ ≤ M_maj := by
    intro S I hI x
    have h1 := hrow_I S I hI x
    have h2Cr : 2 * C_row ≤ max C_0 (2 * C_row) := le_max_right _ _
    calc ∑ y : S_st, ‖K S I x y‖
        ≤ C_row * ((M₀_mem : ℝ) ^ k * L ^ (3 * A₀)) * ε_maj := by
          simpa [mul_assoc, ε_maj] using h1
      _ ≤ C_row * ((M₀_mem : ℝ) ^ k * L ^ (3 * A₀)) * 2 :=
          mul_le_mul_of_nonneg_left hε_le2 (by positivity)
      _ = (2 * C_row) * ((M₀_mem : ℝ) ^ k * L ^ (3 * A₀)) := by ring
      _ ≤ max C_0 (2 * C_row) * (C_m ^ k * L ^ c_maj) :=
          mul_le_mul h2Cr hMk_le (by positivity) (le_trans hC_0 (le_max_left _ _))
      _ = M_maj := rfl
  have hrow_empty' : ∀ S : Finset (Fin k), ∀ x : S_st, ∑ y : S_st, ‖K S ∅ x y‖ ≤ M_maj := by
    intro S x
    have h1 := hrow_empty S x
    have hLpow : L ^ (3 * A₀) ≤ C_m ^ k * L ^ c_maj := by
      have hsplit : L ^ c_maj = L ^ ((k : ℝ) * ρ) * L ^ (3 * A₀) := by
        dsimp only [c_maj]; exact Real.rpow_add hL_pos _ _
      rw [hsplit, ← mul_assoc]
      calc L ^ (3 * A₀) = 1 * L ^ (3 * A₀) := (one_mul _).symm
        _ ≤ (C_m ^ k * L ^ ((k : ℝ) * ρ)) * L ^ (3 * A₀) :=
            mul_le_mul_of_nonneg_right h1_le_Ck (Real.rpow_nonneg hL_pos.le _)
    calc ∑ y : S_st, ‖K S ∅ x y‖
        ≤ C_0 * L ^ (3 * A₀) := h1
      _ ≤ max C_0 (2 * C_row) * (C_m ^ k * L ^ c_maj) :=
          mul_le_mul (le_max_left _ _) hLpow (Real.rpow_nonneg hL_pos.le _)
            (le_trans hC_0 (le_max_left _ _))
      _ = M_maj := rfl
  have hblock : ∀ p ∈ Blocks,
      WeightedOpNormLe μ (kernelOp (K p.1 p.2)) (Real.sqrt C_V * M_maj * Real.sqrt ε_maj) := by
    intro ⟨S, I⟩ hp
    have hSI : (S ∪ I).Nonempty := (Finset.mem_filter.mp hp).2
    have hsqrt_id : Real.sqrt (C_V * M_maj ^ 2 * ε_maj) = Real.sqrt C_V * M_maj * Real.sqrt ε_maj := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_V, Real.sqrt_sq hM_maj_nn]
    by_cases hI : I.Nonempty
    · have hcol : ∀ y : S_st, ∑ x : S_st, (μ x / μ y) * ‖K S I x y‖ ≤ C_V * M_maj := by
        intro y
        have hswap : ∑ x : S_st, ‖K I S y x‖ ≤ M_maj := by
          by_cases hS : S.Nonempty
          · exact hrow_I_crude I S hS y
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; exact hrow_empty' I y
        exact le_trans (hadj_col S I y) (mul_le_mul_of_nonneg_left hswap hC_V)
      have hschur := WeightedOpNormLe.of_schur hμ (K S I) (mul_nonneg hM_maj_nn hε_nn)
        (mul_nonneg hC_V hM_maj_nn) (hrow_I' S I hI) hcol
      have hrew : Real.sqrt (M_maj * ε_maj * (C_V * M_maj)) = Real.sqrt C_V * M_maj * Real.sqrt ε_maj := by
        rw [← hsqrt_id]; congr 1; ring
      rwa [hrew] at hschur
    · have hI_eq : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
      subst hI_eq
      have hS : S.Nonempty := by simpa using hSI
      have hcol : ∀ y : S_st, ∑ x : S_st, (μ x / μ y) * ‖K S ∅ x y‖ ≤ C_V * (M_maj * ε_maj) :=
        fun y => le_trans (hadj_col S ∅ y) (mul_le_mul_of_nonneg_left (hrow_I' ∅ S hS y) hC_V)
      have hschur := WeightedOpNormLe.of_schur hμ (K S ∅) hM_maj_nn
        (mul_nonneg hC_V (mul_nonneg hM_maj_nn hε_nn)) (hrow_empty' S) hcol
      have hrew : Real.sqrt (M_maj * (C_V * (M_maj * ε_maj))) = Real.sqrt C_V * M_maj * Real.sqrt ε_maj := by
        rw [← hsqrt_id]; congr 1; ring
      rwa [hrew] at hschur
  have hsum_op := WeightedOpNormLe.finset_sum (fun s => (hμ s).le) Blocks
    (fun p => kernelOp (K p.1 p.2)) (fun _ => Real.sqrt C_V * M_maj * Real.sqrt ε_maj) hblock
  refine hsum_op.mono (fun s => (hμ s).le) ?_
  have hcard_blocks : Blocks.card ≤ 4 ^ k := by
    calc Blocks.card ≤ (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ k * 2 ^ k := by simp [Fintype.card_prod, Fintype.card_finset]
      _ = 4 ^ k := by rw [← mul_pow]; norm_num
  calc ∑ _p ∈ Blocks, (Real.sqrt C_V * M_maj * Real.sqrt ε_maj)
      = (Blocks.card : ℝ) * (Real.sqrt C_V * M_maj * Real.sqrt ε_maj) := by simp [Finset.sum_const]
    _ ≤ (4 ^ k : ℝ) * (Real.sqrt C_V * M_maj * Real.sqrt ε_maj) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blocks) (by positivity)
    _ = C_maj * L ^ c_maj * Real.sqrt ε_maj := by dsimp only [C_maj, M_maj]; ring

/-- Asymptotic `≤ (1/3) * L ^ (-E₁)` bound for `link-maj` whenever
`p_min ≥ exp (L ^ α)` and `Y ≥ exp (L ^ α)`. -/
theorem link_maj_step_norm_le_third {α C_maj c_maj E₁ : ℝ}
    (hα : 0 < α) (hC_maj : 0 ≤ C_maj) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L p_min Y : ℝ), L₀ ≤ L → Real.exp (L ^ α) ≤ p_min → Real.exp (L ^ α) ≤ Y →
        C_maj * L ^ c_maj * Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) ≤
          (1 / 3 : ℝ) * L ^ (-E₁) := by
  obtain ⟨C_exp, hC_exp_pos, hC_exp⟩ :=
    exp_neg_rpow_le_const_mul_rpow hα (by norm_num : (0 : ℝ) < 1 / 20) (c_maj + E₁ + 1)
  obtain ⟨L₀, hL₀, hlarge⟩ :=
    exists_large_L_mul_rpow_le (C := 3 * C_maj * Real.sqrt 2 * C_exp) (by positivity) zero_lt_one
  refine ⟨L₀, hL₀, fun L p_min Y hL hp hY => ?_⟩
  have hL2 : 2 ≤ L := le_trans hL₀ hL
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hLa_nn : 0 ≤ L ^ α := Real.rpow_nonneg hL_pos.le α
  have hp_inv : p_min⁻¹ ≤ Real.exp (-(1 / 10 : ℝ) * L ^ α) := by
    calc p_min⁻¹ ≤ (Real.exp (L ^ α))⁻¹ := inv_anti₀ (Real.exp_pos _) hp
      _ = Real.exp (-L ^ α) := (Real.exp_neg _).symm
      _ ≤ Real.exp (-(1 / 10 : ℝ) * L ^ α) := Real.exp_le_exp.mpr (by linarith)
  have hY_rpow : Y ^ (-(1 / 10 : ℝ)) ≤ Real.exp (-(1 / 10 : ℝ) * L ^ α) := by
    calc Y ^ (-(1 / 10 : ℝ))
        ≤ (Real.exp (L ^ α)) ^ (-(1 / 10 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hY (by norm_num)
      _ = Real.exp (-(1 / 10 : ℝ) * L ^ α) := by rw [← Real.exp_mul]; congr 1; ring
  have hsqrt_le : Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) ≤
      Real.sqrt 2 * Real.exp (-(1 / 20 : ℝ) * L ^ α) := by
    have hsum : p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)) ≤ 2 * (Real.exp (-(1 / 20 : ℝ) * L ^ α)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      have : -(1 / 20 : ℝ) * L ^ α + -(1 / 20 : ℝ) * L ^ α = -(1 / 10 : ℝ) * L ^ α := by ring
      rw [this]; linarith
    calc Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))
        ≤ Real.sqrt (2 * (Real.exp (-(1 / 20 : ℝ) * L ^ α)) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 2 * Real.sqrt ((Real.exp (-(1 / 20 : ℝ) * L ^ α)) ^ 2) :=
          Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * Real.exp (-(1 / 20 : ℝ) * L ^ α) :=
          by rw [Real.sqrt_sq (Real.exp_pos _).le]
  have hexp_pow : Real.exp (-(1 / 20 : ℝ) * L ^ α) ≤ C_exp * L ^ (-(c_maj + E₁ + 1)) := by
    simpa using hC_exp L hL1
  have hpow_comb : L ^ c_maj * L ^ (-(c_maj + E₁ + 1)) = L ^ (-1 : ℝ) * L ^ (-E₁) := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
  have hsmall := hlarge L hL
  have hLE₁_pos : 0 < L ^ (-E₁) := Real.rpow_pos_of_pos hL_pos (-E₁)
  calc C_maj * L ^ c_maj * Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))
      ≤ C_maj * L ^ c_maj * (Real.sqrt 2 * Real.exp (-(1 / 20 : ℝ) * L ^ α)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hC_maj (Real.rpow_nonneg hL_pos.le _))
    _ ≤ C_maj * L ^ c_maj * (Real.sqrt 2 * (C_exp * L ^ (-(c_maj + E₁ + 1)))) := by
        gcongr
    _ = (C_maj * Real.sqrt 2 * C_exp) * (L ^ c_maj * L ^ (-(c_maj + E₁ + 1))) := by ring
    _ = ((C_maj * Real.sqrt 2 * C_exp) * L ^ (-1 : ℝ)) * L ^ (-E₁) := by rw [hpow_comb]; ring
    _ ≤ (1 / 3 : ℝ) * L ^ (-E₁) := by nlinarith

/-! ### 4.4 Combined Single-Step Model Operator Norm (`E_unlink + E_link_raw - E_link_maj`) -/

/-- **Combined Single-Step Model Operator Norm (`‖E_unlink + E_link_raw - E_link_maj‖ ≤ L ^ (-E₁)`)**:
whenever each of the three pieces satisfies `≤ (1/3) * L ^ (-E₁)`, the full single-step model
operator `E_unlink + E_link_raw - E_link_maj` satisfies `WeightedOpNormLe μ E (L ^ (-E₁))`. -/
theorem model_step_operator_norm_le {S_st : Type*} [Fintype S_st] {μ : S_st → ℝ}
    (hμ : ∀ s, 0 ≤ μ s)
    (E_unlink E_link_raw E_link_maj : (S_st → ℂ) → (S_st → ℂ))
    {B_unlink B_link_raw B_link_maj L E₁ : ℝ}
    (h1 : WeightedOpNormLe μ E_unlink B_unlink)
    (h2 : WeightedOpNormLe μ E_link_raw B_link_raw)
    (h3 : WeightedOpNormLe μ E_link_maj B_link_maj)
    (hb1 : B_unlink ≤ (1 / 3 : ℝ) * L ^ (-E₁))
    (hb2 : B_link_raw ≤ (1 / 3 : ℝ) * L ^ (-E₁))
    (hb3 : B_link_maj ≤ (1 / 3 : ℝ) * L ^ (-E₁)) :
    WeightedOpNormLe μ (fun f s => E_unlink f s + E_link_raw f s - E_link_maj f s) (L ^ (-E₁)) := by
  have hcomb := (h1.add hμ h2).sub hμ h3
  refine hcomb.mono hμ ?_
  linarith

/-- Full asymptotic single-step combination theorem: under the heterogeneous parameter conditions
`0 < α`, `0 ≤ ρ`, `0 < E₁`, `E₁ + β < A₀`, and `E₁ < ((∑ i, j i) - ρ) / 2`, for all sufficiently
large `L` the sum of the `unlink-min`, `link-raw`, and `link-maj` operator norms is `≤ L ^ (-E₁)`. -/
theorem model_step_operator_norm_le_eventually {k : ℕ} (j : Fin k → ℝ)
    {α β ρ A₀ E₁ c_maj C_unlink C_Δ C_m C_raw C_maj : ℝ}
    (hα : 0 < α) (hρ : 0 ≤ ρ) (hE₁ : 0 < E₁)
    (hA₀ : E₁ + β < A₀) (hlink : E₁ < ((∑ i : Fin k, j i) - ρ) / 2)
    (hC_u : 0 ≤ C_unlink) (hC_Δ : 0 ≤ C_Δ) (hC_m : 0 < C_m) (hC_raw : 0 ≤ C_raw) (hC_maj : 0 ≤ C_maj) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {S_st : Type*} [Fintype S_st] {μ : S_st → ℝ} (_hμ : ∀ s, 0 ≤ μ s)
        (E_unlink E_link_raw E_link_maj : (S_st → ℂ) → (S_st → ℂ))
        (L Y Δ lam₁ p_min : ℝ) (M₀_mem P_shim : ℕ),
        L₀ ≤ L →
        Real.exp (L ^ α) ≤ Y →
        0 ≤ Δ → Δ ≤ C_Δ * Real.exp (-L ^ α) →
        L ^ α ≤ lam₁ →
        Real.exp (L ^ α) ≤ p_min →
        (M₀_mem : ℝ) ≤ C_m * L ^ ρ →
        L ^ (∑ i : Fin k, j i) ≤ (P_shim : ℝ) →
        WeightedOpNormLe μ E_unlink
          (C_unlink * (L ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y + (1 + L ^ (3 * A₀)) * Δ)) →
        WeightedOpNormLe μ E_link_raw
          (C_raw * Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))) →
        WeightedOpNormLe μ E_link_maj
          (C_maj * L ^ c_maj * Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) →
        WeightedOpNormLe μ (fun f s => E_unlink f s + E_link_raw f s - E_link_maj f s)
          (L ^ (-E₁)) := by
  obtain ⟨L₁, hL₁, hb₁⟩ := unlink_min_step_norm_le_third hα hA₀ hC_u hC_Δ
  obtain ⟨L₂, hL₂, hb₂⟩ := link_raw_step_norm_le_third j hα hρ hE₁ hC_m hC_raw hlink
  obtain ⟨L₃, hL₃, hb₃⟩ := link_maj_step_norm_le_third (c_maj := c_maj) (E₁ := E₁) hα hC_maj
  refine ⟨max L₁ (max L₂ L₃), le_trans hL₁ (le_max_left _ _), ?_⟩
  intro S_st _ μ hμ E_unlink E_link_raw E_link_maj L Y Δ lam₁ p_min M₀_mem P_shim
    hL hY hΔ_nn hΔ hlam hp hM hP h1 h2 h3
  exact model_step_operator_norm_le hμ E_unlink E_link_raw E_link_maj h1 h2 h3
    (hb₁ L Y Δ (le_trans (le_max_left _ _) hL) hY hΔ_nn hΔ)
    (hb₂ L lam₁ M₀_mem P_shim (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) hlam hM hP)
    (hb₃ L p_min Y (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) hp hY)

/-- Direct `ParamSet` specialization of `model_step_operator_norm_le_eventually`:
every certified rational `ParamSet` (including `canonicalK8` and `mkGeneralParamSet`)
automatically discharges all exponent inequalities for the homogeneous single-step operator norm. -/
theorem model_step_operator_norm_le_paramSet (p : ParamSet)
    {c_maj C_unlink C_Δ C_m C_raw C_maj : ℝ}
    (hC_u : 0 ≤ C_unlink) (hC_Δ : 0 ≤ C_Δ) (hC_m : 0 < C_m) (hC_raw : 0 ≤ C_raw) (hC_maj : 0 ≤ C_maj) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {S_st : Type*} [Fintype S_st] {μ : S_st → ℝ} (_hμ : ∀ s, 0 ≤ μ s)
        (E_unlink E_link_raw E_link_maj : (S_st → ℂ) → (S_st → ℂ))
        (L Y Δ lam₁ p_min : ℝ) (M₀_mem P_shim : ℕ),
        L₀ ≤ L →
        Real.exp (L ^ (p.α : ℝ)) ≤ Y →
        0 ≤ Δ → Δ ≤ C_Δ * Real.exp (-L ^ (p.α : ℝ)) →
        L ^ (p.α : ℝ) ≤ lam₁ →
        Real.exp (L ^ (p.α : ℝ)) ≤ p_min →
        (M₀_mem : ℝ) ≤ C_m * L ^ (p.ρ : ℝ) →
        L ^ ((p.j : ℝ) * (p.k : ℝ)) ≤ (P_shim : ℝ) →
        WeightedOpNormLe μ E_unlink
          (C_unlink * (L ^ ((p.β : ℝ) - (p.A₀ : ℝ)) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y +
            (1 + L ^ (3 * (p.A₀ : ℝ))) * Δ)) →
        WeightedOpNormLe μ E_link_raw
          (C_raw * Real.sqrt ((M₀_mem : ℝ) / (P_shim : ℝ) + (M₀_mem : ℝ) ^ p.k * Real.exp (-lam₁ / 4))) →
        WeightedOpNormLe μ E_link_maj
          (C_maj * L ^ c_maj * Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) →
        WeightedOpNormLe μ (fun f s => E_unlink f s + E_link_raw f s - E_link_maj f s)
          (L ^ (-(p.E₁ : ℝ))) := by
  have hα : (0 : ℝ) < (p.α : ℝ) := by exact_mod_cast p.hα_pos
  have hρ : (0 : ℝ) ≤ (p.ρ : ℝ) := by exact_mod_cast p.ρ_pos.le
  have hE₁ : (0 : ℝ) < (p.E₁ : ℝ) := by exact_mod_cast p.E₁_pos
  have hA₀ : (p.E₁ : ℝ) + (p.β : ℝ) < (p.A₀ : ℝ) := by
    have : p.E₁ + p.β < p.A₀ := by linarith [p.hA₀_gt]
    exact_mod_cast this
  have hsum : (∑ _i : Fin p.k, (p.j : ℝ)) = (p.j : ℝ) * (p.k : ℝ) := by
    simp [Finset.sum_const, mul_comm]
  have hlink : (p.E₁ : ℝ) < ((∑ _i : Fin p.k, (p.j : ℝ)) - (p.ρ : ℝ)) / 2 := by
    rw [hsum]
    exact_mod_cast p.hE₁_lt_link
  obtain ⟨L₀, hL₀, h⟩ := model_step_operator_norm_le_eventually (fun _ : Fin p.k => (p.j : ℝ))
    (c_maj := c_maj) hα hρ hE₁ hA₀ hlink hC_u hC_Δ hC_m hC_raw hC_maj
  refine ⟨L₀, hL₀, fun hμ E_u E_r E_m L Y Δ lam₁ p_min M₀ P_s hL hY hΔ_nn hΔ hlam hp hM hP => ?_⟩
  exact h hμ E_u E_r E_m L Y Δ lam₁ p_min M₀ P_s hL hY hΔ_nn hΔ hlam hp hM (by rwa [hsum])

end SingleStepOperators

/-! ## Section 5: Zero `+5`-Loss Collision Rank Closure & Proposition 3.3 Continuous Moment Bound -/

section CollisionRankClosure

/-- Birth-slot cardinality bound: for `0 ≤ ρ < 1` and any `k : ℕ`, there exists `L₀ ≥ 2` such
that `3 * k * L^ρ ≤ L` for all `L ≥ L₀`; combined with `active_path_prime_count_le` (or its
heterogeneous version), `|B| ≤ ∑ (J_i + 1) + 2 k R ≤ 3 k L^ρ ≤ L`. -/
lemma birth_slots_card_le_L (k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L →
        3 * (k : ℝ) * L ^ ρ ≤ L ∧
        ∀ (h : HeteroShim k) (R : ℕ) (initPrimes : Finset ℕ) (stepPrimes : Fin (2 * R) → Finset ℕ),
          initPrimes.card ≤ h.totalActive →
          (∀ t, (stepPrimes t).card ≤ k) →
          (∀ i : Fin k, ((h.J i + 1 : ℕ) : ℝ) ≤ L ^ ρ) →
          (R : ℝ) ≤ L ^ ρ →
          (((initPrimes ∪ Finset.univ.biUnion stepPrimes).card : ℕ) : ℝ) ≤ L := by
  have _ := hρ0
  have hδ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨L₀, hL₀, hlarge⟩ :=
    exists_large_L_mul_rpow_le (C := 3 * (k : ℝ)) (by positivity) hδ
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans hL₀ hL
  have hL_pos : 0 < L := by linarith
  have h3kL : 3 * (k : ℝ) * L ^ ρ ≤ L := by
    have h1 := hlarge L hL
    have hpow : L ^ (-(1 - ρ)) = L ^ ρ / L := by
      rw [show -(1 - ρ) = ρ - 1 by ring, Real.rpow_sub hL_pos, Real.rpow_one]
    rw [hpow, mul_div_assoc', div_le_iff₀ hL_pos, one_mul] at h1
    exact h1
  refine ⟨h3kL, fun h R initPrimes stepPrimes hinit hstep hJ hR => ?_⟩
  have hcard_nat : (initPrimes ∪ Finset.univ.biUnion stepPrimes).card ≤ h.totalActive + 2 * k * R := by
    calc (initPrimes ∪ Finset.univ.biUnion stepPrimes).card
        ≤ initPrimes.card + (Finset.univ.biUnion stepPrimes).card := Finset.card_union_le _ _
      _ ≤ initPrimes.card + ∑ t : Fin (2 * R), (stepPrimes t).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ h.totalActive + ∑ _t : Fin (2 * R), k := by
          gcongr with t; exact hstep t
      _ = h.totalActive + 2 * k * R := by simp [Finset.sum_const]; ring
  have htot_le : (h.totalActive : ℝ) ≤ (k : ℝ) * L ^ ρ := by
    unfold HeteroShim.totalActive
    push_cast
    calc ∑ i : Fin k, ((h.J i : ℝ) + 1)
        ≤ ∑ _i : Fin k, L ^ ρ := Finset.sum_le_sum fun i _ => by simpa using hJ i
      _ = (k : ℝ) * L ^ ρ := by simp [Finset.sum_const]
  calc (((initPrimes ∪ Finset.univ.biUnion stepPrimes).card : ℕ) : ℝ)
      ≤ ((h.totalActive + 2 * k * R : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (h.totalActive : ℝ) + 2 * (k : ℝ) * (R : ℝ) := by push_cast; ring
    _ ≤ (k : ℝ) * L ^ ρ + 2 * (k : ℝ) * L ^ ρ := by gcongr
    _ = 3 * (k : ℝ) * L ^ ρ := by ring
    _ ≤ L := h3kL

/-- Explicit verification of ALL hypotheses of `Lifetimes.collision_rank_closure`
(both the high-rank condition `M^2 * Δ ≤ exp (-λ₁ / 2)` and the low-rank condition `hsmall`
with `l₀ = ⌈2 (c_crude + E₀ + 10) (2 R log L) / λ₁⌉₊`) for large `L` and `R ≥ R₀`. -/
theorem collision_rank_closure_verify_hypotheses
    (k : ℕ) {α ρ c_crude E₀ ε₀ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 < c_crude) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀) :
    let E₁ := E₀ + ε₀
    let R₀ : ℕ := Nat.ceil (4 * (2 + 2 * c_crude + 2 * E₁ + 1) / ε₀) + 1
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L Δ lam₁ : ℝ) (R M : ℕ),
        L₀ ≤ L → R₀ ≤ R →
        (M : ℝ) ≤ 3 * (k : ℝ) * L ^ ρ →
        0 < Δ → Δ ≤ Real.exp (-lam₁) →
        L ^ α ≤ lam₁ →
        (M : ℝ) ≤ L ∧
        2 ≤ lam₁ ∧
        (M : ℝ) ^ 2 * Δ ≤ Real.exp (-lam₁ / 2) ∧
        let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁⌉₊
        (2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) + Real.log ((l₀ : ℝ) + 1) / Real.log L ≤
          (R : ℝ) * ε₀ := by
  intro E₁ R₀
  have hE₁_pos : 0 < E₁ := by dsimp only [E₁]; linarith
  obtain ⟨L_M, hL_M, hM_bound⟩ := birth_slots_card_le_L k hρ0 hρ1
  -- Condition `L^α ≥ 2`
  let L_lam : ℝ := max 4 ((2 : ℝ) ^ (1 / α))
  -- Condition `L^2 * exp(-(1/2) * L^α) ≤ 1`
  obtain ⟨C_Δ, hC_Δ_pos, hC_Δ⟩ :=
    exp_neg_rpow_le_const_mul_rpow hα (by norm_num : (0 : ℝ) < 1 / 2) 3
  obtain ⟨L_Δ, hL_Δ, hΔ_small⟩ := exists_large_L_mul_rpow_le hC_Δ_pos.le zero_lt_one
  -- Condition for low-rank slope `C_low * (2 / α) * L^(-α/2) ≤ ε₀ / 2`
  let C_low : ℝ := (2 + 2 * c_crude + 2 * E₁ + 1) * (4 * (c_crude + E₀ + 10))
  have hC_low_pos : 0 < C_low := by dsimp only [C_low]; positivity
  obtain ⟨L_low, hL_low, hlow_small⟩ :=
    exists_large_L_mul_rpow_le (C := (2 / ε₀) * C_low * (2 / α)) (by positivity)
      (by linarith : (0 : ℝ) < α / 2)
  let L₀ : ℝ := max (max L_M L_lam) (max L_Δ L_low)
  have hL₀_ge2 : 2 ≤ L₀ := le_trans hL_M (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨L₀, hL₀_ge2, fun L Δ lam₁ R M hL hR hM hΔ_pos hΔ hlam => ?_⟩
  have hL_geM : L_M ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_gelam : L_lam ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_geΔ : L_Δ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_gelow : L_low ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) hL_gelam
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have hexp : Real.exp 1 ≤ L := le_trans (le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))) hL_ge4
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 1) hexp
  have hML : (M : ℝ) ≤ L := le_trans hM (hM_bound L hL_geM).1
  have h2_lam : 2 ≤ lam₁ := by
    have hL_pow : (2 : ℝ) ^ (1 / α) ≤ L := le_trans (le_max_right _ _) hL_gelam
    have h2_La : 2 ≤ L ^ α := by
      have h1 : ((2 : ℝ) ^ (1 / α)) ^ α ≤ L ^ α :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hL_pow hα.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hα.ne',
          Real.rpow_one] at h1
      exact h1
    linarith
  have hMΔ : (M : ℝ) ^ 2 * Δ ≤ Real.exp (-lam₁ / 2) := by
    have hL2_exp : L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ α) ≤ 1 := by
      have h1 := hC_Δ L hL_ge1
      have h2 := hΔ_small L hL_geΔ
      have hsplit : L ^ 2 * L ^ (-3 : ℝ) = L ^ (-1 : ℝ) := by
        rw [← Real.rpow_two L, ← Real.rpow_add hL_pos]; norm_num
      calc L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ α)
          ≤ L ^ 2 * (C_Δ * L ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa using h1) (sq_nonneg L)
        _ = C_Δ * (L ^ 2 * L ^ (-3 : ℝ)) := by ring
        _ = C_Δ * L ^ (-1 : ℝ) := by rw [hsplit]
        _ ≤ 1 := h2
    have hexp_split : Real.exp (-lam₁) = Real.exp (-lam₁ / 2) * Real.exp (-lam₁ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (-lam₁ / 2) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ α) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (M : ℝ) ^ 2 * Δ
        ≤ L ^ 2 * Real.exp (-lam₁) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hML 2) hΔ hΔ_pos.le (sq_nonneg L)
      _ = (L ^ 2 * Real.exp (-lam₁ / 2)) * Real.exp (-lam₁ / 2) := by rw [hexp_split]; ring
      _ ≤ (L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ α)) * Real.exp (-lam₁ / 2) := by gcongr
      _ ≤ 1 * Real.exp (-lam₁ / 2) := mul_le_mul_of_nonneg_right hL2_exp (Real.exp_pos _).le
      _ = Real.exp (-lam₁ / 2) := one_mul _
  refine ⟨hML, h2_lam, hMΔ, ?_⟩
  intro l₀
  let X : ℝ := 2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁
  have hX_nn : 0 ≤ X := by
    dsimp only [X]
    exact div_nonneg (by positivity) (by linarith)
  have hl₀_lt : (l₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
  have hlog_l₀ : Real.log ((l₀ : ℝ) + 1) / Real.log L ≤ (l₀ : ℝ) := by
    have hlog_le : Real.log ((l₀ : ℝ) + 1) ≤ (l₀ : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (l₀ : ℝ) + 1)
      linarith
    exact le_trans (div_le_self (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l₀])) hlogL_ge1)
      hlog_le
  have hX_bound : (2 + 2 * c_crude + 2 * E₁ + 1) * X ≤ (R : ℝ) * (ε₀ / 2) := by
    have hlog_div : Real.log L / lam₁ ≤ (2 / α) * L ^ (-(α / 2)) := by
      have h1 := log_le_rpow_div (by linarith : (0 : ℝ) < α / 2) hL_ge1
      have hpow_div : L ^ (α / 2) / L ^ α = L ^ (-(α / 2)) := by
        rw [← Real.rpow_sub hL_pos]; congr 1; ring
      calc Real.log L / lam₁
          ≤ Real.log L / L ^ α :=
            div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hL_pos α) hlam
        _ ≤ (L ^ (α / 2) / (α / 2)) / L ^ α :=
            div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le α)
        _ = (2 / α) * (L ^ (α / 2) / L ^ α) := by field_simp [hα.ne']
        _ = (2 / α) * L ^ (-(α / 2)) := by rw [hpow_div]
    have hslope := hlow_small L hL_gelow
    have hslope' : C_low * (2 / α) * L ^ (-(α / 2)) ≤ ε₀ / 2 := by
      have hrew : (2 / ε₀) * C_low * (2 / α) * L ^ (-(α / 2)) =
          (2 / ε₀) * (C_low * (2 / α) * L ^ (-(α / 2))) := by ring
      rw [hrew] at hslope
      have := mul_le_mul_of_nonneg_left hslope (by linarith : 0 ≤ ε₀ / 2)
      have hcancel : (ε₀ / 2) * (2 / ε₀) = 1 := by field_simp [hε₀.ne']
      linarith [show (ε₀ / 2) * ((2 / ε₀) * (C_low * (2 / α) * L ^ (-(α / 2)))) =
        C_low * (2 / α) * L ^ (-(α / 2)) by rw [← mul_assoc, hcancel, one_mul]]
    calc (2 + 2 * c_crude + 2 * E₁ + 1) * X
        = (R : ℝ) * (C_low * (Real.log L / lam₁)) := by dsimp only [X, C_low]; ring
      _ ≤ (R : ℝ) * (C_low * ((2 / α) * L ^ (-(α / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div hC_low_pos.le)
            (Nat.cast_nonneg R)
      _ = (R : ℝ) * (C_low * (2 / α) * L ^ (-(α / 2))) := by ring
      _ ≤ (R : ℝ) * (ε₀ / 2) := mul_le_mul_of_nonneg_left hslope' (Nat.cast_nonneg R)
  have hconst_R : (2 + 2 * c_crude + 2 * E₁ + 1) ≤ (R : ℝ) * (ε₀ / 2) := by
    have hR_ge : 4 * (2 + 2 * c_crude + 2 * E₁ + 1) / ε₀ ≤ (R : ℝ) := by
      have h1 : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have h2 : 4 * (2 + 2 * c_crude + 2 * E₁ + 1) / ε₀ ≤ (Nat.ceil (4 * (2 + 2 * c_crude + 2 * E₁ + 1) / ε₀) : ℝ) :=
        Nat.le_ceil _
      dsimp only [R₀] at h1; push_cast at h1; linarith
    have hmul := mul_le_mul_of_nonneg_right hR_ge (by linarith : 0 ≤ ε₀ / 2)
    have hcancel : 4 * (2 + 2 * c_crude + 2 * E₁ + 1) / ε₀ * (ε₀ / 2) =
        2 * (2 + 2 * c_crude + 2 * E₁ + 1) := by field_simp [hε₀.ne']; ring
    rw [hcancel] at hmul
    linarith
  have hcoef_pos : 0 < 2 + 2 * c_crude + 2 * E₁ + 1 := by linarith
  calc (2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) + Real.log ((l₀ : ℝ) + 1) / Real.log L
      ≤ (2 + 2 * c_crude + 2 * E₁ + 1) * (l₀ : ℝ) := by linarith
    _ ≤ (2 + 2 * c_crude + 2 * E₁ + 1) * (X + 1) := by nlinarith
    _ = (2 + 2 * c_crude + 2 * E₁ + 1) * X + (2 + 2 * c_crude + 2 * E₁ + 1) := by ring
    _ ≤ (R : ℝ) * (ε₀ / 2) + (R : ℝ) * (ε₀ / 2) := add_le_add hX_bound hconst_R
    _ = (R : ℝ) * ε₀ := by ring

/-- Direct application of `Lifetimes.collision_rank_closure` from the parameter conditions for
large `L` and `R ≥ R₀`, yielding `≤ 3 * L ^ (-2 R (E₀ + ε₀ / 2)) ≤ L ^ (-2 R E₀)`. -/
theorem collision_rank_closure_from_params
    (k : ℕ) {α ρ c_crude E₀ ε₀ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 < c_crude) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 20) :
    let E₁ := E₀ + ε₀
    let R₀ : ℕ := Nat.ceil (4 * (2 + 2 * c_crude + 2 * E₁ + 1) / ε₀) + 1
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ (L Δ lam₁ : ℝ) (R M N_max : ℕ),
        L₀ ≤ L → R₀ ≤ R →
        (M : ℝ) ≤ 3 * (k : ℝ) * L ^ ρ →
        0 < Δ → Δ ≤ Real.exp (-lam₁) →
        L ^ α ≤ lam₁ →
        let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁⌉₊
        (∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
              L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) +
        (∑ l ∈ Finset.Ico l₀ N_max,
            ((M : ℝ) ^ 2 * Δ) ^ l * L ^ (2 * (R : ℝ) * c_crude))
          ≤ 3 * L ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) ∧
        3 * L ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) ≤ L ^ (-2 * (R : ℝ) * E₀) := by
  intro E₁ R₀
  obtain ⟨L₁, hL₁, hver⟩ := collision_rank_closure_verify_hypotheses k hα hρ0 hρ1 hc hE₀ hε₀
  let L_3 : ℝ := (3 : ℝ) ^ (1 / ε₀)
  refine ⟨max L₁ L_3, le_trans hL₁ (le_max_left _ _), fun L Δ lam₁ R M N_max hL hR hM hΔ_pos hΔ hlam => ?_⟩
  have hL_ge1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge3 : L_3 ≤ L := le_trans (le_max_right _ _) hL
  have hL2 : 2 ≤ L := le_trans hL₁ hL_ge1
  have hL_pos : 0 < L := by linarith
  have hR1 : 1 ≤ R := by dsimp only [R₀] at hR; omega
  obtain ⟨hML, h2_lam, hMΔ, hsmall⟩ := hver L Δ lam₁ R M hL_ge1 hR hM hΔ_pos hΔ hlam
  refine ⟨collision_rank_closure hR1 hL2 hML hc hE₀ hε₀ hε₀_le hΔ_pos h2_lam hMΔ hsmall, ?_⟩
  have h3_le : 3 ≤ L ^ ((R : ℝ) * ε₀) := by
    have h1 : (3 : ℝ) ≤ L ^ ε₀ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hL_ge3 hε₀.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), one_div_mul_cancel hε₀.ne',
          Real.rpow_one] at h
      exact h
    have h2 : L ^ ε₀ ≤ L ^ ((R : ℝ) * ε₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        nlinarith)
    exact le_trans h1 h2
  have hsplit : L ^ (-2 * (R : ℝ) * E₀) = L ^ ((R : ℝ) * ε₀) * L ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
    rw [← Real.rpow_add hL_pos]
    congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg hL_pos.le _)

/-- **Sharp Uniform-in-`R` Zero-`+5` Collision Rank Closure (valid for ALL `R ≥ 1`)**:
bounding `l < l₀` sharply by `l ≤ l₀ - 1 < X = 2 (c_crude + E₀ + 10) (2 R log L) / lam₁`
eliminates both the `Nat.ceil` `+1` artifact and the factor of `3`, proving for ALL `R ≥ 1`
and all sufficiently large `L` (independent of `R`):
1. Low-rank sum (`l < l₀`) `≤ (1/2) * L ^ (-2 * R * (E₀ + ε₀ / 2))` (and `2 * l ≤ 2 * R` for `l < l₀`);
2. High-rank sum (`l ≥ l₀`) `≤ (1/2) * L ^ (-2 * R * (E₀ + ε₀ / 2))`;
3. Total sum `≤ L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ≤ L ^ (-(2 * (R : ℝ) * E₀))`. -/
theorem collision_rank_closure_sharp_uniform_R
    (k : ℕ) {α ρ c_crude E₀ ε₀ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 < c_crude) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 19) :
    let E₁ := E₀ + ε₀
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (L Δ lam₁ : ℝ) (R M N_max : ℕ),
        L₀ ≤ L → 1 ≤ R →
        (M : ℝ) ≤ 3 * (k : ℝ) * L ^ ρ →
        0 < Δ → Δ ≤ Real.exp (-lam₁) →
        L ^ α ≤ lam₁ →
        let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁⌉₊
        (∀ l < l₀, l ≤ R) ∧
        (∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
              L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) ≤
          (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ∧
        (∑ l ∈ Finset.Ico l₀ N_max,
            ((M : ℝ) ^ 2 * Δ) ^ l * L ^ (2 * (R : ℝ) * c_crude)) ≤
          (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ∧
        ((∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
              L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) +
         (∑ l ∈ Finset.Ico l₀ N_max,
            ((M : ℝ) ^ 2 * Δ) ^ l * L ^ (2 * (R : ℝ) * c_crude)) ≤
          L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2)))) ∧
        L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ≤ L ^ (-(2 * (R : ℝ) * E₀)) := by
  intro E₁
  have hE₁_pos : 0 < E₁ := by dsimp only [E₁]; linarith
  obtain ⟨L_M, hL_M, hM_bound⟩ := birth_slots_card_le_L k hρ0 hρ1
  let L_lam : ℝ := max 4 (max ((2 : ℝ) ^ (1 / α)) ((2 : ℝ) ^ (1 / ε₀)))
  obtain ⟨C_Δ, hC_Δ_pos, hC_Δ⟩ :=
    exp_neg_rpow_le_const_mul_rpow hα (by norm_num : (0 : ℝ) < 1 / 2) 3
  obtain ⟨L_Δ, hL_Δ, hΔ_small⟩ := exists_large_L_mul_rpow_le hC_Δ_pos.le zero_lt_one
  -- Low-rank coefficient: `(6 + 2 * c_crude + 2 * E₁) * 4 * (c_crude + E₀ + 10) * (2 / α) * L^(-α/2) ≤ min ε₀ 1`
  let C_low : ℝ := (6 + 2 * c_crude + 2 * E₁) * (4 * (c_crude + E₀ + 10))
  have hC_low_pos : 0 < C_low := by dsimp only [C_low]; positivity
  let m_eps : ℝ := min ε₀ 1
  have hm_eps_pos : 0 < m_eps := lt_min hε₀ zero_lt_one
  obtain ⟨L_low, hL_low, hlow_small⟩ :=
    exists_large_L_mul_rpow_le (C := (1 / m_eps) * C_low * (2 / α)) (by positivity)
      (by linarith : (0 : ℝ) < α / 2)
  let L₀ : ℝ := max (max L_M L_lam) (max L_Δ L_low)
  have hL₀_ge4 : 4 ≤ L₀ :=
    le_trans (le_max_left 4 _) (le_trans (le_max_right L_M L_lam) (le_max_left _ _))
  refine ⟨L₀, hL₀_ge4, fun L Δ lam₁ R M N_max hL hR hM hΔ_pos hΔ hlam => ?_⟩
  have hL_geM : L_M ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_gelam : L_lam ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_geΔ : L_Δ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_gelow : L_low ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) hL_gelam
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have hexp : Real.exp 1 ≤ L := le_trans (le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))) hL_ge4
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 1) hexp
  have hlogL_pos : 0 < Real.log L := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hML : (M : ℝ) ≤ L := le_trans hM (hM_bound L hL_geM).1
  have h2_lam : 2 ≤ lam₁ := by
    have hL_pow : (2 : ℝ) ^ (1 / α) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right 4 _) hL_gelam)
    have h2_La : 2 ≤ L ^ α := by
      have h1 : ((2 : ℝ) ^ (1 / α)) ^ α ≤ L ^ α :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hL_pow hα.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hα.ne',
          Real.rpow_one] at h1
      exact h1
    linarith
  have h2_Leps : 2 ≤ L ^ ε₀ := by
    have hL_pow : (2 : ℝ) ^ (1 / ε₀) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right 4 _) hL_gelam)
    have h1 : ((2 : ℝ) ^ (1 / ε₀)) ^ ε₀ ≤ L ^ ε₀ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hL_pow hε₀.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε₀.ne',
        Real.rpow_one] at h1
    exact h1
  have hMΔ : (M : ℝ) ^ 2 * Δ ≤ Real.exp (-lam₁ / 2) := by
    have hL2_exp : L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ α) ≤ 1 := by
      have h1 := hC_Δ L hL_ge1
      have h2 := hΔ_small L hL_geΔ
      have hsplit : L ^ 2 * L ^ (-3 : ℝ) = L ^ (-1 : ℝ) := by
        rw [← Real.rpow_two L, ← Real.rpow_add hL_pos]; norm_num
      calc L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ α)
          ≤ L ^ 2 * (C_Δ * L ^ (-3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa using h1) (sq_nonneg L)
        _ = C_Δ * (L ^ 2 * L ^ (-3 : ℝ)) := by ring
        _ = C_Δ * L ^ (-1 : ℝ) := by rw [hsplit]
        _ ≤ 1 := h2
    have hexp_split : Real.exp (-lam₁) = Real.exp (-lam₁ / 2) * Real.exp (-lam₁ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (-lam₁ / 2) ≤ Real.exp (-(1 / 2 : ℝ) * L ^ α) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (M : ℝ) ^ 2 * Δ
        ≤ L ^ 2 * Real.exp (-lam₁) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hML 2) hΔ hΔ_pos.le (sq_nonneg L)
      _ = (L ^ 2 * Real.exp (-lam₁ / 2)) * Real.exp (-lam₁ / 2) := by rw [hexp_split]; ring
      _ ≤ (L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ α)) * Real.exp (-lam₁ / 2) := by gcongr
      _ ≤ 1 * Real.exp (-lam₁ / 2) := mul_le_mul_of_nonneg_right hL2_exp (Real.exp_pos _).le
      _ = Real.exp (-lam₁ / 2) := one_mul _
  intro l₀
  let X : ℝ := 2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁
  have hX_pos : 0 < X := div_pos (by positivity) (by linarith)
  have hlog_div : Real.log L / lam₁ ≤ (2 / α) * L ^ (-(α / 2)) := by
    have h1 := log_le_rpow_div (by linarith : (0 : ℝ) < α / 2) hL_ge1
    have hpow_div : L ^ (α / 2) / L ^ α = L ^ (-(α / 2)) := by
      rw [← Real.rpow_sub hL_pos]; congr 1; ring
    calc Real.log L / lam₁
        ≤ Real.log L / L ^ α :=
          div_le_div_of_nonneg_left hlogL_pos.le (Real.rpow_pos_of_pos hL_pos α) hlam
      _ ≤ (L ^ (α / 2) / (α / 2)) / L ^ α :=
          div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le α)
      _ = (2 / α) * (L ^ (α / 2) / L ^ α) := by field_simp [hα.ne']
      _ = (2 / α) * L ^ (-(α / 2)) := by rw [hpow_div]
  have hCX_le : (6 + 2 * c_crude + 2 * E₁) * X ≤ (R : ℝ) * m_eps := by
    have hslope := hlow_small L hL_gelow
    have hslope' : C_low * (2 / α) * L ^ (-(α / 2)) ≤ m_eps := by
      have hrew : (1 / m_eps) * C_low * (2 / α) * L ^ (-(α / 2)) =
          (1 / m_eps) * (C_low * (2 / α) * L ^ (-(α / 2))) := by ring
      rw [hrew] at hslope
      have := mul_le_mul_of_nonneg_left hslope hm_eps_pos.le
      have hcancel : m_eps * (1 / m_eps) = 1 := by field_simp [hm_eps_pos.ne']
      linarith [show m_eps * ((1 / m_eps) * (C_low * (2 / α) * L ^ (-(α / 2)))) =
        C_low * (2 / α) * L ^ (-(α / 2)) by rw [← mul_assoc, hcancel, one_mul]]
    calc (6 + 2 * c_crude + 2 * E₁) * X
        = (R : ℝ) * (C_low * (Real.log L / lam₁)) := by dsimp only [X, C_low]; ring
      _ ≤ (R : ℝ) * (C_low * ((2 / α) * L ^ (-(α / 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div hC_low_pos.le)
            (Nat.cast_nonneg R)
      _ = (R : ℝ) * (C_low * (2 / α) * L ^ (-(α / 2))) := by ring
      _ ≤ (R : ℝ) * m_eps := mul_le_mul_of_nonneg_left hslope' (Nat.cast_nonneg R)
  have hX_lt_R : X ≤ (R : ℝ) := by
    have hm1 : m_eps ≤ 1 := min_le_right _ _
    have hcoef : (1 : ℝ) ≤ 6 + 2 * c_crude + 2 * E₁ := by linarith
    have h1 : X ≤ (6 + 2 * c_crude + 2 * E₁) * X := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hcoef hX_pos.le
    have h2 : (R : ℝ) * m_eps ≤ (R : ℝ) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hm1 hR_pos.le
    linarith
  have hl_le_R : ∀ l < l₀, l ≤ R := by
    intro l hl
    have hl_lt_X : (l : ℝ) < X := by
      have hceil_lt : (l₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
      have hl1 : (l : ℝ) + 1 ≤ (l₀ : ℝ) := by exact_mod_cast (show l + 1 ≤ l₀ by omega)
      linarith
    have hl_le : (l : ℝ) ≤ (R : ℝ) := le_trans hl_lt_X.le hX_lt_R
    exact_mod_cast hl_le
  -- Part 1: Low-rank sum `≤ (1 / 2) * L ^ (-(2 * R * (E₀ + ε₀ / 2)))`.
  have hlow :
      ∑ l ∈ Finset.range l₀,
        (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
          L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) ≤
      (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := by
    by_cases hX1 : X ≤ 1
    · -- Subcase A: `l₀ = 1`, only `l = 0` contributes!
      have hl₀_eq : l₀ = 1 := by
        have hpos : 0 < l₀ := Nat.ceil_pos.mpr hX_pos
        have hle1 : l₀ ≤ 1 := Nat.ceil_le.mpr (by simpa using hX1)
        omega
      rw [hl₀_eq, Finset.range_one, Finset.sum_singleton]
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, sub_zero, one_mul]
      have hsplit : L ^ (-E₁ * (2 * (R : ℝ))) =
          L ^ (-(R : ℝ) * ε₀) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := by
        rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [E₁]; ring
      rw [hsplit]
      have hinv2 : L ^ (-(R : ℝ) * ε₀) ≤ 1 / 2 := by
        have h1 : L ^ (-(R : ℝ) * ε₀) ≤ L ^ (-ε₀) :=
          Real.rpow_le_rpow_of_exponent_le hL_ge1 (by
            have := mul_le_mul_of_nonneg_right hR_ge1 hε₀.le
            linarith)
        have h2 : L ^ (-ε₀) ≤ 1 / 2 := by
          rw [Real.rpow_neg hL_pos.le, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2_Leps
        exact le_trans h1 h2
      exact mul_le_mul_of_nonneg_right hinv2 (Real.rpow_nonneg hL_pos.le _)
    · -- Subcase B: `1 < X`, so `l < l₀ ⇒ l < X` and `l₀ < 2 * X`.
      push Not at hX1
      have hl₀_lt_2X : (l₀ : ℝ) < 2 * X := by
        have := Nat.ceil_lt_add_one hX_pos.le
        linarith
      have hterm : ∀ l ∈ Finset.range l₀,
          (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
            L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) ≤
          L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁) := by
        intro l hl
        have hl_lt_X : (l : ℝ) < X := by
          have hceil_lt : (l₀ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
          have hl1 : (l : ℝ) + 1 ≤ (l₀ : ℝ) := by
            exact_mod_cast (show l + 1 ≤ l₀ by exact Finset.mem_range.mp hl)
          linarith
        have hMpow : (M : ℝ) ^ (2 * l) ≤ L ^ (2 * (l : ℝ)) := by
          calc (M : ℝ) ^ (2 * l)
              ≤ L ^ (2 * l) := pow_le_pow_left₀ (Nat.cast_nonneg M) hML (2 * l)
            _ = L ^ ((2 * l : ℕ) : ℝ) := (Real.rpow_natCast L (2 * l)).symm
            _ = L ^ (2 * (l : ℝ)) := by push_cast; rfl
        calc (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
              L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))
            ≤ L ^ (2 * (l : ℝ)) * L ^ (2 * (l : ℝ) * c_crude) *
                L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by gcongr
          _ = L ^ ((2 + 2 * c_crude + 2 * E₁) * (l : ℝ) - 2 * (R : ℝ) * E₁) := by
              rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
          _ ≤ L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁) :=
              Real.rpow_le_rpow_of_exponent_le hL_ge1 (by
                have := mul_le_mul_of_nonneg_left hl_lt_X.le (show 0 ≤ 2 + 2 * c_crude + 2 * E₁ by linarith)
                linarith)
      have h4X_pow : 4 * X = L ^ (Real.log (4 * X) / Real.log L) := by
        rw [Real.rpow_def_of_pos hL_pos, mul_div_cancel₀ _ hlogL_pos.ne',
            Real.exp_log (by positivity)]
      have h4X_mul : (4 * X) * L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁) =
          L ^ (Real.log (4 * X) / Real.log L +
            ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁)) := by
        rw [Real.rpow_add hL_pos, ← h4X_pow]
      have hlog4X_le : Real.log (4 * X) / Real.log L ≤ 4 * X := by
        have h1 : Real.log (4 * X) ≤ 4 * X := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * X)
          linarith
        exact le_trans (div_le_self (Real.log_nonneg (by linarith)) hlogL_ge1) h1
      have hmeps_le : m_eps ≤ ε₀ := min_le_left _ _
      calc ∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
              L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))
          ≤ ∑ _l ∈ Finset.range l₀, L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁) :=
            Finset.sum_le_sum hterm
        _ = (l₀ : ℝ) * L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁) := by
            simp [Finset.sum_const]
        _ ≤ (2 * X) * L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁) :=
            mul_le_mul_of_nonneg_right hl₀_lt_2X.le (Real.rpow_nonneg hL_pos.le _)
        _ = (1 / 2 : ℝ) * ((4 * X) * L ^ ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁)) := by
            ring
        _ = (1 / 2 : ℝ) * L ^ (Real.log (4 * X) / Real.log L +
              ((2 + 2 * c_crude + 2 * E₁) * X - 2 * (R : ℝ) * E₁)) := by
            rw [h4X_mul]
        _ ≤ (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_) (by norm_num)
            have hRm : (R : ℝ) * m_eps ≤ (R : ℝ) * ε₀ :=
              mul_le_mul_of_nonneg_left hmeps_le hR_pos.le
            have hCX_exp : 4 * X + (2 + 2 * c_crude + 2 * E₁) * X ≤ (R : ℝ) * ε₀ := by
              linarith [hCX_le, hRm]
            have hE_eq : 2 * (R : ℝ) * E₁ - (R : ℝ) * ε₀ = 2 * (R : ℝ) * (E₀ + ε₀ / 2) := by
              dsimp only [E₁]; ring
            linarith [hlog4X_le, hCX_exp, hE_eq]
  -- Part 2: High-rank sum `≤ (1 / 2) * L ^ (-(2 * R * (E₀ + ε₀ / 2)))`.
  have hhigh :
      ∑ l ∈ Finset.Ico l₀ N_max,
        ((M : ℝ) ^ 2 * Δ) ^ l * L ^ (2 * (R : ℝ) * c_crude) ≤
      (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := by
    let q : ℝ := (M : ℝ) ^ 2 * Δ
    have hq0 : 0 ≤ q := by dsimp only [q]; positivity
    have hq_half : q ≤ 1 / 2 := le_trans hMΔ (exp_neg_half_le_half h2_lam)
    have hql0 : q ^ l₀ ≤ L ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10)) := by
      have hceil : X ≤ (l₀ : ℝ) := Nat.le_ceil X
      have hexp_le : (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) ≤ (lam₁ / 2) * (l₀ : ℝ) := by
        have hlam_pos : 0 < lam₁ := by linarith
        have := (div_le_iff₀ hlam_pos).mp hceil
        linarith
      calc q ^ l₀
          ≤ (Real.exp (-lam₁ / 2)) ^ l₀ := pow_le_pow_left₀ hq0 hMΔ l₀
        _ = Real.exp ((l₀ : ℝ) * (-lam₁ / 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (Real.log L * (-2 * (R : ℝ) * (c_crude + E₀ + 10))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = L ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10)) := (Real.rpow_def_of_pos hL_pos _).symm
    have hgeom : ∑ l ∈ Finset.Ico l₀ N_max, q ^ l ≤ 2 * q ^ l₀ := by
      by_cases hle : l₀ ≤ N_max
      · have hshift : ∑ l ∈ Finset.Ico l₀ N_max, q ^ l =
            q ^ l₀ * ∑ j ∈ Finset.range (N_max - l₀), q ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun l _ => l - l₀) ?_ ?_ ?_ ?_
          · intro l hl; rw [Finset.mem_Ico] at hl; exact Finset.mem_range.mpr (by omega)
          · intro l₁ hl₁ l₂ hl₂ heq; rw [Finset.mem_Ico] at hl₁ hl₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨l₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l hl; rw [Finset.mem_Ico] at hl; rw [← pow_add, Nat.add_sub_of_le hl.1]
        rw [hshift, mul_comm]
        exact mul_le_mul_of_nonneg_right (geom_sum_le_two hq0 hq_half (N_max - l₀))
          (pow_nonneg hq0 l₀)
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    have hgain : 2 * L ^ (-2 * (R : ℝ) * (E₀ + 10)) ≤
        (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := by
      have hsplit : L ^ (-2 * (R : ℝ) * (E₀ + 10)) =
          L ^ (-2 * (R : ℝ) * (10 - ε₀ / 2)) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
      have hexp_le : -2 * (R : ℝ) * (10 - ε₀ / 2) ≤ -1 := by
        have h1 : (1 : ℝ) * (1 / 2 : ℝ) ≤ (R : ℝ) * (10 - ε₀ / 2) :=
          mul_le_mul hR_ge1 (by linarith) (by norm_num) hR_pos.le
        linarith
      have hpow_le : L ^ (-2 * (R : ℝ) * (10 - ε₀ / 2)) ≤ L ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 hexp_le
      have hL_inv : L ^ (-1 : ℝ) ≤ 1 / 4 := by
        rw [Real.rpow_neg_one, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) hL_ge4
      linarith
    calc ∑ l ∈ Finset.Ico l₀ N_max, q ^ l * L ^ (2 * (R : ℝ) * c_crude)
        = (∑ l ∈ Finset.Ico l₀ N_max, q ^ l) * L ^ (2 * (R : ℝ) * c_crude) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * q ^ l₀) * L ^ (2 * (R : ℝ) * c_crude) :=
          mul_le_mul_of_nonneg_right hgeom (Real.rpow_pos_of_pos hL_pos _).le
      _ ≤ (2 * L ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10))) * L ^ (2 * (R : ℝ) * c_crude) := by gcongr
      _ = 2 * L ^ (-2 * (R : ℝ) * (E₀ + 10)) := by
          rw [mul_assoc, ← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) := hgain
  have hmono : L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ≤ L ^ (-(2 * (R : ℝ) * E₀)) :=
    Real.rpow_le_rpow_of_exponent_le hL_ge1 (by
      have := mul_nonneg hR_pos.le hε₀.le
      linarith)
  exact ⟨hl_le_R, hlow, hhigh, by linarith, hmono⟩

/-- **Proposition 3.3 Continuous Model Moment Bound (Zero `+5`-Loss Collision Rank Closure)**:
given the birth-distinct Möbius expansion `∑ σ : Equiv.Perm (Fin M), F σ` with
- `M = |B| ≤ 3 * k * L^ρ` birth slots,
- single-step operator norm `M_step ≤ L ^ (-E₁)` (`E₁ = E₀ + ε₀`, `0 < ε₀ ≤ 19`),
- crude step norm `M_crude ≤ L ^ c_crude`,
- collision weight `0 < Δ ≤ exp (-lam₁)` (`lam₁ ≥ L^α`),
- moment order `1 ≤ R`, `(R : ℝ) ≤ L^ρ`,
- low-rank bound `|F σ| ≤ M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)` for `l = M - cycleCount σ < l₀`,
- high-rank bound `|F σ| ≤ Δ ^ l * M_crude ^ (2 * R)` for `l = M - cycleCount σ ≥ l₀`,

then for all sufficiently large `L` (independent of `R`), the birth-distinct trace/moment sum satisfies
`|∑ σ : Equiv.Perm (Fin M), F σ| ≤ L ^ (-(2 * R * (E₀ + ε₀ / 2))) ≤ L ^ (-(2 * R * E₀))`. -/
theorem proposition_3_3_model_moment_bound
    (k : ℕ) {α ρ c_crude E₀ ε₀ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : 0 < c_crude) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 19) :
    let E₁ := E₀ + ε₀
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ (L M_step M_crude Δ lam₁ : ℝ) (R M : ℕ) (F : Equiv.Perm (Fin M) → ℝ),
        L₀ ≤ L →
        1 ≤ R → (R : ℝ) ≤ L ^ ρ →
        (M : ℝ) ≤ 3 * (k : ℝ) * L ^ ρ →
        0 ≤ M_step → M_step ≤ L ^ (-E₁) →
        0 ≤ M_crude → M_crude ≤ L ^ c_crude →
        0 < Δ → Δ ≤ Real.exp (-lam₁) →
        L ^ α ≤ lam₁ →
        let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁⌉₊
        (∀ σ : Equiv.Perm (Fin M),
          let l := M - cycleCount σ
          (l < l₀ → |F σ| ≤ M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)) ∧
          (l₀ ≤ l → |F σ| ≤ Δ ^ l * M_crude ^ (2 * R))) →
        |∑ σ : Equiv.Perm (Fin M), F σ| ≤ L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ∧
        L ^ (-(2 * (R : ℝ) * (E₀ + ε₀ / 2))) ≤ L ^ (-(2 * (R : ℝ) * E₀)) := by
  intro E₁
  obtain ⟨L₀, hL₀, hsharp⟩ :=
    collision_rank_closure_sharp_uniform_R k hα hρ0 hρ1 hc hE₀ hε₀ hε₀_le
  refine ⟨L₀, hL₀, fun L M_step M_crude Δ lam₁ R M F hL hR _hRρ hM hMs_nn hMs hMc_nn hMc hΔ_pos hΔ hlam hF => ?_⟩
  have hL_pos : 0 < L := by linarith
  obtain ⟨hl_le_R, _, _, hsum_le, hmono⟩ := hsharp L Δ lam₁ R M (M + 1) hL hR hM hΔ_pos hΔ hlam
  let l₀ : ℕ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L) / lam₁⌉₊
  let B : ℕ → ℝ := fun l =>
    if l < l₀ then L ^ (2 * (l : ℝ) * c_crude) * L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))
    else Δ ^ l * L ^ (2 * (R : ℝ) * c_crude)
  have hB_nn : ∀ l, 0 ≤ B l := by
    intro l; dsimp only [B]; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hL_pos.le _)
    · exact mul_nonneg (pow_nonneg hΔ_pos.le l) (Real.rpow_nonneg hL_pos.le _)
  have hF_le : ∀ σ : Equiv.Perm (Fin M), |F σ| ≤ B (M - cycleCount σ) := by
    intro σ
    set l := M - cycleCount σ
    dsimp only [B]
    split_ifs with hl
    · have hlR : l ≤ R := hl_le_R l hl
      have h1 := (hF σ).1 hl
      have hMc_pow : M_crude ^ (2 * l) ≤ L ^ (2 * (l : ℝ) * c_crude) := by
        calc M_crude ^ (2 * l)
            ≤ (L ^ c_crude) ^ (2 * l) := pow_le_pow_left₀ hMc_nn hMc (2 * l)
          _ = L ^ (c_crude * ((2 * l : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ c_crude), ← Real.rpow_mul hL_pos.le]
          _ = L ^ (2 * (l : ℝ) * c_crude) := by push_cast; ring_nf
      have hMs_pow : M_step ^ (2 * R - 2 * l) ≤ L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by
        have hsub : ((2 * R - 2 * l : ℕ) : ℝ) = 2 * (R : ℝ) - 2 * (l : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 * l ≤ 2 * R)]; push_cast; ring
        calc M_step ^ (2 * R - 2 * l)
            ≤ (L ^ (-E₁)) ^ (2 * R - 2 * l) := pow_le_pow_left₀ hMs_nn hMs _
          _ = L ^ (-E₁ * ((2 * R - 2 * l : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ (-E₁)), ← Real.rpow_mul hL_pos.le]
          _ = L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by rw [hsub]
      exact le_trans h1 (mul_le_mul hMc_pow hMs_pow (pow_nonneg hMs_nn _) (Real.rpow_nonneg hL_pos.le _))
    · push Not at hl
      have h1 := (hF σ).2 hl
      have hMc_pow : M_crude ^ (2 * R) ≤ L ^ (2 * (R : ℝ) * c_crude) := by
        calc M_crude ^ (2 * R)
            ≤ (L ^ c_crude) ^ (2 * R) := pow_le_pow_left₀ hMc_nn hMc (2 * R)
          _ = L ^ (c_crude * ((2 * R : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ c_crude), ← Real.rpow_mul hL_pos.le]
          _ = L ^ (2 * (R : ℝ) * c_crude) := by push_cast; ring_nf
      exact le_trans h1 (mul_le_mul_of_nonneg_left hMc_pow (pow_nonneg hΔ_pos.le l))
  have hagg := collision_rank_bound M F B hB_nn hF_le
  -- Split `Finset.range (M + 1)` into `l < l₀` and `l ∈ Ico l₀ (M + 1)`.
  have hsplit :
      ∑ l ∈ Finset.range (M + 1), (M : ℝ) ^ (2 * l) * B l ≤
        (∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
              L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) +
        (∑ l ∈ Finset.Ico l₀ (M + 1),
            ((M : ℝ) ^ 2 * Δ) ^ l * L ^ (2 * (R : ℝ) * c_crude)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (· < l₀)]
    refine add_le_add ?_ ?_
    · have hsub : (Finset.range (M + 1)).filter (· < l₀) ⊆ Finset.range l₀ := by
        intro l hl; exact Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
      calc ∑ l ∈ (Finset.range (M + 1)).filter (· < l₀), (M : ℝ) ^ (2 * l) * B l
          = ∑ l ∈ (Finset.range (M + 1)).filter (· < l₀),
              (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
                L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by
            refine Finset.sum_congr rfl fun l hl => ?_
            have hlt : l < l₀ := (Finset.mem_filter.mp hl).2
            dsimp only [B]; simp only [hlt, ↓reduceIte]; ring
        _ ≤ ∑ l ∈ Finset.range l₀,
              (M : ℝ) ^ (2 * l) * L ^ (2 * (l : ℝ) * c_crude) *
                L ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
              mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL_pos.le _))
                (Real.rpow_nonneg hL_pos.le _)
    · have hEq_set : (Finset.range (M + 1)).filter (fun l => ¬ l < l₀) = Finset.Ico l₀ (M + 1) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hEq_set]
      refine le_of_eq (Finset.sum_congr rfl fun l hl => ?_)
      have hge : ¬ l < l₀ := by have := (Finset.mem_Ico.mp hl).1; omega
      dsimp only [B]
      simp only [hge, ↓reduceIte]
      rw [mul_pow, ← pow_mul]
      ring
  exact ⟨le_trans (le_trans hagg hsplit) hsum_le, hmono⟩

end CollisionRankClosure

end GoldbachE9

