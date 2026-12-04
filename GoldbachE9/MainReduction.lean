import GoldbachE9.Parameters
import GoldbachE9.Statement
import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Analysis.TypeI
import GoldbachE9.Analysis.SmoothMollifier
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Post-Type-II Main Reduction: Theorem 1 (Eqs. (1.2)–(1.3)) and Corollary 1'(1)–(3)

This module proves ALL post-Type-II deductions cleanly and independently of `MinorArcEngine`:

1. **Section 1 — `T3_sum` and Exact Sieved Vaughan Decomposition**:
   - `T3_sum`, `weightedPrimeCount`, `weightedVonMangoldtGk`.
   - `vaughan_decomp_goldbach`: exact Eq. `(5.4)` bound `≤ z * log N` via
     `Vaughan.vaughan_sieved_identity`, `Windows.G_k_eq_indicator`, and
     `Vaughan.sum_nonrough_vonMangoldt_le`.
2. **Section 2 — Prime-Power Removal & `log p` vs `log N` Comparison → Eq. `(1.3)`**:
   - `sum_vonMangoldt_nonprime_le`: `∑_{n < N, ¬ n.Prime} Λ(n) ≤ √N * log N`.
   - `smooth_asymptotic_of_T3_bound`: Eq. `(1.3)` with power-of-log saving
     `δ_* = min δ_T3 (min (1 - β) (1 / 2)) > 0`.
3. **Section 3 — Smooth-to-Sharp Deduction of Theorem 1 Eq. `(1.2)`**:
   - `weightedPrimeCount_squeeze`: deterministic squeeze with `endpointTailSet`.
   - `endpoint_tails_selberg_bound_uniform`: 2D Selberg tail bound uniform over all `a₀ : ℕ`.
   - `bandCount_uniform_asymptotic_of_T3_bound`: Eq. `(1.2)` uniform over admissible `a₀ [MOD q₁]`.
   - `bandCount_tendsto_of_uniform`, `bandCount_tendsto_mod_one_of_uniform`,
     `bandCount_tendsto_of_T3_bound`.
4. **Section 4 — Corollary 1'(1)–(3)**:
   - `bandDistinctCount_uniform_asymptotic_of_bandCount`, `bandDistinctCount_tendsto_of_uniform`,
     `bandDistinctCount_tendsto_mod_one_of_uniform`.
   - `exists_bandDistinct_exact_er_of_uniform` (exact `1 + E_{k+1}` for all `k` and admissible `a₀`).
   - `corollary1_part1_e9_of_uniform` (canonical `k = 8`, exact `1 + E_9` with `(log 2)^8`).
   - `bandDistinct_sum_two_squares_of_uniform` and `exists_e9_sum_two_squares_of_uniform`
     (`q₁ = 4, a₀ = 1`, `p = x^2 + y^2`, asymptotic `(1/2) * (log 2)^8` and exact `1 + E_9`).
-/

open scoped Classical Real Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Filter Set Finset MeasureTheory

namespace GoldbachE9

/-! ### Auxiliary Filter Helpers -/

private lemma eventually_evenAtTop_iff {P : ℕ → Prop} :
    (∀ᶠ N in evenAtTop, P N) ↔ (∀ᶠ N in atTop, Even N → P N) := by
  unfold evenAtTop
  simpa using (Filter.eventually_inf_principal (f := Filter.atTop)
    (s := {N : ℕ | Even N}) (p := P))

private lemma eventually_evenAtTop_of_atTop {P : ℕ → Prop} (h : ∀ᶠ N in atTop, P N) :
    ∀ᶠ N in evenAtTop, P N :=
  h.filter_mono inf_le_left

private lemma eventually_even_evenAtTop : ∀ᶠ N in evenAtTop, Even N :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-! ## Section 1: `T3_sum` Definition and Exact Sieved Vaughan Decomposition -/

section VaughanDecomposition

/-- Weighted Vaughan Type II sum `T₃` in residue class `a₀ [MOD q₁]`, matching
`TypeI.T1_sum`, `TypeI.T2_sum`, and `Vaughan.vaughanT3`. -/
noncomputable def T3_sum {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U V : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
    w ((n : ℝ) / (N : ℝ)) * vaughanT3 z U V n * (G_k cfg N (N - n) : ℝ)

/-- Smoothly weighted band-restricted prime representation count. -/
noncomputable def weightedPrimeCount {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ : ℕ)
    (w : ℝ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p), w ((p : ℝ) / (N : ℝ))

/-- Smoothly weighted von Mangoldt convolution `∑_{n < N, n ≡ a₀ [MOD q₁]} w(n/N) Λ(n) G_k(N - n)`. -/
noncomputable def weightedVonMangoldtGk {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ : ℕ)
    (w : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
    w ((n : ℝ) / (N : ℝ)) * ArithmeticFunction.vonMangoldt n * (G_k cfg N (N - n) : ℝ)

/-- In the interior region `n / N ∈ [η / 2, 1 - η / 2]`, once windows are separated and
`(activeScaleUpper N)^2 < (η / 2) * N`, `G_k(N - n)` is the exact `{0, 1}` indicator of
`∃ ℓ r, ℓ.Prime ∧ (∀ i, r i ∈ primeWindow N i) ∧ N - n = ℓ * ∏ i, r i`. -/
lemma G_k_eq_indicator_of_mem_support {k : ℕ} {cfg : WindowConfig k} {N n : ℕ} {η : ℝ}
    (hN : 1 ≤ N) (hn : n < N)
    (hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2))
    (hsep : cfg.WindowsSeparated N)
    (hscale : (cfg.activeScaleUpper N) ^ 2 < (η / 2) * (N : ℝ)) :
    G_k cfg N (N - n) =
      if (∃ (ℓ : ℕ) (r : Fin k → ℕ), ℓ.Prime ∧ (∀ i, r i ∈ cfg.primeWindow N i) ∧
          N - n = ℓ * ∏ i, r i)
      then 1 else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn_ub : (n : ℝ) ≤ (1 - η / 2) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hmem.2
  have hNn_lb : (η / 2) * (N : ℝ) ≤ ((N - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn.le]
    linarith
  have hscale_all : ∀ i : Fin k,
      Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N < ((N - n : ℕ) : ℝ) := by
    intro i
    have hsingle : Real.exp (cfg.c i * cfg.lam N i) ≤ cfg.activeScaleUpper N := by
      unfold WindowConfig.activeScaleUpper
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr
        (Finset.single_le_sum (fun j _ => mul_nonneg (by linarith [cfg.hc j]) (hsep.1 j).le)
          (Finset.mem_univ i))
    have hS_pos : 0 < cfg.activeScaleUpper N := by
      unfold WindowConfig.activeScaleUpper
      exact Finset.prod_pos fun j _ => Real.exp_pos _
    calc Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N
        ≤ cfg.activeScaleUpper N * cfg.activeScaleUpper N :=
          mul_le_mul_of_nonneg_right hsingle hS_pos.le
      _ = (cfg.activeScaleUpper N) ^ 2 := (sq _).symm
      _ < (η / 2) * (N : ℝ) := hscale
      _ ≤ ((N - n : ℕ) : ℝ) := hNn_lb
  exact G_k_eq_indicator hsep hscale_all

/-- Exact sieved Vaughan decomposition for Goldbach (Eq. `(5.4)`):
under compact interior support `support w ⊆ [η / 2, 1 - η / 2]`, `0 ≤ w ≤ 1`,
window separation, `(activeScaleUpper N)^2 < (η / 2) * N`, and `V < (η / 2) * N`,
`|weightedVonMangoldtGk - (T1_sum - T2_sum + T3_sum)| ≤ z * log N`. -/
theorem vaughan_decomp_goldbach {k : ℕ} {cfg : WindowConfig k} {N q₁ a₀ z U V : ℕ}
    {η : ℝ} {w : ℝ → ℝ}
    (hN : 1 ≤ N)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hsep : cfg.WindowsSeparated N)
    (hscale : (cfg.activeScaleUpper N) ^ 2 < (η / 2) * (N : ℝ))
    (hV : (V : ℝ) < (η / 2) * (N : ℝ)) :
    |weightedVonMangoldtGk cfg N q₁ a₀ w -
      (T1_sum cfg N q₁ a₀ z U w - T2_sum cfg N q₁ a₀ z U V w +
        T3_sum cfg N q₁ a₀ z U V w)| ≤
      (z : ℝ) * Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let S := (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁])
  have hdiff_eq :
      weightedVonMangoldtGk cfg N q₁ a₀ w -
        (T1_sum cfg N q₁ a₀ z U w - T2_sum cfg N q₁ a₀ z U V w +
          T3_sum cfg N q₁ a₀ z U V w) =
      ∑ n ∈ S,
        w ((n : ℝ) / (N : ℝ)) * ((1 - roughInd z n) * ArithmeticFunction.vonMangoldt n) *
          (G_k cfg N (N - n) : ℝ) := by
    unfold weightedVonMangoldtGk T1_sum T2_sum T3_sum
    change (∑ n ∈ S, w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ)) -
      ((∑ n ∈ S, w ((n : ℝ) / (N : ℝ)) * vaughanT1 z U n * (G_k cfg N (N - n) : ℝ)) -
       (∑ n ∈ S, w ((n : ℝ) / (N : ℝ)) * vaughanT2 z U V n * (G_k cfg N (N - n) : ℝ)) +
       (∑ n ∈ S, w ((n : ℝ) / (N : ℝ)) * vaughanT3 z U V n * (G_k cfg N (N - n) : ℝ))) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hw0 : w ((n : ℝ) / (N : ℝ)) = 0
    · simp [hw0]
    · have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
        hw_supp (Function.mem_support.mpr hw0)
      have hn_lb : (η / 2) * (N : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hN_pos).mp hmem.1
      have hVn : V < n := by
        have : (V : ℝ) < (n : ℝ) := lt_of_lt_of_le hV hn_lb
        exact_mod_cast this
      have hv := vaughan_sieved_identity (z := z) (U := U) (V := V) hVn
      calc w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ) -
            (w ((n : ℝ) / (N : ℝ)) * vaughanT1 z U n * (G_k cfg N (N - n) : ℝ) -
             w ((n : ℝ) / (N : ℝ)) * vaughanT2 z U V n * (G_k cfg N (N - n) : ℝ) +
             w ((n : ℝ) / (N : ℝ)) * vaughanT3 z U V n * (G_k cfg N (N - n) : ℝ))
          = w ((n : ℝ) / (N : ℝ)) *
              (Λ n - (vaughanT1 z U n - vaughanT2 z U V n + vaughanT3 z U V n)) *
              (G_k cfg N (N - n) : ℝ) := by ring
        _ = w ((n : ℝ) / (N : ℝ)) * (Λ n - roughInd z n * Λ n) * (G_k cfg N (N - n) : ℝ) := by
            rw [← hv]
        _ = w ((n : ℝ) / (N : ℝ)) * ((1 - roughInd z n) * Λ n) * (G_k cfg N (N - n) : ℝ) := by
            ring
  have hrough_le1 : ∀ n : ℕ, 0 ≤ 1 - roughInd z n := fun n => by
    unfold roughInd; split_ifs <;> norm_num
  have hnn : 0 ≤ ∑ n ∈ S,
      w ((n : ℝ) / (N : ℝ)) * ((1 - roughInd z n) * Λ n) * (G_k cfg N (N - n) : ℝ) :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg
        (mul_nonneg (hw_range _).1 (mul_nonneg (hrough_le1 n) ArithmeticFunction.vonMangoldt_nonneg))
        (Nat.cast_nonneg _)
  have hle_filter :
      ∑ n ∈ S,
        w ((n : ℝ) / (N : ℝ)) * ((1 - roughInd z n) * Λ n) * (G_k cfg N (N - n) : ℝ) ≤
      ∑ n ∈ S, (1 - roughInd z n) * Λ n := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hterm_nn : 0 ≤ (1 - roughInd z n) * Λ n :=
      mul_nonneg (hrough_le1 n) ArithmeticFunction.vonMangoldt_nonneg
    by_cases hw0 : w ((n : ℝ) / (N : ℝ)) = 0
    · simp [hw0, hterm_nn]
    · have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
        hw_supp (Function.mem_support.mpr hw0)
      have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have hGk_ind := G_k_eq_indicator_of_mem_support hN hn_lt hmem hsep hscale
      have hGk_le1 : (G_k cfg N (N - n) : ℝ) ≤ 1 := by
        rw [hGk_ind]; split_ifs <;> norm_num
      calc w ((n : ℝ) / (N : ℝ)) * ((1 - roughInd z n) * Λ n) * (G_k cfg N (N - n) : ℝ)
          ≤ 1 * ((1 - roughInd z n) * Λ n) * 1 := by
            have h1 : w ((n : ℝ) / (N : ℝ)) * ((1 - roughInd z n) * Λ n) ≤
                1 * ((1 - roughInd z n) * Λ n) :=
              mul_le_mul_of_nonneg_right (hw_range _).2 hterm_nn
            have h2 := mul_le_mul h1 hGk_le1 (Nat.cast_nonneg _) (by linarith)
            exact h2
        _ = (1 - roughInd z n) * Λ n := by ring
  have hle_range :
      ∑ n ∈ S, (1 - roughInd z n) * Λ n ≤ ∑ n ∈ Finset.range N, (1 - roughInd z n) * Λ n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
      mul_nonneg (hrough_le1 n) ArithmeticFunction.vonMangoldt_nonneg
  rw [hdiff_eq, abs_of_nonneg hnn]
  exact le_trans (le_trans hle_filter hle_range) (sum_nonrough_vonMangoldt_le hN)

end VaughanDecomposition

/-! ## Section 2: Prime-Power Removal and Eq. `(1.3)` -/

section SmoothAsymptotic

/-- Upper bound on the prime-power (`p^m`, `m ≥ 2`) contribution to `∑_{n < N} Λ(n)`:
for every `1 ≤ N`, `∑_{n < N, ¬ n.Prime} Λ(n) ≤ √N * log N`. -/
theorem sum_vonMangoldt_nonprime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  set z : ℕ := ⌊Real.sqrt (N : ℝ)⌋₊
  have hrough_le1 : ∀ n : ℕ, 0 ≤ 1 - roughInd z n := fun n => by
    unfold roughInd; split_ifs <;> norm_num
  have hle_nonrough :
      ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), Λ n ≤
        ∑ n ∈ Finset.range N, (1 - roughInd z n) * Λ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hpr : n.Prime
    · simp only [hpr, not_true_eq_false, ↓reduceIte]
      exact mul_nonneg (hrough_le1 n) ArithmeticFunction.vonMangoldt_nonneg
    · simp only [hpr, not_false_eq_true, ↓reduceIte]
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, m, hp, hm, rfl⟩ := hpp
        have hp_nat : p.Prime := Nat.prime_iff.mpr hp
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm1 : m = 1 := by omega
          subst hm1
          rw [pow_one] at hpr
          exact hpr hp_nat
        have hp2_le : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp_nat.pos hm2
        have hpm_lt : p ^ m < N := Finset.mem_range.mp hn
        have hp_sq_le : (p : ℝ) ^ 2 ≤ (N : ℝ) := by
          exact_mod_cast le_trans hp2_le hpm_lt.le
        have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hp_sq_le
        have hp_le_z : p ≤ z := Nat.le_floor hp_le_sqrt
        have hnot_rough : ¬ isRough z (p ^ m) := by
          intro hrough
          have := hrough.2 p hp_nat (dvd_pow_self p (by omega))
          omega
        simp [roughInd, hnot_rough]
      · have hzero : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hzero]
  have hz_le : (z : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), Λ n
      ≤ ∑ n ∈ Finset.range N, (1 - roughInd z n) * Λ n := hle_nonrough
    _ ≤ (z : ℝ) * Real.log (N : ℝ) := sum_nonrough_vonMangoldt_le hN
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hz_le hlog_nn

/-- Deterministic comparison between `weightedVonMangoldtGk` and `log N * weightedPrimeCount`:
in the interior region, prime powers contribute `≤ √N * log N` and replacing `log p` by `log N`
incurs at most `|log(η / 2)| * weightedPrimeCount`. -/
lemma weightedVonMangoldtGk_compare_weightedPrimeCount {k : ℕ} {cfg : WindowConfig k}
    {N q₁ a₀ : ℕ} {η : ℝ} {w : ℝ → ℝ}
    (hN : 1 ≤ N) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hsep : cfg.WindowsSeparated N)
    (hscale : (cfg.activeScaleUpper N) ^ 2 < (η / 2) * (N : ℝ)) :
    let S_P : ℝ := ∑ p ∈ (Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p),
      w ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ)
    0 ≤ weightedVonMangoldtGk cfg N q₁ a₀ w - S_P ∧
    weightedVonMangoldtGk cfg N q₁ a₀ w - S_P ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ∧
    0 ≤ Real.log (N : ℝ) * weightedPrimeCount cfg N q₁ a₀ w - S_P ∧
    Real.log (N : ℝ) * weightedPrimeCount cfg N q₁ a₀ w - S_P ≤
      |Real.log (η / 2)| * weightedPrimeCount cfg N q₁ a₀ w := by
  intro S_P
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let S := (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁])
  -- Split `weightedVonMangoldtGk` into prime and non-prime parts.
  have hsplit :
      weightedVonMangoldtGk cfg N q₁ a₀ w =
        (∑ n ∈ S.filter Nat.Prime,
          w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ)) +
        (∑ n ∈ S.filter (fun n => ¬ n.Prime),
          w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ)) := by
    unfold weightedVonMangoldtGk
    exact (Finset.sum_filter_add_sum_filter_not S Nat.Prime _).symm
  -- Identify the prime part with `S_P`.
  have hprime_eq :
      ∑ n ∈ S.filter Nat.Prime,
        w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ) = S_P := by
    dsimp only [S_P]
    rw [Finset.sum_filter]
    have hRHS :
        ∑ p ∈ (Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p),
          w ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) =
        ∑ p ∈ S,
          if p.Prime then
            if (∃ (ℓ : ℕ) (r : Fin k → ℕ), ℓ.Prime ∧
                (∀ i, r i ∈ cfg.primeWindow N i) ∧ N - p = ℓ * ∏ i, r i)
            then w ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) else 0
          else 0 := by
      rw [Finset.sum_filter]
      change ∑ p ∈ Finset.range N,
          (if bandPred cfg N q₁ a₀ p then w ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) else 0) = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpN : p < N := Finset.mem_range.mp hp
      unfold bandPred
      by_cases hmod : p ≡ a₀ [MOD q₁]
      · by_cases hpr : p.Prime
        · simp [hpN, hmod, hpr]
        · simp [hpN, hmod, hpr]
      · simp [hpN, hmod]
    rw [hRHS]
    refine Finset.sum_congr rfl fun n hn => ?_
    split_ifs with hpr hex
    · by_cases hw0 : w ((n : ℝ) / (N : ℝ)) = 0
      · simp [hw0]
      · have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
          hw_supp (Function.mem_support.mpr hw0)
        have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        have hGk := G_k_eq_indicator_of_mem_support hN hn_lt hmem hsep hscale
        have hGk1 : G_k cfg N (N - n) = 1 := by
          rw [hGk]; split_ifs; rfl
        rw [hGk1, ArithmeticFunction.vonMangoldt_apply_prime hpr]
        simp
    · by_cases hw0 : w ((n : ℝ) / (N : ℝ)) = 0
      · simp [hw0]
      · have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
          hw_supp (Function.mem_support.mpr hw0)
        have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
        have hGk := G_k_eq_indicator_of_mem_support hN hn_lt hmem hsep hscale
        have hGk0 : G_k cfg N (N - n) = 0 := by
          rw [hGk]; split_ifs; rfl
        rw [hGk0]
        simp
    · rfl
  have hsub_eq :
      weightedVonMangoldtGk cfg N q₁ a₀ w - S_P =
        ∑ n ∈ S.filter (fun n => ¬ n.Prime),
          w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ) := by
    rw [hsplit, hprime_eq]; ring
  -- Bound the non-prime part.
  have hnonprime_nn : 0 ≤ weightedVonMangoldtGk cfg N q₁ a₀ w - S_P := by
    rw [hsub_eq]
    exact Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (hw_range _).1 ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg _)
  have hnonprime_ub :
      weightedVonMangoldtGk cfg N q₁ a₀ w - S_P ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    rw [hsub_eq]
    have h1 :
        ∑ n ∈ S.filter (fun n => ¬ n.Prime),
          w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ) ≤
        ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n := by
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hw0 : w ((n : ℝ) / (N : ℝ)) = 0
      · simp [hw0, ArithmeticFunction.vonMangoldt_nonneg]
      · have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
          hw_supp (Function.mem_support.mpr hw0)
        have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have hGk := G_k_eq_indicator_of_mem_support hN hn_lt hmem hsep hscale
        have hGk_le1 : (G_k cfg N (N - n) : ℝ) ≤ 1 := by
          rw [hGk]; split_ifs <;> norm_num
        have hΛ_nn : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        calc w ((n : ℝ) / (N : ℝ)) * Λ n * (G_k cfg N (N - n) : ℝ)
            ≤ 1 * Λ n * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hw_range _).2 hΛ_nn)
                hGk_le1 (Nat.cast_nonneg _) (by linarith)
          _ = Λ n := by ring
    have hsub_set : S.filter (fun n => ¬ n.Prime) ⊆ (Finset.range N).filter (fun n => ¬ n.Prime) := by
      intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1.1, hn.2⟩
    have h2 :
        ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n ≤
          ∑ n ∈ (Finset.range N).filter (fun n => ¬ n.Prime), Λ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
    exact le_trans (le_trans h1 h2) (sum_vonMangoldt_nonprime_le hN)
  -- Compare `log N * weightedPrimeCount` with `S_P`.
  let B := (Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p)
  have hlog_diff_eq :
      Real.log (N : ℝ) * weightedPrimeCount cfg N q₁ a₀ w - S_P =
        ∑ p ∈ B, w ((p : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) - Real.log (p : ℝ)) := by
    unfold weightedPrimeCount
    dsimp only [S_P, B]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hlog_nn : 0 ≤ Real.log (N : ℝ) * weightedPrimeCount cfg N q₁ a₀ w - S_P := by
    rw [hlog_diff_eq]
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_lt : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_lt.le)
    exact mul_nonneg (hw_range _).1 (sub_nonneg.mpr hlog_le)
  have hlog_ub :
      Real.log (N : ℝ) * weightedPrimeCount cfg N q₁ a₀ w - S_P ≤
        |Real.log (η / 2)| * weightedPrimeCount cfg N q₁ a₀ w := by
    rw [hlog_diff_eq]
    unfold weightedPrimeCount
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases hw0 : w ((p : ℝ) / (N : ℝ)) = 0
    · simp [hw0]
    · have hmem : (p : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
        hw_supp (Function.mem_support.mpr hw0)
      have hp_lb : (η / 2) * (N : ℝ) ≤ (p : ℝ) := (le_div_iff₀ hN_pos).mp hmem.1
      have hη2_pos : 0 < η / 2 := half_pos hη0
      have hη2_lt1 : η / 2 < 1 := by linarith
      have hlog_lb : Real.log (η / 2) + Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
        rw [← Real.log_mul hη2_pos.ne' hN_pos.ne']
        exact Real.log_le_log (mul_pos hη2_pos hN_pos) hp_lb
      have hlog_η_neg : Real.log (η / 2) ≤ 0 := Real.log_nonpos hη2_pos.le hη2_lt1.le
      have hdiff_le : Real.log (N : ℝ) - Real.log (p : ℝ) ≤ |Real.log (η / 2)| := by
        rw [abs_of_nonpos hlog_η_neg]
        linarith
      calc w ((p : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) - Real.log (p : ℝ))
          ≤ w ((p : ℝ) / (N : ℝ)) * |Real.log (η / 2)| :=
            mul_le_mul_of_nonneg_left hdiff_le (hw_range _).1
        _ = |Real.log (η / 2)| * w ((p : ℝ) / (N : ℝ)) := mul_comm _ _
  exact ⟨hnonprime_nn, hnonprime_ub, hlog_nn, hlog_ub⟩

/-- Positivity of the combined power-of-log saving `δ_* = min δ_T3 (min (1 - β) (1 / 2))`. -/
lemma delta_star_pos (p : ParamSet) {δ_T3 : ℝ} (hδ_T3 : 0 < δ_T3) :
    0 < min δ_T3 (min (1 - (p.β : ℝ)) (1 / 2 : ℝ)) := by
  have hβ_lt_half : (p.β : ℝ) < (1 / 2 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr p.hβ_lt_half
  exact lt_min hδ_T3 (lt_min (by linarith) (by norm_num))

/-- **Theorem 1, Equation `(1.3)` (Smooth Weighted Asymptotic)**:
Given `QRH σ₀`, a parameter set `p`, an admissible window configuration `cfg` with `α_i ≤ β`,
a smooth interior weight `w ∈ C_c^∞([η/2, 1 - η/2])` (`0 ≤ w ≤ 1`), and a Type II bound
`|T3_sum| ≤ C₃ * N * (log N)^(-1 - δ_T3)` (`δ_T3 > 0`), the smoothly weighted band-restricted
prime count satisfies Eq. `(1.3)` with power-of-log saving `δ_* = min δ_T3 (min (1 - β) (1/2)) > 0`,
uniformly over all admissible residue classes `a₀ [MOD q₁]`. -/
theorem smooth_asymptotic_of_T3_bound {σ₀ η δ_T3 : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k) (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ))
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {w : ℝ → ℝ} (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hδ_T3 : 0 < δ_T3)
    (hT3 : ∃ C₃ > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |T3_sum cfg N q₁ a₀
          ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
          ⌊(N : ℝ) ^ ((1 - (1 + σ₀) / 2) / 20)⌋₊
          ⌊(N : ℝ) ^ ((1 - (1 + σ₀) / 2) / 20)⌋₊ w| ≤
        C₃ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-1 - δ_T3)) :
    let δ_star : ℝ := min δ_T3 (min (1 - (p.β : ℝ)) (1 / 2 : ℝ))
    ∃ C > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |weightedPrimeCount cfg N q₁ a₀ w -
        cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2| ≤
        C * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) := by
  intro δ_star
  have hδ_star_pos : 0 < δ_star := delta_star_pos p hδ_T3
  have hδ_le_T3 : δ_star ≤ δ_T3 := min_le_left _ _
  have hδ_le_1mβ : δ_star ≤ 1 - (p.β : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_half : δ_star ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set δ₁ : ℝ := (1 - (1 + σ₀) / 2) / 20
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [hQRH.2.1]
  have hδ₁_lt1 : δ₁ < 1 := by dsimp [δ₁]; linarith [hQRH.1]
  set U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
  set z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
  have hζ_lt1 : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  -- Unpack Type I and Type II hypotheses.
  obtain ⟨C₁, hC₁_pos, hT12_atTop⟩ :=
    typeI_main_asymptotic hQRH p cfg hcfg_α hq₁ hη0 hη1 hw_diff hw_supp hw_range
  have hT12 : ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w - T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) -
        cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ) / Real.log (N : ℝ)| ≤
        C₁ * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (N : ℝ) / Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ ((p.β : ℝ) - 1) :=
    eventually_evenAtTop_iff.mpr hT12_atTop
  obtain ⟨C₃, hC₃_pos, hT3_ev⟩ := hT3
  obtain ⟨_, _, hscales_atTop⟩ := eventually_window_scales_TypeI p cfg hcfg_α hq₁ hη0 hδ₁_pos
  -- Auxiliary lower bound on `singularSeriesMod N q₁ / φ(q₁)`.
  set c_S : ℝ := 2 * twinPrimeConst / (q₁ : ℝ)
  have hcS_pos : 0 < c_S := div_pos (by linarith [twinPrimeConst_pos]) (by exact_mod_cast hq₁)
  -- Integral of `w` is in `[0, 1]`.
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, w t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => (hw_range t).1
  have hint_le1 : ∫ t in (0 : ℝ)..1, w t ≤ 1 := by
    have hcont : Continuous w := hw_diff.continuous
    have hle : ∫ t in (0 : ℝ)..1, w t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable 0 1) intervalIntegrable_const
        fun t _ => (hw_range t).2
    simpa [intervalIntegral.integral_const] using hle
  -- Eventual growth/decay bounds.
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_big : ∀ᶠ N : ℕ in atTop, max 2 (2 * |Real.log (η / 2)| + 1) ≤ Real.log (N : ℝ) :=
    hlog_top.eventually (eventually_ge_atTop _)
  have hUV_lt : ∀ᶠ N : ℕ in atTop, ((U_V N : ℕ) : ℝ) < (η / 2) * (N : ℝ) := by
    have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 - δ₁))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hδ₁_lt1)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually (Iio_mem_nhds (half_pos hη0)), eventually_ge_atTop (1 : ℕ)]
      with N hrat hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hfl : ((U_V N : ℕ) : ℝ) ≤ (N : ℝ) ^ δ₁ := Nat.floor_le (by positivity)
    have hpow : (N : ℝ) ^ δ₁ = (N : ℝ) ^ (-(1 - δ₁)) * (N : ℝ) := by
      rw [← Real.rpow_add_one hN_pos.ne']
      congr 1; ring
    have hlt : (N : ℝ) ^ δ₁ < (η / 2) * (N : ℝ) := by
      rw [hpow]
      exact mul_lt_mul_of_pos_right hrat hN_pos
    exact lt_of_le_of_lt hfl hlt
  have hz_le_sqrt : ∀ᶠ N : ℕ in atTop, ((z_N N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have htend : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-(1 - (p.ζ : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hζ_lt1)).comp hlog_top
    filter_upwards [htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hlog_top.eventually (eventually_gt_atTop 1), eventually_ge_atTop (1 : ℕ)]
      with N hrat hL1 hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hfl : ((z_N N : ℕ) : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) :=
      Nat.floor_le (Real.exp_pos _).le
    have hpow : (Real.log (N : ℝ)) ^ (p.ζ : ℝ) =
        (Real.log (N : ℝ)) ^ (-(1 - (p.ζ : ℝ))) * Real.log (N : ℝ) := by
      rw [← Real.rpow_add_one hL_pos.ne']
      congr 1; ring
    have hexp_le : (Real.log (N : ℝ)) ^ (p.ζ : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hrat.le hL_pos.le
    calc ((z_N N : ℕ) : ℝ)
        ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) := hfl
      _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, mul_comm]
  have hsqrt_decay : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-(2 + δ_star)) :=
    eventually_rpow_neg_le_log_rpow (by norm_num) (2 + δ_star)
  -- Explicit final constant `C`.
  set C_tot : ℝ := C₁ + C₃ / c_S + 1 / c_S
  have hCtot_pos : 0 < C_tot := by positivity
  set C : ℝ := C_tot + 2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) + 1 / c_S
  have hC_pos : 0 < C := by
    have hw_pos : 0 < cfg.windowConstant := cfg.windowConstant_pos
    positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_even_evenAtTop,
      eventually_evenAtTop_of_atTop (eventually_ge_atTop (4 : ℕ)),
      eventually_evenAtTop_of_atTop hlog_big,
      eventually_evenAtTop_of_atTop hscales_atTop,
      eventually_evenAtTop_of_atTop hUV_lt,
      eventually_evenAtTop_of_atTop hz_le_sqrt,
      eventually_evenAtTop_of_atTop hsqrt_decay,
      hT12, hT3_ev] with N hEven hN4 hLbig hscales hUV hzs hsqrt_dec h12 h3
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hLbig
  have hL_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hL_ge_2eta : 2 * |Real.log (η / 2)| + 1 ≤ Real.log (N : ℝ) :=
    le_trans (le_max_right _ _) hLbig
  have hsep : cfg.WindowsSeparated N := hscales.1
  have hscale_sq : (cfg.activeScaleUpper N) ^ 2 < (η / 2) * (N : ℝ) := by
    have h16 := hscales.2.2.2.2.2.2.2.1
    have hpos : 0 < η * (N : ℝ) := mul_pos hη0 hN_pos
    linarith
  -- Lower bound on `S_mod := singularSeriesMod N q₁ / φ(q₁)`.
  set S_mod : ℝ := singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have hphi_le : (Nat.totient q₁ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.totient_le q₁
  have hS_ge_cS : c_S ≤ S_mod := by
    dsimp only [c_S, S_mod]
    have hsing := two_mul_twinPrimeConst_le_singularSeriesMod (q₁ := q₁) hEven
    calc 2 * twinPrimeConst / (q₁ : ℝ)
        ≤ 2 * twinPrimeConst / (Nat.totient q₁ : ℝ) :=
          div_le_div_of_nonneg_left (by linarith [twinPrimeConst_pos]) hphi_pos hphi_le
      _ ≤ singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ) :=
          div_le_div_of_nonneg_right hsing hphi_pos.le
  have hS_pos : 0 < S_mod := lt_of_lt_of_le hcS_pos hS_ge_cS
  set M₀ : ℝ := S_mod * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)
  have hM₀_pos : 0 < M₀ := by positivity
  -- Bound `√N ≤ (1 / c_S) * M₀ * (log N)^(-δ_star)`.
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    have h1 : Real.sqrt (N : ℝ) = (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
      norm_num
    have h2 : (Real.log (N : ℝ)) ^ (-(2 + δ_star)) =
        (1 / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) := by
      rw [show -(2 + δ_star) = (-2 : ℝ) + (-δ_star) by ring, Real.rpow_add hL_pos,
        Real.rpow_neg hL_pos.le, Real.rpow_two, one_div]
    have hinv_le : (1 : ℝ) ≤ (1 / c_S) * S_mod := by
      rw [one_div_mul_eq_div, one_le_div hcS_pos]
      exact hS_ge_cS
    calc Real.sqrt (N : ℝ)
        = (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 + δ_star)) :=
          mul_le_mul_of_nonneg_left hsqrt_dec hN_pos.le
      _ = ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) := by
          rw [h2]; ring
      _ ≤ ((1 / c_S) * S_mod) *
            (((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star)) :=
          le_mul_of_one_le_left (by positivity) hinv_le
      _ = (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
          dsimp only [M₀]; ring
  -- Now prove the bound uniformly for all admissible `a₀`.
  intro a₀ hadm
  set I_w : ℝ := ∫ t in (0 : ℝ)..1, w t
  set main_I : ℝ := cfg.windowConstant * I_w * S_mod * (N : ℝ) / Real.log (N : ℝ)
  have hmain_div : main_I / Real.log (N : ℝ) = cfg.windowConstant * I_w * M₀ := by
    dsimp only [main_I, M₀]; field_simp [hL_pos.ne']
  -- Step 1: Type I error divided by `log N`.
  have hE1 : |(T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w -
        T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) - main_I| / Real.log (N : ℝ) ≤
      C₁ * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    have h12a := h12 a₀ hadm
    have hpow_le : (Real.log (N : ℝ)) ^ ((p.β : ℝ) - 1) ≤ (Real.log (N : ℝ)) ^ (-δ_star) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have hdiv := div_le_div_of_nonneg_right h12a hL_pos.le
    calc |(T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w -
            T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) - main_I| / Real.log (N : ℝ)
        ≤ (C₁ * S_mod * (N : ℝ) / Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ ((p.β : ℝ) - 1)) /
            Real.log (N : ℝ) := hdiv
      _ = C₁ * M₀ * (Real.log (N : ℝ)) ^ ((p.β : ℝ) - 1) := by
          dsimp only [M₀]; field_simp [hL_pos.ne']
      _ ≤ C₁ * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  -- Step 2: Type II (`T3_sum`) error divided by `log N`.
  have hE3 : |T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w| / Real.log (N : ℝ) ≤
      (C₃ / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    have h3a := h3 a₀ hadm
    have hpow_eq : (Real.log (N : ℝ)) ^ (-1 - δ_T3) / Real.log (N : ℝ) =
        (1 / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_T3) := by
      have h1 : (Real.log (N : ℝ)) ^ (-1 - δ_T3) =
          (Real.log (N : ℝ)) ^ (-1 : ℝ) * (Real.log (N : ℝ)) ^ (-δ_T3) := by
        rw [sub_eq_add_neg, Real.rpow_add hL_pos]
      rw [h1, Real.rpow_neg_one]
      field_simp [hL_pos.ne']
    have hpow_le : (Real.log (N : ℝ)) ^ (-δ_T3) ≤ (Real.log (N : ℝ)) ^ (-δ_star) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have hinv_le : (1 : ℝ) ≤ (1 / c_S) * S_mod := by
      rw [one_div_mul_eq_div, one_le_div hcS_pos]; exact hS_ge_cS
    calc |T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w| / Real.log (N : ℝ)
        ≤ (C₃ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-1 - δ_T3)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right h3a hL_pos.le
      _ = C₃ * (N : ℝ) * ((Real.log (N : ℝ)) ^ (-1 - δ_T3) / Real.log (N : ℝ)) := by ring
      _ = C₃ * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_T3) := by
          rw [hpow_eq]; ring
      _ ≤ C₃ * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ ((1 / c_S) * S_mod) *
            (C₃ * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star)) :=
          le_mul_of_one_le_left (by positivity) hinv_le
      _ = (C₃ / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
          dsimp only [M₀]; ring
  -- Step 3: Vaughan `z`-sieve defect divided by `log N`.
  have hEv : |weightedVonMangoldtGk cfg N q₁ a₀ w -
        (T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w - T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w +
          T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w)| / Real.log (N : ℝ) ≤
      (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    have hv := vaughan_decomp_goldbach (q₁ := q₁) (a₀ := a₀) (z := z_N N) (U := U_V N) (V := U_V N)
      hN1 hw_supp hw_range hsep hscale_sq hUV
    calc |weightedVonMangoldtGk cfg N q₁ a₀ w -
            (T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w - T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w +
              T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w)| / Real.log (N : ℝ)
        ≤ ((z_N N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hv hL_pos.le
      _ = (z_N N : ℝ) := mul_div_cancel_right₀ _ hL_pos.ne'
      _ ≤ Real.sqrt (N : ℝ) := hzs
      _ ≤ (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := hsqrt_le
  -- Combine Steps 1–3: `|S_Λ / log N - cfg.windowConstant * I_w * M₀| ≤ C_tot * M₀ * (log N)^(-δ_star)`.
  set S_Λ : ℝ := weightedVonMangoldtGk cfg N q₁ a₀ w
  have hSΛ_asymp : |S_Λ / Real.log (N : ℝ) - cfg.windowConstant * I_w * M₀| ≤
      C_tot * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    have htri :
        |S_Λ - main_I| ≤
          |S_Λ - (T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w -
            T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w +
            T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w)| +
          |(T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w -
            T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) - main_I| +
          |T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w| := by
      have hid : S_Λ - main_I =
          (S_Λ - (T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w -
            T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w +
            T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w)) +
          ((T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w -
            T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) - main_I) +
          T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w := by ring
      rw [hid]
      exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    rw [← hmain_div, ← sub_div, abs_div, abs_of_pos hL_pos]
    have hdiv := div_le_div_of_nonneg_right htri hL_pos.le
    rw [add_div, add_div] at hdiv
    calc |S_Λ - main_I| / Real.log (N : ℝ)
        ≤ _ := hdiv
      _ ≤ (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) +
          C₁ * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) +
          (C₃ / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by linarith only [hEv, hE1, hE3]
      _ = C_tot * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by dsimp only [C_tot]; ring
  -- Deduce upper bound `S_Λ / log N ≤ (cfg.windowConstant + C_tot) * M₀`.
  have hSΛ_div_le : S_Λ / Real.log (N : ℝ) ≤ (cfg.windowConstant + C_tot) * M₀ := by
    have hrpow_le1 : (Real.log (N : ℝ)) ^ (-δ_star) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL_ge1 (by linarith only [hδ_star_pos])
    have h1 := (abs_le.mp hSΛ_asymp).2
    have h2 : cfg.windowConstant * I_w * M₀ ≤ cfg.windowConstant * M₀ := by
      have hw_nn : 0 ≤ cfg.windowConstant := cfg.windowConstant_pos.le
      calc cfg.windowConstant * I_w * M₀
          ≤ cfg.windowConstant * 1 * M₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hint_le1 hw_nn) hM₀_pos.le
        _ = cfg.windowConstant * M₀ := by ring
    have h3 : C_tot * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) ≤ C_tot * M₀ := by
      calc C_tot * M₀ * (Real.log (N : ℝ)) ^ (-δ_star)
          ≤ C_tot * M₀ * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (mul_pos hCtot_pos hM₀_pos).le
        _ = C_tot * M₀ := mul_one _
    linarith only [h1, h2, h3]
  -- Step 4: Convert `S_Λ / log N` to `weightedPrimeCount` using prime-power and `log p` bounds.
  set R_w : ℝ := weightedPrimeCount cfg N q₁ a₀ w
  have hcomp := weightedVonMangoldtGk_compare_weightedPrimeCount
    (q₁ := q₁) (a₀ := a₀) hN1 hη0 hη1 hw_supp hw_range hsep hscale_sq
  dsimp only at hcomp
  obtain ⟨hnp_nn, hnp_ub, hlogp_nn, hlogp_ub⟩ := hcomp
  have hRw_nn : 0 ≤ R_w :=
    Finset.sum_nonneg fun _ _ => (hw_range _).1
  -- Since `log N ≥ 2 * |log(η/2)|`, we have `(1/2) * log N * R_w ≤ S_P ≤ S_Λ`.
  have hRw_le : R_w ≤ 2 * (S_Λ / Real.log (N : ℝ)) := by
    have h1 : (Real.log (N : ℝ) - |Real.log (η / 2)|) * R_w ≤ S_Λ := by
      dsimp only [S_Λ, R_w] at *
      linarith
    have h2 : (Real.log (N : ℝ) / 2) * R_w ≤ (Real.log (N : ℝ) - |Real.log (η / 2)|) * R_w :=
      mul_le_mul_of_nonneg_right (by linarith) hRw_nn
    have h3 : (Real.log (N : ℝ) / 2) * R_w ≤ S_Λ := le_trans h2 h1
    rw [mul_div_assoc', le_div_iff₀ hL_pos]
    linarith
  -- Bound `|R_w - S_Λ / log N|`.
  have hRw_sub_SΛ :
      |R_w - S_Λ / Real.log (N : ℝ)| ≤
        (2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) + 1 / c_S) *
          M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    have hnum : |Real.log (N : ℝ) * R_w - S_Λ| ≤
        |Real.log (η / 2)| * R_w + Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      set S_P := ∑ p ∈ (Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p),
        w ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ)
      have h1 : |Real.log (N : ℝ) * R_w - S_P| ≤ |Real.log (η / 2)| * R_w := by
        rw [abs_of_nonneg hlogp_nn]; exact hlogp_ub
      have h2 : |S_P - S_Λ| ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg hnp_nn]; exact hnp_ub
      have hid : Real.log (N : ℝ) * R_w - S_Λ = (Real.log (N : ℝ) * R_w - S_P) + (S_P - S_Λ) := by
        ring
      rw [hid]
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have hdiv_eq : R_w - S_Λ / Real.log (N : ℝ) = (Real.log (N : ℝ) * R_w - S_Λ) / Real.log (N : ℝ) := by
      field_simp [hL_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hL_pos]
    have hinv_L_le : (Real.log (N : ℝ))⁻¹ ≤ (Real.log (N : ℝ)) ^ (-δ_star) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
    have hfirst : |Real.log (η / 2)| * R_w / Real.log (N : ℝ) ≤
        2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
      calc |Real.log (η / 2)| * R_w / Real.log (N : ℝ)
          ≤ |Real.log (η / 2)| * (2 * (S_Λ / Real.log (N : ℝ))) / Real.log (N : ℝ) := by
            gcongr
        _ ≤ |Real.log (η / 2)| * (2 * ((cfg.windowConstant + C_tot) * M₀)) / Real.log (N : ℝ) := by
            gcongr
        _ = (2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) * M₀) * (Real.log (N : ℝ))⁻¹ := by
            ring
        _ ≤ (2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) * M₀) *
              (Real.log (N : ℝ)) ^ (-δ_star) := by
            have hw_pos : 0 < cfg.windowConstant := cfg.windowConstant_pos
            exact mul_le_mul_of_nonneg_left hinv_L_le (by positivity)
        _ = 2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) * M₀ *
              (Real.log (N : ℝ)) ^ (-δ_star) := by ring
    have hsecond : (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
        (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
      rw [mul_div_cancel_right₀ _ hL_pos.ne']
      exact hsqrt_le
    calc |Real.log (N : ℝ) * R_w - S_Λ| / Real.log (N : ℝ)
        ≤ (|Real.log (η / 2)| * R_w + Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hnum hL_pos.le
      _ = |Real.log (η / 2)| * R_w / Real.log (N : ℝ) +
          (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) := add_div _ _ _
      _ ≤ 2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) * M₀ *
            (Real.log (N : ℝ)) ^ (-δ_star) +
          (1 / c_S) * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := add_le_add hfirst hsecond
      _ = (2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) + 1 / c_S) *
            M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by ring
  -- Final triangle inequality.
  have hfinal_eq :
      cfg.windowConstant * I_w * S_mod * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        cfg.windowConstant * I_w * M₀ := by
    dsimp only [M₀]; ring
  have hRHS_eq :
      C * S_mod * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) =
        C * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by
    dsimp only [M₀]; ring
  change |R_w - cfg.windowConstant * I_w * S_mod * (N : ℝ) / (Real.log (N : ℝ)) ^ 2| ≤
    C * S_mod * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star)
  rw [hfinal_eq, hRHS_eq]
  have hid : R_w - cfg.windowConstant * I_w * M₀ =
      (R_w - S_Λ / Real.log (N : ℝ)) + (S_Λ / Real.log (N : ℝ) - cfg.windowConstant * I_w * M₀) := by
    ring
  rw [hid]
  calc |(R_w - S_Λ / Real.log (N : ℝ)) + (S_Λ / Real.log (N : ℝ) - cfg.windowConstant * I_w * M₀)|
      ≤ |R_w - S_Λ / Real.log (N : ℝ)| + |S_Λ / Real.log (N : ℝ) - cfg.windowConstant * I_w * M₀| :=
        abs_add_le _ _
    _ ≤ (2 * |Real.log (η / 2)| * (cfg.windowConstant + C_tot) + 1 / c_S) *
          M₀ * (Real.log (N : ℝ)) ^ (-δ_star) +
        C_tot * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := add_le_add hRw_sub_SΛ hSΛ_asymp
    _ = C * M₀ * (Real.log (N : ℝ)) ^ (-δ_star) := by dsimp only [C]; ring

end SmoothAsymptotic

/-! ## Section 3: Smooth-to-Sharp Deduction of Theorem 1 Eq. `(1.2)` -/

section SmoothToSharpTheorem1

/-- Deterministic smooth-to-sharp squeeze inequality for `weightedPrimeCount`, `bandCount`,
and `endpointTailSet`. -/
lemma weightedPrimeCount_squeeze {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ : ℕ}
    (hN : 1 ≤ N) {η : ℝ} {w : ℝ → ℝ}
    (hw_range : ∀ t, 0 ≤ w t ∧ w t ≤ 1)
    (hw_one : ∀ t ∈ Set.Icc η (1 - η), w t = 1) :
    weightedPrimeCount cfg N q₁ a₀ w ≤ (bandCount cfg N q₁ a₀ : ℝ) ∧
    (bandCount cfg N q₁ a₀ : ℝ) ≤
      weightedPrimeCount cfg N q₁ a₀ w + ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) := by
  have hsq := smooth_sum_squeeze_card (N := N) (by omega) hw_range hw_one
    ((Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p))
  have hfilt :
      ((Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p)).filter
          (fun p : ℕ => (p : ℝ) < η * (N : ℝ) ∨ (1 - η) * (N : ℝ) < (p : ℝ)) =
        endpointTailSet cfg N q₁ a₀ η := by
    unfold endpointTailSet
    rw [Finset.filter_filter]
  rw [hfilt] at hsq
  exact hsq

/-- `bandPred cfg N q₁ a₀ p` depends only on `a₀ % q₁`. -/
private lemma bandPred_mod_iff {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ p : ℕ) :
    bandPred cfg N q₁ a₀ p ↔ bandPred cfg N q₁ (a₀ % q₁) p := by
  unfold bandPred
  have hmod : p ≡ a₀ [MOD q₁] ↔ p ≡ a₀ % q₁ [MOD q₁] := by
    simp [Nat.ModEq]
  rw [hmod]

/-- `endpointTailSet cfg N q₁ a₀ η` depends only on `a₀ % q₁`. -/
lemma endpointTailSet_mod {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ : ℕ) (η : ℝ) :
    endpointTailSet cfg N q₁ a₀ η = endpointTailSet cfg N q₁ (a₀ % q₁) η := by
  unfold endpointTailSet
  congr 1
  ext p
  rw [bandPred_mod_iff]

/-- Uniform-in-`a₀` 2D Selberg endpoint tail bound with `harmonic_window_prod_asymp` absorbed
into a constant `C_tail > 0` independent of `η`, `N`, and `a₀`. -/
lemma endpoint_tails_selberg_bound_uniform {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (cfg : WindowConfig k) {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∃ C_tail > 0, ∀ {η : ℝ}, 0 < η → η ≤ 1 / 10 →
      ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ,
        ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) ≤
          C_tail * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  set C_tail : ℝ := endpointTailConst k * (cfg.windowConstant + 1)
  have hCtail_pos : 0 < C_tail :=
    mul_pos (endpointTailConst_pos k) (by linarith [cfg.windowConstant_pos])
  refine ⟨C_tail, hCtail_pos, fun {η} hη0 hη1 => ?_⟩
  obtain ⟨C_h, hCh_pos, hharm_atTop⟩ := harmonic_window_prod_asymp hQRH cfg
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCh_small : ∀ᶠ N : ℕ in atTop, C_h * (Real.log (N : ℝ)) ^ (-10 : ℝ) ≤ 1 := by
    have htend : Tendsto (fun N : ℕ => C_h * (Real.log (N : ℝ)) ^ (-10 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-10 : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp hlog_top
      simpa using h0.const_mul C_h
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  have hprod_le : ∀ᶠ N in evenAtTop,
      (∏ i : Fin k, ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) ≤ cfg.windowConstant + 1 := by
    filter_upwards [eventually_evenAtTop_of_atTop hharm_atTop,
        eventually_evenAtTop_of_atTop hCh_small] with N h1 h2
    linarith [(abs_le.mp h1).2]
  have hall_r : ∀ᶠ N in evenAtTop, ∀ r ∈ Finset.range q₁,
      ((endpointTailSet cfg N q₁ r η).card : ℝ) ≤
        endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (∏ i : Fin k, ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro r _
    exact endpoint_tails_selberg_bound cfg hq₁ r hη0 hη1
  filter_upwards [eventually_even_evenAtTop, hall_r, hprod_le] with N hEven hr hprod a₀
  have hmod_mem : a₀ % q₁ ∈ Finset.range q₁ := Finset.mem_range.mpr (Nat.mod_lt a₀ hq₁)
  have hbound := hr (a₀ % q₁) hmod_mem
  rw [← endpointTailSet_mod] at hbound
  have hsing_nn : 0 ≤ singularSeriesMod N q₁ := (singularSeriesMod_pos_of_even hEven).le
  have hC_nn : 0 ≤ endpointTailConst k := (endpointTailConst_pos k).le
  calc ((endpointTailSet cfg N q₁ a₀ η).card : ℝ)
      ≤ endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (∏ i : Fin k, ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := hbound
    _ ≤ endpointTailConst k * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (cfg.windowConstant + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by gcongr
    _ = C_tail * η * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by dsimp only [C_tail]; ring

/-- **Theorem 1, Equation `(1.2)` (Uniform-in-`a₀` Sharp Asymptotic)**:
Under `QRH σ₀`, assuming the Type II bound `hT3` holds with a fixed exponent saving `δ_T3 > 0`
for every `0 < η ≤ 1 / 10` and every `C^∞` mollifier `w` supported in `[η / 2, 1 - η / 2]` with
`0 ≤ w ≤ 1`, the sharp band-restricted count `bandCount cfg N q₁ a₀` satisfies Eq. `(1.2)`
uniformly over all admissible residue classes `a₀ [MOD q₁]`. -/
theorem bandCount_uniform_asymptotic_of_T3_bound {σ₀ δ_T3 : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k) (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ))
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hδ_T3 : 0 < δ_T3)
    (hT3 : ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      ∀ (w : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) w →
        Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) →
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
        ∃ C₃ > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
          |T3_sum cfg N q₁ a₀
              ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
              ⌊(N : ℝ) ^ ((1 - (1 + σ₀) / 2) / 20)⌋₊
              ⌊(N : ℝ) ^ ((1 - (1 + σ₀) / 2) / 20)⌋₊ w| ≤
            C₃ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-1 - δ_T3)) :
    ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε := by
  obtain ⟨C_tail, hCtail_pos, htail_unif⟩ := endpoint_tails_selberg_bound_uniform hQRH cfg hq₁
  set L₀ : ℝ := cfg.windowConstant
  have hL₀_pos : 0 < L₀ := cfg.windowConstant_pos
  set δ_star : ℝ := min δ_T3 (min (1 - (p.β : ℝ)) (1 / 2 : ℝ))
  have hδ_star_pos : 0 < δ_star := delta_star_pos p hδ_T3
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  intro ε hε
  set D : ℝ := L₀ + C_tail + 1
  have hD_pos : 0 < D := by positivity
  set η : ℝ := min (1 / 10) (ε / (4 * D))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη1 : η ≤ 1 / 10 := min_le_left _ _
  have hη_eps : η ≤ ε / (4 * D) := min_le_right _ _
  have h4Dη : 4 * D * η ≤ ε := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 4 * D by positivity)).mp hη_eps
    linarith
  obtain ⟨w, hw_diff, hw_supp, hw_range, hw_one, hI_lb, hI_ub⟩ :=
    exists_smooth_mollifier hη0 hη1
  obtain ⟨C_sm, hCsm_pos, hsmooth⟩ :=
    smooth_asymptotic_of_T3_bound hQRH p cfg hcfg_α hq₁ hη0 hη1 hw_diff hw_supp hw_range hδ_T3
      (hT3 η hη0 hη1 w hw_diff hw_supp hw_range)
  have hCsm_small : ∀ᶠ N : ℕ in atTop, C_sm * (Real.log (N : ℝ)) ^ (-δ_star) < ε / 4 := by
    have htend : Tendsto (fun N : ℕ => C_sm * (Real.log (N : ℝ)) ^ (-δ_star)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop hδ_star_pos).comp hlog_top
      simpa using h0.const_mul C_sm
    exact htend.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [eventually_even_evenAtTop,
      eventually_evenAtTop_of_atTop (eventually_ge_atTop (3 : ℕ)),
      eventually_evenAtTop_of_atTop hCsm_small,
      hsmooth, htail_unif hη0 hη1] with N hEven hN3 hsmall hsm htl a₀ hadm
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  set S_mod : ℝ := singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)
  have hS_pos : 0 < S_mod := div_pos (singularSeriesMod_pos_of_even hEven) hphi_pos
  set M₀ : ℝ := S_mod * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)
  have hM₀_pos : 0 < M₀ := by positivity
  -- Rewrite the target ratio as `(bandCount : ℝ) / M₀`.
  have hratio_eq :
      (bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) =
        (bandCount cfg N q₁ a₀ : ℝ) / M₀ := by
    dsimp only [M₀]
    field_simp [hS_pos.ne', hN_pos.ne', hL_pos.ne']
  change |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) - L₀| < ε
  rw [hratio_eq]
  -- Smooth-to-sharp squeeze divided by `M₀`.
  obtain ⟨hsq_lo, hsq_hi⟩ := weightedPrimeCount_squeeze cfg hN1 hw_range hw_one
  have hlo_div : weightedPrimeCount cfg N q₁ a₀ w / M₀ ≤ (bandCount cfg N q₁ a₀ : ℝ) / M₀ :=
    div_le_div_of_nonneg_right hsq_lo hM₀_pos.le
  have hhi_div : (bandCount cfg N q₁ a₀ : ℝ) / M₀ ≤
      weightedPrimeCount cfg N q₁ a₀ w / M₀ + ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) / M₀ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hsq_hi hM₀_pos.le
  -- Endpoint tail ratio `≤ C_tail * η`.
  have htl_div : ((endpointTailSet cfg N q₁ a₀ η).card : ℝ) / M₀ ≤ C_tail * η := by
    have h1 := div_le_div_of_nonneg_right (htl a₀) hM₀_pos.le
    refine le_trans h1 (le_of_eq ?_)
    dsimp only [M₀, S_mod]
    field_simp [hS_pos.ne', hN_pos.ne', hL_pos.ne', hphi_pos.ne',
      (singularSeriesMod_pos_of_even hEven).ne']
  -- Smooth asymptotic ratio `|R_w / M₀ - L₀ * I| < ε / 4`.
  set I_w : ℝ := ∫ t in (0 : ℝ)..1, w t
  have hsm_div : |weightedPrimeCount cfg N q₁ a₀ w / M₀ - L₀ * I_w| < ε / 4 := by
    have h1 := div_le_div_of_nonneg_right (hsm a₀ hadm) hM₀_pos.le
    have hmain_eq : L₀ * I_w * S_mod * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 = L₀ * I_w * M₀ := by
      dsimp only [M₀]; ring
    have hLHS :
        |weightedPrimeCount cfg N q₁ a₀ w -
          L₀ * I_w * S_mod * (N : ℝ) / (Real.log (N : ℝ)) ^ 2| / M₀ =
        |weightedPrimeCount cfg N q₁ a₀ w / M₀ - L₀ * I_w| := by
      rw [hmain_eq,
        show |weightedPrimeCount cfg N q₁ a₀ w - L₀ * I_w * M₀| / M₀ =
          |(weightedPrimeCount cfg N q₁ a₀ w - L₀ * I_w * M₀) / M₀| by
            rw [abs_div, abs_of_pos hM₀_pos],
        sub_div, mul_div_cancel_right₀ _ hM₀_pos.ne']
    have hRHS :
        C_sm * S_mod * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) / M₀ =
          C_sm * (Real.log (N : ℝ)) ^ (-δ_star) := by
      dsimp only [M₀]
      field_simp [hS_pos.ne', hN_pos.ne', hL_pos.ne']
    rw [hLHS, hRHS] at h1
    exact lt_of_le_of_lt h1 hsmall
  have hsm_lt := abs_lt.mp hsm_div
  have hLI_lb : L₀ - 2 * L₀ * η ≤ L₀ * I_w := by nlinarith
  have hLI_ub : L₀ * I_w ≤ L₀ := by nlinarith
  have hbound_eta : (2 * L₀ + C_tail) * η < 3 * ε / 4 := by
    have h1 : 2 * L₀ + C_tail < 2 * D := by dsimp only [D]; linarith
    have h2 : (2 * L₀ + C_tail) * η < 2 * D * η := mul_lt_mul_of_pos_right h1 hη0
    linarith
  have hCtail_eta_nn : 0 ≤ C_tail * η := mul_nonneg hCtail_pos.le hη0.le
  rw [abs_lt]
  constructor <;> linarith

/-- `Filter.Tendsto` form of Theorem 1 Eq. `(1.2)` for fixed `(q₁, a₀)` along the filter
`evenAtTop ⊓ Filter.principal {N | AdmissibleResidue N q₁ a₀}`. -/
theorem bandCount_tendsto_of_uniform {k : ℕ} (cfg : WindowConfig k) (q₁ a₀ : ℕ)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a : ℕ, AdmissibleResidue N q₁ a →
      |(bandCount cfg N q₁ a : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)))
      (evenAtTop ⊓ Filter.principal {N : ℕ | AdmissibleResidue N q₁ a₀})
      (𝓝 cfg.windowConstant) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [hunif ε hε] with N hN hadm
  simpa [Real.dist_eq] using hN a₀ hadm

/-- `Filter.Tendsto` form of Theorem 1 Eq. `(1.2)` specialized to `q₁ = 1, a₀ = 0` on `evenAtTop`,
where `singularSeriesMod N 1 / φ(1) = singularSeries N`. -/
theorem bandCount_tendsto_mod_one_of_uniform {k : ℕ} (cfg : WindowConfig k)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a : ℕ, AdmissibleResidue N 1 a →
      |(bandCount cfg N 1 a : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N 1 / (Nat.totient 1 : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandCount cfg N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 cfg.windowConstant) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hunif ε hε] with N hN
  have h := hN 0 (admissibleResidue_one N)
  simpa [Real.dist_eq, singularSeriesMod_one, Nat.totient_one] using h

/-- Direct `Filter.Tendsto` wrapper of Theorem 1 Eq. `(1.2)` from the Type II `T3_sum` hypothesis. -/
theorem bandCount_tendsto_of_T3_bound {σ₀ δ_T3 : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k) (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ))
    {q₁ : ℕ} (hq₁ : 0 < q₁) (a₀ : ℕ) (hδ_T3 : 0 < δ_T3)
    (hT3 : ∀ (η : ℝ), 0 < η → η ≤ 1 / 10 →
      ∀ (w : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) w →
        Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2) →
        (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
        ∃ C₃ > 0, ∀ᶠ N in evenAtTop, ∀ a : ℕ, AdmissibleResidue N q₁ a →
          |T3_sum cfg N q₁ a
              ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
              ⌊(N : ℝ) ^ ((1 - (1 + σ₀) / 2) / 20)⌋₊
              ⌊(N : ℝ) ^ ((1 - (1 + σ₀) / 2) / 20)⌋₊ w| ≤
            C₃ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-1 - δ_T3)) :
    Tendsto (fun N : ℕ =>
      (bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)))
      (evenAtTop ⊓ Filter.principal {N : ℕ | AdmissibleResidue N q₁ a₀})
      (𝓝 cfg.windowConstant) :=
  bandCount_tendsto_of_uniform cfg q₁ a₀
    (bandCount_uniform_asymptotic_of_T3_bound hQRH p cfg hcfg_α hq₁ hδ_T3 hT3)

end SmoothToSharpTheorem1

/-! ## Section 4: All Three Parts of Corollary 1' from Theorem 1 -/

section Corollaries

/-- Transfer of the uniform-in-`a₀` asymptotic from `bandCount` to `bandDistinctCount`
(all `k + 2` primes `p, ℓ, r_0, ..., r_{k-1}` pairwise distinct). -/
theorem bandDistinctCount_uniform_asymptotic_of_bandCount {k : ℕ} (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε := by
  set c_S : ℝ := 2 * twinPrimeConst / (q₁ : ℝ)
  have hcS_pos : 0 < c_S := div_pos (by linarith [twinPrimeConst_pos]) (by exact_mod_cast hq₁)
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  intro ε hε
  have hdec_pow : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-3 : ℝ) :=
    eventually_rpow_neg_le_log_rpow (by norm_num) 3
  have hsmall_err : ∀ᶠ N : ℕ in atTop, (5 / c_S) * (Real.log (N : ℝ))⁻¹ < ε / 2 := by
    have htend : Tendsto (fun N : ℕ => (5 / c_S) * (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_top
      simpa using h0.const_mul (5 / c_S)
    exact htend.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [eventually_even_evenAtTop,
      eventually_evenAtTop_of_atTop (eventually_ge_atTop (3 : ℕ)),
      eventually_evenAtTop_of_atTop (WindowConfig.eventually_windowsSeparated cfg),
      eventually_evenAtTop_of_atTop
        (WindowConfig.eventually_activeScaleUpper_lt_rpow cfg (δ := 1 / 4) (by norm_num)),
      eventually_evenAtTop_of_atTop hdec_pow,
      eventually_evenAtTop_of_atTop hsmall_err,
      hunif (ε / 2) (half_pos hε)] with N hEven hN3 hsep hscale hdec hsm hmain a₀ hadm
  have hN_pos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have hphi_le : (Nat.totient q₁ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.totient_le q₁
  set S_mod : ℝ := singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)
  have hS_ge_cS : c_S ≤ S_mod := by
    dsimp only [c_S, S_mod]
    have hsing := two_mul_twinPrimeConst_le_singularSeriesMod (q₁ := q₁) hEven
    calc 2 * twinPrimeConst / (q₁ : ℝ)
        ≤ 2 * twinPrimeConst / (Nat.totient q₁ : ℝ) :=
          div_le_div_of_nonneg_left (by linarith [twinPrimeConst_pos]) hphi_pos hphi_le
      _ ≤ singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ) :=
          div_le_div_of_nonneg_right hsing hphi_pos.le
  have hS_pos : 0 < S_mod := lt_of_lt_of_le hcS_pos hS_ge_cS
  -- Bound `bandCount - bandDistinctCount ≤ 5 * N^(1/2)`.
  obtain ⟨hdist_le, hgap_nat⟩ :=
    bandCount_sub_bandDistinctCount_le (q₁ := q₁) (a₀ := a₀) hsep hN_pos
  have hS_nn : 0 ≤ cfg.activeScaleUpper N := by
    unfold WindowConfig.activeScaleUpper
    exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hsq_le : (cfg.activeScaleUpper N) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc (cfg.activeScaleUpper N) ^ 2
        ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
      _ = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hN_posR.le]; norm_num
  have hlog_le_sqrt : Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h := log_le_inv_mul_rpow (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using h
  have hgap_R : (bandCount cfg N q₁ a₀ : ℝ) - (bandDistinctCount cfg N q₁ a₀ : ℝ) ≤
      5 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (bandCount cfg N q₁ a₀ : ℝ) - (bandDistinctCount cfg N q₁ a₀ : ℝ) ≤
        (⌊(cfg.activeScaleUpper N) ^ 2⌋₊ : ℝ) + (N.primeFactors.card : ℝ) := by
      rw [← Nat.cast_sub hdist_le]
      exact_mod_cast hgap_nat
    have hfl : (⌊(cfg.activeScaleUpper N) ^ 2⌋₊ : ℝ) ≤ (cfg.activeScaleUpper N) ^ 2 :=
      Nat.floor_le (sq_nonneg _)
    have hω := omega_le_two_mul_log hN2
    linarith
  have hgap_nn : 0 ≤ (bandCount cfg N q₁ a₀ : ℝ) - (bandDistinctCount cfg N q₁ a₀ : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hdist_le)
  -- Divide the gap by `S_mod * N / (log N)^2`.
  have hgap_ratio :
      |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
        (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ))| <
      ε / 2 := by
    have hsub_eq :
        (bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
          (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) =
        ((bandCount cfg N q₁ a₀ : ℝ) - (bandDistinctCount cfg N q₁ a₀ : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) := by ring
    rw [hsub_eq, abs_of_nonneg (by positivity)]
    have hpow_div : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_posR]
      norm_num
    have hL3 : (Real.log (N : ℝ)) ^ (-3 : ℝ) * (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ))⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_add hL_pos]
      norm_num
      exact Real.rpow_neg_one _
    calc ((bandCount cfg N q₁ a₀ : ℝ) - (bandDistinctCount cfg N q₁ a₀ : ℝ)) *
            (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ))
        ≤ (5 * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 2 / (c_S * (N : ℝ)) := by
          gcongr
      _ = (5 / c_S) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by ring
      _ = (5 / c_S) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by
          rw [hpow_div]; ring
      _ ≤ (5 / c_S) * ((Real.log (N : ℝ)) ^ (-3 : ℝ) * (Real.log (N : ℝ)) ^ 2) := by gcongr
      _ = (5 / c_S) * (Real.log (N : ℝ))⁻¹ := by rw [hL3]
      _ < ε / 2 := hsm
  have hmain_a := hmain a₀ hadm
  have hid :
      (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
        cfg.windowConstant =
      ((bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
        cfg.windowConstant) -
      ((bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
        (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ))) := by
    ring
  change |(bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
    cfg.windowConstant| < ε
  rw [hid]
  calc |((bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
            cfg.windowConstant) -
          ((bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
            (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)))|
      ≤ |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
            cfg.windowConstant| +
        |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ)) -
            (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 / (S_mod * (N : ℝ))| :=
        abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmain_a hgap_ratio
    _ = ε := add_halves ε

/-- `Filter.Tendsto` form for `bandDistinctCount` on
`evenAtTop ⊓ Filter.principal {N | AdmissibleResidue N q₁ a₀}`. -/
theorem bandDistinctCount_tendsto_of_uniform {k : ℕ} (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁) (a₀ : ℕ)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a : ℕ, AdmissibleResidue N q₁ a →
      |(bandCount cfg N q₁ a : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)))
      (evenAtTop ⊓ Filter.principal {N : ℕ | AdmissibleResidue N q₁ a₀})
      (𝓝 cfg.windowConstant) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [bandDistinctCount_uniform_asymptotic_of_bandCount cfg hq₁ hunif ε hε] with N hN hadm
  simpa [Real.dist_eq] using hN a₀ hadm

/-- `Filter.Tendsto` form for `bandDistinctCount` specialized to `q₁ = 1, a₀ = 0` on `evenAtTop`. -/
theorem bandDistinctCount_tendsto_mod_one_of_uniform {k : ℕ} (cfg : WindowConfig k)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a : ℕ, AdmissibleResidue N 1 a →
      |(bandCount cfg N 1 a : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N 1 / (Nat.totient 1 : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandDistinctCount cfg N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 cfg.windowConstant) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [bandDistinctCount_uniform_asymptotic_of_bandCount cfg Nat.one_pos hunif ε hε]
    with N hN
  have h := hN 0 (admissibleResidue_one N)
  simpa [Real.dist_eq, singularSeriesMod_one, Nat.totient_one] using h

/-- **Corollary 1'(1) & (3) — Existence of Exact Pairwise-Distinct `1 + E_{k+1}` Representations**:
For every `k`, window configuration `cfg`, modulus `q₁ > 0`, and eventually every even `N` and
every admissible residue `a₀ [MOD q₁]`, there exist pairwise distinct primes
`p, ℓ, r_0, ..., r_{k-1}` with `p ≡ a₀ [MOD q₁]`, `r_i ∈ cfg.primeWindow N i`,
`N = p + ℓ * ∏ r_i`, `Squarefree (N - p)`, `ω(N - p) = Ω(N - p) = k + 1`, and
`μ(N - p) = (-1)^(k + 1)`. -/
theorem exists_bandDistinct_exact_er_of_uniform {k : ℕ} (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      ∃ p ℓ : ℕ, ∃ r : Fin k → ℕ,
        p.Prime ∧ p < N ∧ p ≡ a₀ [MOD q₁] ∧ ℓ.Prime ∧
        (∀ i, r i ∈ cfg.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = k + 1 ∧
        (N - p).primeFactorsList.length = k + 1 ∧
        ArithmeticFunction.moebius (N - p) = (-1 : ℤ) ^ (k + 1) := by
  have hL₀_pos : 0 < cfg.windowConstant := cfg.windowConstant_pos
  have hdist := bandDistinctCount_uniform_asymptotic_of_bandCount cfg hq₁ hunif
    (cfg.windowConstant / 2) (half_pos hL₀_pos)
  filter_upwards [eventually_even_evenAtTop,
      eventually_evenAtTop_of_atTop (eventually_ge_atTop (2 : ℕ)),
      hdist] with N hEven hN2 hclose a₀ hadm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have hS_pos : 0 < singularSeriesMod N q₁ :=
    lt_of_lt_of_le (by linarith [twinPrimeConst_pos])
      (two_mul_twinPrimeConst_le_singularSeriesMod (q₁ := q₁) hEven)
  have hden_pos : 0 < (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ) := by positivity
  have hratio_pos :
      0 < (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) := by
    have hlt := (abs_lt.mp (hclose a₀ hadm)).1
    linarith
  have hnum_pos : 0 < (bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
    (div_pos_iff_of_pos_right hden_pos).mp hratio_pos
  have hcount_posR : 0 < (bandDistinctCount cfg N q₁ a₀ : ℝ) :=
    pos_of_mul_pos_left hnum_pos (sq_nonneg _)
  have hcount_pos : 0 < bandDistinctCount cfg N q₁ a₀ := by exact_mod_cast hcount_posR
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hcount_pos
  have hp_dist : bandDistinctPred cfg N q₁ a₀ p := (Finset.mem_filter.mp hp_mem).2
  have harith := bandDistinct_arithmetic hp_dist
  obtain ⟨hp_prime, hp_lt, hp_mod, ℓ, r, hℓ_prime, hr_mem, hNp_eq,
    hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r⟩ := hp_dist
  have hsum : N = p + ℓ * ∏ i, r i := by omega
  exact ⟨p, ℓ, r, hp_prime, hp_lt, hp_mod, hℓ_prime, hr_mem, hsum,
    hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, harith.1, harith.2.1, harith.2.2.1, harith.2.2.2⟩

/-- **Corollary 1'(1) (Canonical Exact `1 + E_9` Goldbach Asymptotic & Existence)**:
For `canonicalK8Config` (`k = 8`, `c_i = 2`) at `q₁ = 1, a₀ = 0`, we obtain the exact asymptotic
`((log 2)^8 + o(1)) * 𝔖(N) * N / (log N)^2` for pairwise-distinct representations and, for all
sufficiently large even `N`, exact `1 + E_9` representations with `μ(N - p) = -1` and
`ω(N - p) = Ω(N - p) = 9`. -/
theorem corollary1_part1_e9_of_uniform
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N 1 a₀ →
      |(bandCount canonicalK8Config N 1 a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N 1 / (Nat.totient 1 : ℝ)) * (N : ℝ)) -
        canonicalK8Config.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandDistinctCount canonicalK8Config N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((Real.log 2) ^ 8)) ∧
    ∀ᶠ N in evenAtTop,
      ∃ p ℓ : ℕ, ∃ r : Fin 8 → ℕ,
        p.Prime ∧ p < N ∧ ℓ.Prime ∧
        (∀ i, r i ∈ canonicalK8Config.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = 9 ∧
        (N - p).primeFactorsList.length = 9 ∧
        ArithmeticFunction.moebius (N - p) = -1 := by
  constructor
  · have ht := bandDistinctCount_tendsto_mod_one_of_uniform canonicalK8Config hunif
    rwa [canonicalK8Config_windowConstant] at ht
  · filter_upwards [exists_bandDistinct_exact_er_of_uniform canonicalK8Config Nat.one_pos hunif]
      with N hN
    obtain ⟨p, ℓ, r, hp_prime, hp_lt, _, hℓ_prime, hr_mem, hsum,
      hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, hsq, hω, hΩ, hμ⟩ := hN 0 (admissibleResidue_one N)
    refine ⟨p, ℓ, r, hp_prime, hp_lt, hℓ_prime, hr_mem, hsum,
      hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, hsq, hω, hΩ, ?_⟩
    simpa using hμ

/-- General `q₁ = 4, a₀ = 1` sum-of-two-squares specialization for any `WindowConfig k`:
proves BOTH the `(1 / 2) * cfg.windowConstant` asymptotic (for `bandCount` and `bandDistinctCount`)
AND existence of exact `1 + E_{k+1}` representations with `p = x^2 + y^2 ≡ 1 [MOD 4]`. -/
theorem bandDistinct_sum_two_squares_of_uniform {k : ℕ} (cfg : WindowConfig k)
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N 4 a₀ →
      |(bandCount cfg N 4 a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N 4 / (Nat.totient 4 : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandCount cfg N 4 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((1 / 2 : ℝ) * cfg.windowConstant)) ∧
    Tendsto (fun N : ℕ =>
      (bandDistinctCount cfg N 4 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((1 / 2 : ℝ) * cfg.windowConstant)) ∧
    ∀ᶠ N in evenAtTop,
      ∃ p x y ℓ : ℕ, ∃ r : Fin k → ℕ,
        p.Prime ∧ p < N ∧ p ≡ 1 [MOD 4] ∧ x ^ 2 + y ^ 2 = p ∧ ℓ.Prime ∧
        (∀ i, r i ∈ cfg.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = k + 1 ∧
        (N - p).primeFactorsList.length = k + 1 ∧
        ArithmeticFunction.moebius (N - p) = (-1 : ℤ) ^ (k + 1) := by
  have hphi4 : Nat.totient 4 = 2 := by decide
  have hphi4R : (Nat.totient 4 : ℝ) = 2 := by exact_mod_cast hphi4
  have hdist_unif := bandDistinctCount_uniform_asymptotic_of_bandCount cfg (by norm_num) hunif
  -- Helper converting a uniform `q₁ = 4` asymptotic to the `(1/2) * windowConstant` `Tendsto`.
  have mk_tendsto : ∀ (F : ℕ → ℕ → ℕ),
      (∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N 4 a₀ →
        |(F N a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
            ((singularSeriesMod N 4 / (Nat.totient 4 : ℝ)) * (N : ℝ)) -
          cfg.windowConstant| < ε) →
      Tendsto (fun N : ℕ =>
        (F N 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 / (singularSeries N * (N : ℝ)))
        evenAtTop (𝓝 ((1 / 2 : ℝ) * cfg.windowConstant)) := by
    intro F hF
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_even_evenAtTop,
        eventually_evenAtTop_of_atTop (eventually_ge_atTop (2 : ℕ)),
        hF (2 * ε) (by linarith)] with N hEven hN2 hbound
    have h1 := hbound 1 (admissibleResidue_four_one hEven hN2)
    rw [singularSeriesMod_four_of_even hEven, hphi4R] at h1
    rw [Real.dist_eq]
    have heq :
        (F N 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 / (singularSeries N * (N : ℝ)) -
          (1 / 2 : ℝ) * cfg.windowConstant =
        ((F N 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 / ((singularSeries N / 2) * (N : ℝ)) -
          cfg.windowConstant) / 2 := by
      have hS_ne : singularSeries N ≠ 0 := (singularSeries_pos N).ne'
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp [hS_ne, hN_ne]
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨mk_tendsto (fun N a₀ => bandCount cfg N 4 a₀) hunif,
    mk_tendsto (fun N a₀ => bandDistinctCount cfg N 4 a₀) hdist_unif, ?_⟩
  filter_upwards [eventually_even_evenAtTop,
      eventually_evenAtTop_of_atTop (eventually_ge_atTop (2 : ℕ)),
      exists_bandDistinct_exact_er_of_uniform cfg (by norm_num) hunif] with N hEven hN2 hex
  obtain ⟨p, ℓ, r, hp_prime, hp_lt, hp_mod, hℓ_prime, hr_mem, hsum,
    hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, hsq, hω, hΩ, hμ⟩ :=
    hex 1 (admissibleResidue_four_one hEven hN2)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_mod4 : p % 4 ≠ 3 := by
    rw [Nat.ModEq] at hp_mod
    omega
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq hp_mod4
  exact ⟨p, x, y, ℓ, r, hp_prime, hp_lt, hp_mod, hxy, hℓ_prime, hr_mem, hsum,
    hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, hsq, hω, hΩ, hμ⟩

/-- **Corollary 1'(2) (Exact `1 + E_9` with Sum-of-Two-Squares Prime `p = x^2 + y^2 ≡ 1 [MOD 4]`)**:
Specializes `q₁ = 4, a₀ = 1` on `canonicalK8Config`, proving BOTH the `(1 / 2) * (log 2)^8`
asymptotic (for both `bandCount` and `bandDistinctCount`) AND eventual existence of exact
pairwise-distinct `1 + E_9` representations `N = p + ℓ * ∏ r_i` with `p = x^2 + y^2 ≡ 1 [MOD 4]`,
`Squarefree (N - p)`, `ω(N - p) = Ω(N - p) = 9`, and `μ(N - p) = -1`. -/
theorem exists_e9_sum_two_squares_of_uniform
    (hunif : ∀ ε > 0, ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N 4 a₀ →
      |(bandCount canonicalK8Config N 4 a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N 4 / (Nat.totient 4 : ℝ)) * (N : ℝ)) -
        canonicalK8Config.windowConstant| < ε) :
    Tendsto (fun N : ℕ =>
      (bandCount canonicalK8Config N 4 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((1 / 2 : ℝ) * (Real.log 2) ^ 8)) ∧
    Tendsto (fun N : ℕ =>
      (bandDistinctCount canonicalK8Config N 4 1 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((1 / 2 : ℝ) * (Real.log 2) ^ 8)) ∧
    ∀ᶠ N in evenAtTop,
      ∃ p x y ℓ : ℕ, ∃ r : Fin 8 → ℕ,
        p.Prime ∧ p < N ∧ p ≡ 1 [MOD 4] ∧ x ^ 2 + y ^ 2 = p ∧ ℓ.Prime ∧
        (∀ i, r i ∈ canonicalK8Config.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = 9 ∧
        (N - p).primeFactorsList.length = 9 ∧
        ArithmeticFunction.moebius (N - p) = -1 := by
  obtain ⟨ht1, ht2, hex⟩ := bandDistinct_sum_two_squares_of_uniform canonicalK8Config hunif
  rw [canonicalK8Config_windowConstant] at ht1 ht2
  refine ⟨ht1, ht2, ?_⟩
  filter_upwards [hex] with N hN
  obtain ⟨p, x, y, ℓ, r, hp_prime, hp_lt, hp_mod, hxy, hℓ_prime, hr_mem, hsum,
    hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, hsq, hω, hΩ, hμ⟩ := hN
  refine ⟨p, x, y, ℓ, r, hp_prime, hp_lt, hp_mod, hxy, hℓ_prime, hr_mem, hsum,
    hinj, hℓ_ne, hp_ne_ℓ, hp_ne_r, hsq, hω, hΩ, ?_⟩
  simpa using hμ

end Corollaries

end GoldbachE9
