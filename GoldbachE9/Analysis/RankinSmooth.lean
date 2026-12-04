import GoldbachE9.Reduction.Vaughan
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Abel Partial Summation, Elementary Mertens Bounds, Rankin Smooth-Number Tail, and `V(z)`

This module formalizes the analytic number theory tools needed by `QRHBounds.lean`,
`MajorArc.lean`, and `TypeI.lean`:

1. **Abel Partial Summation**:
   - `abel_summation_discrete`, `abel_summation_discrete_sub`, `abel_summation_discrete_shift`:
     exact discrete summation-by-parts identities over any `CommRing`.
   - `abel_summation_integral`, `abel_summation_complex`, `abel_summation_real`:
     `C¹` integral Abel partial summation on `(A, B]`.
   - `norm_sum_mul_le_of_partial_sum`, `norm_sum_mul_le_of_partial_sum_integral`:
     bounded-variation estimates from partial-sum bounds `‖S n - S A‖ ≤ M`.
2. **Elementary Mertens & Smooth-Reciprocal Bounds**:
   - `sum_prime_log_div_le`: elementary Mertens' first-theorem upper bound
     `∑_{p ≤ n} (log p) / p ≤ log n + (2 log 2 - 1) + (log n + 1) / n`.
   - `sum_prime_inv_le`: explicit Mertens' second-theorem upper bound
     `∑_{p ≤ z} 1 / p ≤ log (log z) + 2` for `z ≥ 2`.
   - `prod_one_sub_prime_inv_inv_le`: explicit Mertens' third-theorem upper bound
     `∏_{p ≤ z} (1 - 1 / p)⁻¹ ≤ 4 * log (2 * z)` for `z ≥ 1`.
   - `sum_smooth_inv_le`, `sum_smooth_rpow_le_euler_general`: finite Euler-product upper bounds
     for sums over `z`-smooth integers.
3. **Rankin Smooth-Number Tail**:
   - `prod_one_sub_prime_rpow_inv_le`: tilted Euler-product bound at `η = 1 / log z`:
     `∏_{p ≤ z} (1 - p^{-(1 - η)})⁻¹ ≤ 10000 * (log (2 * z)) ^ 3` for `z ≥ 3`.
   - `sum_smooth_rpow_le_euler`: smooth sum bound by tilted Euler product.
   - `rankin_smooth_tail`: Rankin's trick smooth-number tail bound
     `∑_{a ≤ M, P^+(a) ≤ z, a > Y} 1 / a ≤ 10000 * (log (2 * z)) ^ 3 * exp (-log Y / log z)`.
4. **Sieve Local Product `V(z) = ∏_{p ≤ z} (1 - 1 / p)`**:
   - `sieveV`, `V_z_pos`, `V_z_le_one`, `V_z_inv_le`, `V_z_le_inv_log`, `V_z_asymp_bound`.
-/

open scoped Classical
open Finset MeasureTheory

namespace GoldbachE9

/-! ### Section 1: Abel Partial Summation -/

section AbelSummation

/-- Helper: `S(n) - S(n - 1) = a(n)` for `S(n) = ∑_{k=1}^n a(k)` and `n ≥ 1`. -/
private lemma partialSum_sub_pred {R : Type*} [AddCommGroup R] (a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, a k) - (∑ k ∈ Finset.Icc 1 (n - 1), a k) = a n := by
  have hsub : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsub, Finset.sum_insert hnotmem, add_sub_cancel_right]

/-- Discrete Abel partial summation (forward-difference form): for `A < B` and `S n = ∑_{k=1}^n a k`,
`∑_{n ∈ (A, B]} a n * f n = S B * f B - S A * f (A + 1) + ∑_{n ∈ [A+1, B)} S n * (f n - f (n+1))`. -/
theorem abel_summation_discrete {R : Type*} [CommRing R] {A B : ℕ} (hAB : A < B)
    (a f : ℕ → R) :
    let S : ℕ → R := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ n ∈ Finset.Ioc A B, a n * f n =
      S B * f B - S A * f (A + 1) +
        ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f (n + 1)) := by
  intro S
  have h1 : ∑ n ∈ Finset.Ioc A B, a n * f n =
      (∑ n ∈ Finset.Ioc A B, S n * f n) - ∑ n ∈ Finset.Ioc A B, S (n - 1) * f n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    rw [← partialSum_sub_pred a hn1, sub_mul]
  have hshift : ∑ n ∈ Finset.Ioc A B, S (n - 1) * f n =
      ∑ m ∈ Finset.Ico A B, S m * f (m + 1) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro n₁ hn₁ n₂ hn₂ h
      rw [Finset.mem_Ioc] at hn₁ hn₂
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      have : n - 1 + 1 = n := by omega
      rw [this]
  have hIoc_split : Finset.Ioc A B = insert B (Finset.Ico (A + 1) B) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hB_notmem : B ∉ Finset.Ico (A + 1) B := by simp
  have hIco_split : Finset.Ico A B = insert A (Finset.Ico (A + 1) B) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hA_notmem : A ∉ Finset.Ico (A + 1) B := by simp
  rw [h1, hshift, hIoc_split, Finset.sum_insert hB_notmem, hIco_split,
    Finset.sum_insert hA_notmem]
  have hdiff : (∑ n ∈ Finset.Ico (A + 1) B, S n * f n) -
      (∑ n ∈ Finset.Ico (A + 1) B, S n * f (n + 1)) =
      ∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f (n + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => (mul_sub _ _ _).symm
  rw [← hdiff]
  ring

/-- Discrete Abel partial summation (backward-difference form): for `A ≤ B` and `S n = ∑_{k=1}^n a k`,
`∑_{n ∈ (A, B]} a n * f n = S B * f B - S A * f A - ∑_{n ∈ (A, B]} S (n - 1) * (f n - f (n - 1))`. -/
theorem abel_summation_discrete_sub {R : Type*} [CommRing R] {A B : ℕ} (hAB : A ≤ B)
    (a f : ℕ → R) :
    let S : ℕ → R := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ n ∈ Finset.Ioc A B, a n * f n =
      S B * f B - S A * f A -
        ∑ n ∈ Finset.Ioc A B, S (n - 1) * (f n - f (n - 1)) := by
  intro S
  have htele : ∑ n ∈ Finset.Ioc A B, (S n * f n - S (n - 1) * f (n - 1)) =
      S B * f B - S A * f A := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Ioc A k := by simp
      rw [hIoc, Finset.sum_insert hnotmem, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hsplit : ∑ n ∈ Finset.Ioc A B, (S n * f n - S (n - 1) * f (n - 1)) =
      (∑ n ∈ Finset.Ioc A B, a n * f n) +
        ∑ n ∈ Finset.Ioc A B, S (n - 1) * (f n - f (n - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hpred := partialSum_sub_pred a hn1
    change S n - S (n - 1) = a n at hpred
    rw [← hpred]
    ring
  rw [hsplit] at htele
  exact eq_sub_of_add_eq htele

/-- Shifted discrete Abel partial summation: for `A < B` and `S n = ∑_{k=1}^n a k`,
`∑_{n ∈ (A, B]} a n * f n = (S B - S A) * f B + ∑_{n ∈ [A+1, B)} (S n - S A) * (f n - f (n+1))`. -/
theorem abel_summation_discrete_shift {R : Type*} [CommRing R] {A B : ℕ} (hAB : A < B)
    (a f : ℕ → R) :
    let S : ℕ → R := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ n ∈ Finset.Ioc A B, a n * f n =
      (S B - S A) * f B +
        ∑ n ∈ Finset.Ico (A + 1) B, (S n - S A) * (f n - f (n + 1)) := by
  intro S
  have htele : ∑ n ∈ Finset.Ico (A + 1) B, (f n - f (n + 1)) = f (A + 1) - f B := by
    have hle : A + 1 ≤ B := hAB
    clear hAB
    induction B, hle using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIco : Finset.Ico (A + 1) (k + 1) = insert k (Finset.Ico (A + 1) k) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Ico (A + 1) k := by simp
      rw [hIco, Finset.sum_insert hnotmem, ih]
      ring
  rw [abel_summation_discrete hAB a f]
  have hsum : ∑ n ∈ Finset.Ico (A + 1) B, (S n - S A) * (f n - f (n + 1)) =
      (∑ n ∈ Finset.Ico (A + 1) B, S n * (f n - f (n + 1))) -
        S A * (f (A + 1) - f B) := by
    rw [← htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => sub_mul _ _ _
  rw [hsum]
  ring

/-- `C¹` Abel partial summation (generic over `𝕜 = ℝ` or `ℂ`): for `A ≤ B`, `a : ℕ → 𝕜`,
`f f' : ℝ → 𝕜` with `HasDerivAt f (f' t) t` on `[A, B]` and `ContinuousOn f' [A, B]`:
`∑_{n ∈ (A, B]} a n * f n = S B * f B - S A * f A - ∫ t in A..B, S ⌊t⌋₊ * f' t`. -/
theorem abel_summation_integral {𝕜 : Type*} [RCLike 𝕜] {A B : ℕ} (hAB : A ≤ B)
    (a : ℕ → 𝕜) {f f' : ℝ → 𝕜}
    (hf : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (A : ℝ) (B : ℝ))) :
    let S : ℕ → 𝕜 := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ n ∈ Finset.Ioc A B, a n * f (n : ℝ) =
      S B * f (B : ℝ) - S A * f (A : ℝ) -
        ∫ t in (A : ℝ)..(B : ℝ), S ⌊t⌋₊ * f' t := by
  intro S
  let c : ℕ → 𝕜 := fun k => if k = 0 then 0 else a k
  have hSc : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, c k = S n := by
    intro n
    have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert h0]
    simp only [c, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hk0]
  have hdiff : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), DifferentiableAt ℝ f t :=
    fun t ht => (hf t ht).differentiableAt
  have hint : IntegrableOn (deriv f) (Set.Icc (A : ℝ) (B : ℝ)) :=
    hf'.integrableOn_Icc.congr_fun (fun t ht => (hf t ht).deriv.symm) measurableSet_Icc
  have hmath := sum_mul_eq_sub_sub_integral_mul' c hAB hdiff hint
  have hLHS : ∑ n ∈ Finset.Ioc A B, a n * f (n : ℝ) =
      ∑ k ∈ Finset.Ioc A B, f (k : ℝ) * c k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
    simp only [c, hk0, ↓reduceIte, mul_comm]
  have hInt : ∫ t in Set.Ioc (A : ℝ) (B : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ t in (A : ℝ)..(B : ℝ), S ⌊t⌋₊ * f' t := by
    rw [intervalIntegral.integral_of_le (Nat.cast_le.mpr hAB)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hSc ⌊t⌋₊, (hf t (Set.Ioc_subset_Icc_self ht)).deriv, mul_comm]
  rw [hLHS, hmath, hSc B, hSc A, hInt, mul_comm (f (B : ℝ)), mul_comm (f (A : ℝ))]

/-- Complex `C¹` Abel partial summation. -/
theorem abel_summation_complex {A B : ℕ} (hAB : A ≤ B)
    (a : ℕ → ℂ) {f f' : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (A : ℝ) (B : ℝ))) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ n ∈ Finset.Ioc A B, a n * f (n : ℝ) =
      S B * f (B : ℝ) - S A * f (A : ℝ) -
        ∫ t in (A : ℝ)..(B : ℝ), S ⌊t⌋₊ * f' t :=
  abel_summation_integral hAB a hf hf'

/-- Real `C¹` Abel partial summation. -/
theorem abel_summation_real {A B : ℕ} (hAB : A ≤ B)
    (a : ℕ → ℝ) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (A : ℝ) (B : ℝ))) :
    let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
    ∑ n ∈ Finset.Ioc A B, a n * f (n : ℝ) =
      S B * f (B : ℝ) - S A * f (A : ℝ) -
        ∫ t in (A : ℝ)..(B : ℝ), S ⌊t⌋₊ * f' t :=
  abel_summation_integral hAB a hf hf'

/-- Bounded-variation Abel summation bound: if `‖S n - S A‖ ≤ M` for all `n ∈ [A, B]`, then
`‖∑_{n ∈ (A, B]} a n * f n‖ ≤ M * (‖f B‖ + ∑_{n ∈ [A+1, B)} ‖f n - f (n + 1)‖)`. -/
theorem norm_sum_mul_le_of_partial_sum {𝕜 : Type*} [NormedField 𝕜] {A B : ℕ} (hAB : A ≤ B)
    (a f : ℕ → 𝕜) {M : ℝ}
    (hM : ∀ n ∈ Finset.Icc A B,
      ‖(∑ k ∈ Finset.Icc 1 n, a k) - (∑ k ∈ Finset.Icc 1 A, a k)‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc A B, a n * f n‖ ≤
      M * (‖f B‖ + ∑ n ∈ Finset.Ico (A + 1) B, ‖f n - f (n + 1)‖) := by
  have hM_nn : 0 ≤ M := by
    have hA := hM A (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩)
    rw [sub_self, norm_zero] at hA
    exact hA
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, norm_zero]
    exact mul_nonneg hM_nn (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · rw [abel_summation_discrete_shift hlt a f]
    calc ‖((∑ k ∈ Finset.Icc 1 B, a k) - (∑ k ∈ Finset.Icc 1 A, a k)) * f B +
            ∑ n ∈ Finset.Ico (A + 1) B,
              ((∑ k ∈ Finset.Icc 1 n, a k) - (∑ k ∈ Finset.Icc 1 A, a k)) * (f n - f (n + 1))‖
        ≤ ‖((∑ k ∈ Finset.Icc 1 B, a k) - (∑ k ∈ Finset.Icc 1 A, a k)) * f B‖ +
            ‖∑ n ∈ Finset.Ico (A + 1) B,
              ((∑ k ∈ Finset.Icc 1 n, a k) - (∑ k ∈ Finset.Icc 1 A, a k)) * (f n - f (n + 1))‖ :=
          norm_add_le _ _
      _ ≤ ‖(∑ k ∈ Finset.Icc 1 B, a k) - (∑ k ∈ Finset.Icc 1 A, a k)‖ * ‖f B‖ +
            ∑ n ∈ Finset.Ico (A + 1) B,
              ‖(∑ k ∈ Finset.Icc 1 n, a k) - (∑ k ∈ Finset.Icc 1 A, a k)‖ * ‖f n - f (n + 1)‖ := by
          rw [norm_mul]
          gcongr
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul]
      _ ≤ M * ‖f B‖ + ∑ n ∈ Finset.Ico (A + 1) B, M * ‖f n - f (n + 1)‖ := by
          gcongr with n hn
          · exact hM B (Finset.mem_Icc.mpr ⟨hAB, le_rfl⟩)
          · exact hM n (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hn).1; omega,
              le_of_lt (Finset.mem_Ico.mp hn).2⟩)
      _ = M * (‖f B‖ + ∑ n ∈ Finset.Ico (A + 1) B, ‖f n - f (n + 1)‖) := by
          rw [← Finset.mul_sum, ← mul_add]

/-- Smooth bounded-variation Abel summation bound: if `‖S n - S A‖ ≤ M` on `[A, B]` and `f` is
`C¹` on `[A, B]` with derivative `f'`, then
`‖∑_{n ∈ (A, B]} a n * f n‖ ≤ M * (‖f B‖ + ∫ t in A..B, ‖f' t‖)`. -/
theorem norm_sum_mul_le_of_partial_sum_integral {𝕜 : Type*} [RCLike 𝕜] {A B : ℕ} (hAB : A ≤ B)
    (a : ℕ → 𝕜) {f f' : ℝ → 𝕜}
    (hf : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (A : ℝ) (B : ℝ)))
    {M : ℝ}
    (hM : ∀ n ∈ Finset.Icc A B,
      ‖(∑ k ∈ Finset.Icc 1 n, a k) - (∑ k ∈ Finset.Icc 1 A, a k)‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc A B, a n * f (n : ℝ)‖ ≤
      M * (‖f (B : ℝ)‖ + ∫ t in (A : ℝ)..(B : ℝ), ‖f' t‖) := by
  have hM_nn : 0 ≤ M := by
    have hA := hM A (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩)
    rw [sub_self, norm_zero] at hA
    exact hA
  have hdisc := norm_sum_mul_le_of_partial_sum hAB a (fun n => f (n : ℝ)) hM
  refine hdisc.trans ?_
  gcongr
  have hint_all : ∀ u v : ℝ, (A : ℝ) ≤ u → u ≤ v → v ≤ (B : ℝ) →
      IntervalIntegrable f' volume u v := by
    intro u v hu huv hv
    exact (hf'.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have hstep : ∀ n ∈ Finset.Ico (A + 1) B,
      ‖f (n : ℝ) - f ((n + 1 : ℕ) : ℝ)‖ ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖f' t‖ := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hAn : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show A ≤ n by omega)
    have hnB : ((n + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show n + 1 ≤ B by omega)
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hftc : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), f' t =
        f ((n + 1 : ℕ) : ℝ) - f (n : ℝ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
        (hint_all _ _ hAn hle hnB)
      rw [Set.uIcc_of_le hle] at ht
      exact hf t ⟨hAn.trans ht.1, ht.2.trans hnB⟩
    rw [norm_sub_rev, ← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hle
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · simp
  · calc ∑ n ∈ Finset.Ico (A + 1) B, ‖f (n : ℝ) - f ((n + 1 : ℕ) : ℝ)‖
        ≤ ∑ n ∈ Finset.Ico (A + 1) B, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖f' t‖ :=
          Finset.sum_le_sum hstep
      _ = ∫ t in ((A + 1 : ℕ) : ℝ)..(B : ℝ), ‖f' t‖ := by
          have hsum_adj : ∀ k : ℕ, A + 1 ≤ k → k ≤ B →
              ∑ n ∈ Finset.Ico (A + 1) k, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖f' t‖ =
                ∫ t in ((A + 1 : ℕ) : ℝ)..(k : ℝ), ‖f' t‖ := by
            intro k hAk hkB
            induction k, hAk using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hIco : Finset.Ico (A + 1) (m + 1) = insert m (Finset.Ico (A + 1) m) := by
                ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hnotmem : m ∉ Finset.Ico (A + 1) m := by simp
              rw [hIco, Finset.sum_insert hnotmem, ih (by omega), add_comm]
              refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
              · exact (hint_all _ _ (by exact_mod_cast Nat.le_succ A)
                  (by exact_mod_cast hm) (by exact_mod_cast (show m ≤ B by omega))).norm
              · exact (hint_all _ _ (by exact_mod_cast (show A ≤ m by omega))
                  (by exact_mod_cast Nat.le_succ m) (by exact_mod_cast hkB)).norm
          exact hsum_adj B hlt le_rfl
      _ ≤ ∫ t in (A : ℝ)..(B : ℝ), ‖f' t‖ := by
          have hA1B : ((A + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hlt
          have hAA1 : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ A
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (a := (A : ℝ)) (b := ((A + 1 : ℕ) : ℝ)) (c := (B : ℝ))
            (hint_all _ _ le_rfl hAA1 hA1B).norm
            (hint_all _ _ hAA1 hA1B le_rfl).norm
          have hnn : 0 ≤ ∫ t in (A : ℝ)..((A + 1 : ℕ) : ℝ), ‖f' t‖ :=
            intervalIntegral.integral_nonneg hAA1 fun _ _ => norm_nonneg _
          linarith

end AbelSummation

/-! ### Section 2: Elementary Mertens & Smooth-Reciprocal Bounds -/

section MertensAndSmooth

/-- Elementary calculus inequality: for `0 ≤ u < 1`, `-log (1 - u) ≤ u + u ^ 2 / (2 * (1 - u))`. -/
lemma neg_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) ≤ u + u ^ 2 / (2 * (1 - u)) := by
  let g : ℝ → ℝ := fun x => x + x ^ 2 / (2 * (1 - x)) + Real.log (1 - x)
  let g' : ℝ → ℝ := fun x => x ^ 2 / (2 * (1 - x) ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc 0 u, HasDerivAt g (g' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hu0] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have h2x : 2 * (1 - x) ≠ 0 := mul_ne_zero two_ne_zero h1x
    have hd1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hd3 : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul 2
    have hdq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 - t)))
        ((2 * x * (2 * (1 - x)) - x ^ 2 * (-2)) / (2 * (1 - x)) ^ 2) x :=
      hd2.div hd3 h2x
    have hdl : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x)
    have hsum := (hd1.add hdq).add hdl
    convert hsum using 1
    dsimp only [g']
    field_simp [h1x]
    ring
  have hint : IntervalIntegrable g' volume 0 u := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu0 ?_
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hden : 2 * (1 - x) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h1x)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..u, g' x :=
    intervalIntegral.integral_nonneg hu0 fun x _ => by dsimp only [g']; positivity
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Telescoping bound: for `1 ≤ a ≤ b`, `∑_{n ∈ (a, b]} 1 / (n * (n - 1)) ≤ 1 / a`. -/
lemma sum_Ioc_inv_mul_pred_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
  have heq : ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
      (1 : ℝ) / (a : ℝ) - 1 / (b : ℝ) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Ioc a k := by simp
      rw [hIoc, Finset.sum_insert hnotmem, ih]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hsub]
      field_simp [hk0, hk1]
      push_cast; ring
  rw [heq]
  have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  linarith

/-- For every prime `p` and natural number `n`, `p ^ (n / p) ∣ n !`. -/
lemma prime_pow_div_dvd_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    by_cases hdvd : p ∣ k + 1
    · have hdiv : (k + 1) / p = k / p + 1 := by
        obtain ⟨q, hq⟩ := hdvd
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hpos
          · simp at hq
          · exact hpos
        have hpq : p * q = p * (q - 1) + p := by
          calc p * q = p * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hqpos]
            _ = p * (q - 1) + p := by ring
        have hp_pos : 1 ≤ p := hp.one_le
        have hk : k = p * (q - 1) + (p - 1) := by omega
        rw [hq, Nat.mul_div_cancel_left q hp.pos, hk]
        have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.one_pos
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
        omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul hdvd ih
    · have hdiv : (k + 1) / p = k / p := by
        have hrem := Nat.div_add_mod k p
        have hmod_lt : k % p < p := Nat.mod_lt k hp.pos
        have hmod_ne : k % p + 1 ≠ p := by
          intro heq
          apply hdvd
          refine ⟨k / p + 1, ?_⟩
          have hmul : p * (k / p + 1) = p * (k / p) + p := by ring
          omega
        have hlt : k % p + 1 < p := by omega
        have hk1 : k + 1 = p * (k / p) + (k % p + 1) := by omega
        rw [hk1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih (k + 1)

/-- Elementary Stirling upper bound: for `n ≥ 1`, `log (n !) ≤ (n + 1) * log n - n + 1`. -/
lemma log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : 1 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
      have h1 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']; ring
      rw [h1] at hlog
      have h2 := mul_le_mul_of_nonneg_left (neg_le_neg hlog) hk1_pos.le
      have h3 : ((k : ℝ) + 1) * -(-1 / ((k : ℝ) + 1)) = 1 := by field_simp [hk1_pos.ne']
      linarith
    push_cast
    linarith

/-- Monotonicity of `(log n + 1) / n` on `ℕ_{≥ 1}`: if `1 ≤ m ≤ n`, then
`(log n + 1) / n ≤ (log m + 1) / m`. -/
lemma log_add_one_div_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (Real.log (n : ℝ) + 1) / (n : ℝ) ≤ (Real.log (m : ℝ) + 1) / (m : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk1 : 1 ≤ k := le_trans hm hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hk1_pos hk_pos]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hk_pos.le
    have hsimp : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
      push_cast; field_simp [hk_pos.ne']; ring
    rw [hsimp] at hmul
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    push_cast at hmul ⊢
    nlinarith

/-- Elementary Mertens' first-theorem upper bound: for `n ≥ 1`,
`∑_{p ≤ n} (log p) / p ≤ log n + (2 log 2 - 1) + (log n + 1) / n`. -/
theorem sum_prime_log_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (n : ℝ) + (2 * Real.log 2 - 1) + (Real.log (n : ℝ) + 1) / (n : ℝ) := by
  let P := (Finset.Icc 2 n).filter Nat.Prime
  have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∏ p ∈ s, p ^ (n / p) ∣ n.factorial := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert q s hq ih =>
      intro hall
      rw [Finset.prod_insert hq]
      have hqp : q.Prime := hall q (Finset.mem_insert_self q s)
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hall p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ (n / q)) (∏ p ∈ s, p ^ (n / p)) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpp : p.Prime := hs_prime p hp
        have hne : q ≠ p := fun heq => hq (heq ▸ hp)
        exact ((Nat.coprime_primes hqp hpp).mpr hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (prime_pow_div_dvd_factorial hqp n) (ih hs_prime)
  have hdvd : ∏ p ∈ P, p ^ (n / p) ∣ n.factorial :=
    hprod_dvd P (fun p hp => (Finset.mem_filter.mp hp).2)
  have hprod_le : (∏ p ∈ P, (p ^ (n / p) : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hdvd
  have hprod_pos : (0 : ℝ) < ∏ p ∈ P, ((p : ℝ) ^ (n / p)) :=
    Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _
  have hsum_floor : ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      Real.log (n.factorial : ℝ) := by
    have hlog_eq : ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) =
        Real.log (∏ p ∈ P, ((p : ℝ) ^ (n / p))) := by
      rw [Real.log_prod (fun p hp => (pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _).ne')]
      refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (n / p)).symm
    rw [hlog_eq]
    refine Real.log_le_log hprod_pos ?_
    simpa only [Nat.cast_prod, Nat.cast_pow] using hprod_le
  have htheta_eq : ∑ p ∈ P, Real.log (p : ℝ) = Chebyshev.theta (n : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨⟨hp.pos, hpn⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨⟨hp.two_le, hpn⟩, hp⟩
  have htheta_le : ∑ p ∈ P, Real.log (p : ℝ) ≤ 2 * Real.log 2 * (n : ℝ) := by
    rw [htheta_eq]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← h4]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hmul_sum : (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ)) + ∑ p ∈ P, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hdiv_le : (n : ℝ) / (p : ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp_pos]
      have hnat : n ≤ (n / p + 1) * p := by
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.mod_lt n hpp.pos
        nlinarith
      exact_mod_cast hnat
    calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
        = ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_le hlog_nn
      _ = ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcomb : (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤
      ((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 + 2 * Real.log 2 * (n : ℝ) := by
    linarith [hsum_floor, log_factorial_le hn, htheta_le, hmul_sum]
  have hdiv := div_le_div_of_nonneg_right hcomb hn_pos.le
  rw [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  calc ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)
      ≤ (((n : ℝ) + 1) * Real.log (n : ℝ) - (n : ℝ) + 1 + 2 * Real.log 2 * (n : ℝ)) / (n : ℝ) := hdiv
    _ = Real.log (n : ℝ) + (2 * Real.log 2 - 1) + (Real.log (n : ℝ) + 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring

/-- Exact list of primes in `[2, 16]`. -/
private lemma primes_Icc_2_16 :
    (Finset.Icc 2 16).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide

/-- Helper: `log 16 = 4 * log 2`. -/
private lemma log_sixteen : Real.log (16 : ℝ) = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num

/-- Explicit lower bound for `M(16) / log 16` using only rational powers of `2`. -/
private lemma sum_prime_log_div_16_ge :
    (11507 : ℝ) / 20020 ≤
      (∑ p ∈ (Finset.Icc 2 16).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log 16 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog16_pos : 0 < Real.log 16 := by rw [log_sixteen]; positivity
  have h3 : (3 : ℝ) / 2 * Real.log 2 ≤ Real.log 3 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 2 := by norm_num
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  have h5 : 2 * Real.log 2 ≤ Real.log 5 := by
    have hpow : (2 : ℝ) ^ 2 ≤ (5 : ℝ) := by norm_num
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    push_cast at hl; linarith
  have h7 : (5 : ℝ) / 2 * Real.log 2 ≤ Real.log 7 := by
    have hpow : (2 : ℝ) ^ 5 ≤ (7 : ℝ) ^ 2 := by norm_num
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  have h11 : 3 * Real.log 2 ≤ Real.log 11 := by
    have hpow : (2 : ℝ) ^ 3 ≤ (11 : ℝ) := by norm_num
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl
    push_cast at hl; linarith
  have h13 : (7 : ℝ) / 2 * Real.log 2 ≤ Real.log 13 := by
    have hpow : (2 : ℝ) ^ 7 ≤ (13 : ℝ) ^ 2 := by norm_num
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl; linarith
  rw [primes_Icc_2_16, le_div_iff₀ hlog16_pos, log_sixteen]
  have hsum16 : ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), Real.log (p : ℝ) / (p : ℝ) =
      Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
        Real.log 11 / 11 + Real.log 13 / 13 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  rw [hsum16]
  linarith

/-- Core Mertens tail bound for `z ≥ 16`:
`∑_{16 < p ≤ z} 1 / p ≤ log (log z) - log (log 16) + 1 - M(16)/log 16 + C₁/log 16`,
where `C₁ = (2 log 2 - 1) + (4 log 2 + 1) / 16`. -/
private lemma sum_prime_inv_Ioc_16_le {z : ℕ} (hz : 16 ≤ z) :
    ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16) + 1 -
        (∑ p ∈ (Finset.Icc 2 16).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log 16 +
        ((2 * Real.log 2 - 1) + (4 * Real.log 2 + 1) / 16) / Real.log 16 := by
  set M16 := ∑ p ∈ (Finset.Icc 2 16).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  set C1 := (2 * Real.log 2 - 1) + (4 * Real.log 2 + 1) / 16
  let a : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, a k
  have hS_eq : ∀ n : ℕ, S n = ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    intro n
    simp only [S, a, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨⟨hp.two_le, hpn⟩, hp⟩
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨⟨hp.one_le, hpn⟩, hp⟩
  have hS_le : ∀ n : ℕ, 16 ≤ n → S n ≤ Real.log (n : ℝ) + C1 := by
    intro n hn
    rw [hS_eq n]
    have h1 := sum_prime_log_div_le (le_trans (by norm_num : 1 ≤ 16) hn)
    have h2 := log_add_one_div_antitone (by norm_num : 1 ≤ 16) hn
    have h16 : (Real.log ((16 : ℕ) : ℝ) + 1) / ((16 : ℕ) : ℝ) = (4 * Real.log 2 + 1) / 16 := by
      push_cast; rw [log_sixteen]
    rw [h16] at h2
    dsimp only [C1]
    linarith
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  let f' : ℝ → ℝ := fun t => -(t * (Real.log t) ^ 2)⁻¹
  have hf : ∀ t ∈ Set.Icc ((16 : ℕ) : ℝ) (z : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by push_cast at ht; linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := (Real.hasDerivAt_log ht0).inv hlog0
    convert hd using 1
    dsimp only [f']
    field_simp [ht0, hlog0]
  have hf' : ContinuousOn f' (Set.Icc ((16 : ℕ) : ℝ) (z : ℝ)) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by push_cast at ht; linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have habel := abel_summation_real hz a hf hf'
  have hLHS : ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Finset.Ioc 16 z, a n * f (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      simp only [a, f, hp, ↓reduceIte]
      field_simp [hlog0]
    · simp [a, hp]
  rw [hLHS, habel]
  have h16z : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  have hSz : S z * f (z : ℝ) ≤ 1 + C1 / Real.log (z : ℝ) := by
    have h := hS_le z hz
    dsimp only [f]
    calc S z * (Real.log (z : ℝ))⁻¹
        ≤ (Real.log (z : ℝ) + C1) * (Real.log (z : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hlogz_pos.le)
      _ = 1 + C1 / Real.log (z : ℝ) := by field_simp [hlogz_pos.ne']
  -- Bound the integral `- ∫_{16}^z S ⌊t⌋₊ * (-(t * log^2 t)⁻¹) dt`.
  have hInt_neg : -(∫ t in ((16 : ℕ) : ℝ)..(z : ℝ), S ⌊t⌋₊ * f' t) =
      ∫ t in (16 : ℝ)..(z : ℝ), S ⌊t⌋₊ / (t * (Real.log t) ^ 2) := by
    push_cast
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [f']
    ring
  have hint_S : IntervalIntegrable (fun t => S ⌊t⌋₊ / (t * (Real.log t) ^ 2)) volume 16 (z : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h16z]
    let c : ℕ → ℝ := fun k => if k = 0 then 0 else a k
    have hSc : ∀ t : ℝ, S ⌊t⌋₊ / (t * (Real.log t) ^ 2) =
        (t * (Real.log t) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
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
    refine integrableOn_mul_sum_Icc c (by norm_num : (0 : ℝ) ≤ 16) ?_
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  let g1 : ℝ → ℝ := fun t => (t * Real.log t)⁻¹
  let g2 : ℝ → ℝ := fun t => (t * (Real.log t) ^ 2)⁻¹
  have hint_g1 : IntervalIntegrable g1 volume 16 (z : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h16z fun t ht => ?_
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hden : t * Real.log t ≠ 0 := mul_ne_zero ht0 (Real.log_pos ht1).ne'
    dsimp only [g1]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hint_g2 : IntervalIntegrable g2 volume 16 (z : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc h16z fun t ht => ?_
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hden : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
    dsimp only [g2]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hInt_g1 : ∫ t in (16 : ℝ)..(z : ℝ), g1 t =
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.log (Real.log t)) (fun t ht => ?_) hint_g1
    rw [Set.uIcc_of_le h16z] at ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := (Real.hasDerivAt_log ht0).log hlog0
    convert hd using 1
    dsimp only [g1]
    field_simp [ht0, hlog0]
  have hInt_g2 : ∫ t in (16 : ℝ)..(z : ℝ), g2 t =
      1 / Real.log 16 - 1 / Real.log (z : ℝ) := by
    have hftc : ∫ t in (16 : ℝ)..(z : ℝ), g2 t =
        (-(Real.log (z : ℝ))⁻¹) - (-(Real.log 16)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => -(Real.log t)⁻¹) (fun t ht => ?_) hint_g2
      rw [Set.uIcc_of_le h16z] at ht
      have ht1 : (1 : ℝ) < t := by linarith [ht.1]
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hd := ((Real.hasDerivAt_log ht0).inv hlog0).neg
      convert hd using 1
      dsimp only [g2]
      field_simp [ht0, hlog0]
    rw [hftc, one_div, one_div]
    ring
  have hInt_le : ∫ t in (16 : ℝ)..(z : ℝ), S ⌊t⌋₊ / (t * (Real.log t) ^ 2) ≤
      (Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16)) +
        C1 * (1 / Real.log 16 - 1 / Real.log (z : ℝ)) := by
    have hmono : ∫ t in (16 : ℝ)..(z : ℝ), S ⌊t⌋₊ / (t * (Real.log t) ^ 2) ≤
        ∫ t in (16 : ℝ)..(z : ℝ), (g1 t + C1 * g2 t) := by
      refine intervalIntegral.integral_mono_on h16z hint_S (hint_g1.add (hint_g2.const_mul C1))
        fun t ht => ?_
      have ht1 : (1 : ℝ) < t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
      have hfl16 : 16 ≤ ⌊t⌋₊ := Nat.le_floor ht.1
      have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
      have hSt : S ⌊t⌋₊ ≤ Real.log t + C1 := by
        linarith [hS_le ⌊t⌋₊ hfl16, Real.log_le_log hfl_pos (Nat.floor_le ht0.le)]
      have hden_pos : 0 < t * (Real.log t) ^ 2 := by positivity
      calc S ⌊t⌋₊ / (t * (Real.log t) ^ 2)
          ≤ (Real.log t + C1) / (t * (Real.log t) ^ 2) :=
            div_le_div_of_nonneg_right hSt hden_pos.le
        _ = g1 t + C1 * g2 t := by
            dsimp only [g1, g2]
            field_simp [ht0.ne', hlogt_pos.ne']
    rw [intervalIntegral.integral_add hint_g1 (hint_g2.const_mul C1),
      intervalIntegral.integral_const_mul, hInt_g1, hInt_g2] at hmono
    exact hmono
  have hS16 : S 16 * f ((16 : ℕ) : ℝ) = M16 / Real.log 16 := by
    rw [hS_eq 16]; dsimp only [M16, f]; push_cast; rw [div_eq_mul_inv]
  have hgoal : S z * f (z : ℝ) - S 16 * f ((16 : ℕ) : ℝ) -
      ∫ t in ((16 : ℕ) : ℝ)..(z : ℝ), S ⌊t⌋₊ * f' t =
      S z * f (z : ℝ) - M16 / Real.log 16 +
        ∫ t in (16 : ℝ)..(z : ℝ), S ⌊t⌋₊ / (t * (Real.log t) ^ 2) := by
    rw [hS16]; linarith [hInt_neg]
  rw [hgoal]
  have hcancel : (1 + C1 / Real.log (z : ℝ)) - M16 / Real.log 16 +
      ((Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16)) +
        C1 * (1 / Real.log 16 - 1 / Real.log (z : ℝ))) =
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16) + 1 - M16 / Real.log 16 +
        C1 / Real.log 16 := by ring
  linarith [hSz, hInt_le, hcancel]

/-- Elementary Mertens' second-theorem upper bound: for all `z ≥ 2`,
`∑_{p ≤ z} 1 / p ≤ log (log z) + 2`. -/
theorem sum_prime_inv_le {z : ℕ} (hz : 2 ≤ z) :
    ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (z : ℝ)) + 2 := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hS16_val : ∑ p ∈ (Finset.Icc 2 16).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = 40361 / 30030 := by
    rw [primes_Icc_2_16]
    norm_num
  by_cases hz16 : z ≤ 16
  · have hsub : (Finset.Icc 2 z).filter Nat.Prime ⊆ (Finset.Icc 2 16).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hz16)
    have hsum_le : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 40361 / 30030 := by
      rw [← hS16_val]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hlogz_ge : Real.log 2 ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hz)
    have hll_ge : Real.log (Real.log 2) ≤ Real.log (Real.log (z : ℝ)) :=
      Real.log_le_log hlog2_pos hlogz_ge
    -- `-log(log 2) = log(1 / log 2) ≤ 1 / log 2 - 1`.
    have hll2 : -(Real.log 2)⁻¹ + 1 ≤ Real.log (Real.log 2) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hlog2_pos)
      rw [Real.log_inv] at h
      linarith
    have hinv_le : (Real.log 2)⁻¹ ≤ (0.6931471803 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hlog2_gt.le
    linarith
  · push Not at hz16
    have hz16' : 16 ≤ z := le_of_lt hz16
    have hsplit : (Finset.Icc 2 z).filter Nat.Prime =
        (Finset.Icc 2 16).filter Nat.Prime ∪ (Finset.Ioc 16 z).filter Nat.Prime := by
      ext p
      by_cases hp : p.Prime
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, hp,
          and_true]
        omega
      · simp [hp]
    have hdisj : Disjoint ((Finset.Icc 2 16).filter Nat.Prime)
        ((Finset.Ioc 16 z).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj, hS16_val]
    have htail := sum_prime_inv_Ioc_16_le hz16'
    have hM16 := sum_prime_log_div_16_ge
    have hll16_nn : 0 ≤ Real.log (Real.log 16) := by
      rw [log_sixteen]
      exact Real.log_nonneg (by linarith)
    have hC1_div : ((2 * Real.log 2 - 1) + (4 * Real.log 2 + 1) / 16) / Real.log 16 =
        9 / 16 - 15 / (64 * Real.log 2) := by
      rw [log_sixteen]
      have hne : Real.log 2 ≠ 0 := by linarith
      field_simp [hne]; ring
    have hfrac_gt : 15 / (64 * (0.6931471808 : ℝ)) ≤ 15 / (64 * Real.log 2) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    rw [hC1_div] at htail
    linarith

/-- Elementary Mertens' third-theorem upper bound: for all `z ≥ 1`,
`∏_{p ≤ z} (1 - 1 / p)⁻¹ ≤ 4 * log (2 * z)`. -/
theorem prod_one_sub_prime_inv_inv_le {z : ℕ} (hz : 1 ≤ z) :
    ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      4 * Real.log (2 * (z : ℝ)) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hP16_val : ∏ p ∈ (Finset.Icc 2 16).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
      1001 / 192 := by
    rw [primes_Icc_2_16]
    norm_num
  rcases eq_or_lt_of_le hz with rfl | hz2
  · have hempty : (Finset.Icc 2 1).filter Nat.Prime = ∅ := by decide
    rw [hempty, Finset.prod_empty]
    push_cast; rw [mul_one]
    linarith
  · have hz2' : 2 ≤ z := hz2
    by_cases hz16 : z ≤ 16
    · have hsub : (Finset.Icc 2 z).filter Nat.Prime ⊆ (Finset.Icc 2 16).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hz16)
      have hprod_le : ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
          1001 / 192 := by
        rw [← hP16_val, ← Finset.prod_sdiff hsub]
        have hfac_ge_one : ∀ p ∈ (Finset.Icc 2 16).filter Nat.Prime,
            1 ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          intro p hp
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
            linarith
          rw [one_le_inv₀ hpos]
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith
        have h1 : 1 ≤ ∏ p ∈ (Finset.Icc 2 16).filter Nat.Prime \ (Finset.Icc 2 z).filter Nat.Prime,
            (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          have hge : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹) →
              1 ≤ ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
            intro s
            induction s using Finset.induction with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro h
              rw [Finset.prod_insert ha]
              exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
                (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
          exact hge _ fun p hp => hfac_ge_one p (Finset.mem_sdiff.mp hp).1
        have h2 : 0 ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          Finset.prod_nonneg fun p hp => le_trans zero_le_one (hfac_ge_one p (hsub hp))
        exact le_mul_of_one_le_left h2 h1
      have hlog4_le : 2 * Real.log 2 ≤ Real.log (2 * (z : ℝ)) := by
        have h4 : (4 : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast (show 4 ≤ 2 * z by omega)
        have h := Real.log_le_log (by norm_num) h4
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
        push_cast at h; exact h
      linarith
    · push Not at hz16
      have hz16' : 16 ≤ z := le_of_lt hz16
      have hsplit : (Finset.Icc 2 z).filter Nat.Prime =
          (Finset.Icc 2 16).filter Nat.Prime ∪ (Finset.Ioc 16 z).filter Nat.Prime := by
        ext p
        by_cases hp : p.Prime
        · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, hp,
            and_true]
          omega
        · simp [hp]
      have hdisj : Disjoint ((Finset.Icc 2 16).filter Nat.Prime)
          ((Finset.Ioc 16 z).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
        omega
      rw [hsplit, Finset.prod_union hdisj, hP16_val]
      -- Bound `∏_{16 < p ≤ z} (1 - 1/p)⁻¹ = exp (∑_{16 < p ≤ z} -log(1 - 1/p))`.
      have htail_pos : ∀ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
          0 < 1 - (1 : ℝ) / (p : ℝ) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      have hprod_eq_exp : ∏ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
          Real.exp (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Real.exp_neg, Real.exp_log (htail_pos p hp)]
      rw [hprod_eq_exp]
      -- Split `-log(1 - 1/p) ≤ 1/p + (1/2) / (p * (p - 1))`.
      have hsum_neg_log : ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ)) ≤
          (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1 / 32 := by
        have hpt : ∀ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
            -Real.log (1 - (1 : ℝ) / (p : ℝ)) ≤
              (1 : ℝ) / (p : ℝ) + (1 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have hu0 : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
          have hu1 : (1 : ℝ) / (p : ℝ) < 1 := by
            have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
            linarith
          have h := neg_log_one_sub_le hu0 hu1
          have hsimp : ((1 : ℝ) / (p : ℝ)) ^ 2 / (2 * (1 - (1 : ℝ) / (p : ℝ))) =
              (1 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]
          linarith
        calc ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ))
            ≤ ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
                ((1 : ℝ) / (p : ℝ) + (1 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
              Finset.sum_le_sum hpt
          _ = (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
                (1 / 2 : ℝ) * ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
                  1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
                (1 / 2 : ℝ) * ∑ n ∈ Finset.Ioc 16 z, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
              have hsub_sum : ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
                    1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
                  ∑ n ∈ Finset.Ioc 16 z, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
                have hn16 : (16 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
                have : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
                positivity
              linarith
          _ ≤ (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1 / 32 := by
              have htel := sum_Ioc_inv_mul_pred_le (by norm_num : 1 ≤ 16) hz16'
              push_cast at htel
              linarith
      have htail := sum_prime_inv_Ioc_16_le hz16'
      have hM16 := sum_prime_log_div_16_ge
      have hC1_div : ((2 * Real.log 2 - 1) + (4 * Real.log 2 + 1) / 16) / Real.log 16 =
          9 / 16 - 15 / (64 * Real.log 2) := by
        rw [log_sixteen]
        have hne : Real.log 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hC1_div] at htail
      have hfrac_gt : 15 / (64 * (0.6931471808 : ℝ)) ≤ 15 / (64 * Real.log 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      -- Show the constant part of the exponent is `≤ Real.log 2`, so its `exp` is `≤ 2`!
      have hexp_arg : ∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16) + Real.log 2 := by
        linarith
      have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
      have hlog16_pos : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
      have hexp_le : Real.exp (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
            -Real.log (1 - (1 : ℝ) / (p : ℝ))) ≤
          2 * Real.log (z : ℝ) / Real.log 16 := by
        calc Real.exp (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime, -Real.log (1 - (1 : ℝ) / (p : ℝ)))
            ≤ Real.exp (Real.log (Real.log (z : ℝ)) - Real.log (Real.log 16) + Real.log 2) :=
              Real.exp_le_exp.mpr hexp_arg
          _ = Real.exp (Real.log (Real.log (z : ℝ))) / Real.exp (Real.log (Real.log 16)) *
                Real.exp (Real.log 2) := by
              rw [Real.exp_add, Real.exp_sub]
          _ = 2 * Real.log (z : ℝ) / Real.log 16 := by
              rw [Real.exp_log hlogz_pos, Real.exp_log hlog16_pos, Real.exp_log (by norm_num)]
              ring
      have hcoeff : (1001 / 192 : ℝ) * (2 / Real.log 16) ≤ 4 := by
        rw [log_sixteen]
        have hpos : 0 < 4 * Real.log 2 := by linarith
        rw [show (1001 / 192 : ℝ) * (2 / (4 * Real.log 2)) = 1001 / (384 * Real.log 2) by ring]
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hlog_mono : Real.log (z : ℝ) ≤ Real.log (2 * (z : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
          (by exact_mod_cast (show z ≤ 2 * z by omega))
      calc (1001 / 192 : ℝ) * Real.exp (∑ p ∈ (Finset.Ioc 16 z).filter Nat.Prime,
              -Real.log (1 - (1 : ℝ) / (p : ℝ)))
          ≤ (1001 / 192 : ℝ) * (2 * Real.log (z : ℝ) / Real.log 16) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = ((1001 / 192 : ℝ) * (2 / Real.log 16)) * Real.log (z : ℝ) := by ring
        _ ≤ 4 * Real.log (z : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlogz_pos.le
        _ ≤ 4 * Real.log (2 * (z : ℝ)) := by linarith

/-- Equivalence between `isSmooth z a` and `a ∈ Nat.factoredNumbers (Finset.Icc 2 z)`. -/
lemma isSmooth_iff_mem_factoredNumbers {z a : ℕ} :
    isSmooth z a ↔ a ∈ Nat.factoredNumbers (Finset.Icc 2 z) := by
  rw [Nat.mem_factoredNumbers']
  constructor
  · rintro ⟨_, hall⟩ p hp hpa
    exact Finset.mem_Icc.mpr ⟨hp.two_le, hall p hp hpa⟩
  · intro hall
    have ha0 : a ≠ 0 := by
      intro h0
      obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (z + 1)
      have hmem := hall p hp (h0.symm ▸ dvd_zero p)
      have hle := (Finset.mem_Icc.mp hmem).2
      omega
    exact ⟨Nat.pos_of_ne_zero ha0, fun p hp hpa => (Finset.mem_Icc.mp (hall p hp hpa)).2⟩

/-- General finite Euler-product upper bound for `z`-smooth sums:
for every `σ > 0`, `z`, and `X`:
`∑_{1 ≤ a ≤ X, P^+(a) ≤ z} a^(-σ) ≤ ∏_{p ≤ z} (1 - p^(-σ))⁻¹`. -/
theorem sum_smooth_rpow_le_euler_general {σ : ℝ} (hσ : 0 < σ) (z X : ℕ) :
    ∑ a ∈ (Finset.Icc 1 X).filter (isSmooth z), (a : ℝ) ^ (-σ) ≤
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-σ)
      map_one' := by simp
      map_mul' := fun m n => by
        push_cast
        exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n) }
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hσ)
  obtain ⟨hsumm_norm, hhasSum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hnorm (Finset.Icc 2 z)
  have hsumm : Summable (fun m : Nat.factoredNumbers (Finset.Icc 2 z) => f m) :=
    hsumm_norm.of_norm
  let F := (Finset.Icc 1 X).filter (isSmooth z)
  let emb : {a // a ∈ F} ↪ Nat.factoredNumbers (Finset.Icc 2 z) :=
    ⟨fun x => ⟨x.1, isSmooth_iff_mem_factoredNumbers.mp (Finset.mem_filter.mp x.2).2⟩,
      fun x y h => by
        cases x
        cases y
        simp only [Subtype.mk.injEq] at h ⊢
        exact h⟩
  let Fsub : Finset (Nat.factoredNumbers (Finset.Icc 2 z)) := F.attach.map emb
  have hsum_eq : ∑ a ∈ F, (a : ℝ) ^ (-σ) = ∑ m ∈ Fsub, f m := by
    rw [Finset.sum_map]
    conv_lhs => rw [← Finset.sum_attach F (fun a => (a : ℝ) ^ (-σ))]
    rfl
  rw [hsum_eq]
  change ∑ m ∈ Fsub, f m ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - f p)⁻¹
  rw [← hhasSum.tsum_eq]
  exact hsumm.sum_le_tsum Fsub fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m.1) _

/-- Smooth-reciprocal Euler product upper bound: for all `z` and `X`,
`∑_{1 ≤ a ≤ X, P^+(a) ≤ z} 1 / a ≤ ∏_{p ≤ z} (1 - 1 / p)⁻¹`. -/
theorem sum_smooth_inv_le (z X : ℕ) :
    ∑ a ∈ (Finset.Icc 1 X).filter (isSmooth z), (1 : ℝ) / (a : ℝ) ≤
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have h := sum_smooth_rpow_le_euler_general zero_lt_one z X
  have hL : ∑ a ∈ (Finset.Icc 1 X).filter (isSmooth z), (1 : ℝ) / (a : ℝ) =
      ∑ a ∈ (Finset.Icc 1 X).filter (isSmooth z), (a : ℝ) ^ (-(1 : ℝ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.rpow_neg_one, one_div]
  have hR : ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ =
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_neg_one, one_div]
  rw [hL, hR]
  exact h

end MertensAndSmooth

/-! ### Section 3: Rankin Smooth-Number Tail -/

section RankinTail

/-- Helper: `Real.log 3 > 1.089` (and in particular `Real.log 3 > 1`). -/
private lemma log_three_gt : (1.089 : ℝ) < Real.log 3 := by
  have hpow : (2 : ℝ) ^ 11 ≤ (3 : ℝ) ^ 7 := by norm_num
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have h2 := Real.log_two_gt_d9
  linarith

/-- Helper: for `x > 0`, `(1 - exp (-x))⁻¹ ≤ 1 + 1 / x`. -/
private lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have hexp_le : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hlb : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have h1 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
      have hne : 1 + x ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have hlb_pos : 0 < x / (1 + x) := div_pos hx (by linarith)
  calc (1 - Real.exp (-x))⁻¹
      ≤ (x / (1 + x))⁻¹ := inv_anti₀ hlb_pos hlb
    _ = 1 + 1 / x := by
        have hne : 1 + x ≠ 0 := by linarith
        field_simp [hx.ne', hne]
        ring

/-- Tilted Euler-product upper bound for Rankin's trick: for `z ≥ 3` and `η = 1 / log z`,
`∏_{p ≤ z} (1 - p^{-(1 - η)})⁻¹ ≤ 10000 * (log (2 * z)) ^ 3`. -/
theorem prod_one_sub_prime_rpow_inv_le {z : ℕ} (hz : 3 ≤ z) :
    let η : ℝ := 1 / Real.log (z : ℝ)
    ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤
      10000 * (Real.log (2 * (z : ℝ))) ^ 3 := by
  intro η
  have hlog3 : (1.089 : ℝ) < Real.log 3 := log_three_gt
  have hlogz_ge : Real.log 3 ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hz)
  have hlogz_gt : (1.089 : ℝ) < Real.log (z : ℝ) := lt_of_lt_of_le hlog3 hlogz_ge
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hη_pos : 0 < η := one_div_pos.mpr hlogz_pos
  have hη_le : η ≤ 1 / (1.089 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hlogz_gt.le
  have h1mη_ge : 1 - 1 / (1.089 : ℝ) ≤ 1 - η := by linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  -- Split primes in `[2, z]` into `{2, 3}` and `(4, z]`.
  have hsplit : (Finset.Icc 2 z).filter Nat.Prime =
      ({2, 3} : Finset ℕ) ∪ (Finset.Ioc 4 z).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp2, hpz⟩, hpp⟩
      by_cases hp4 : p ≤ 4
      · interval_cases p
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact absurd hpp (by decide)
      · exact Or.inr ⟨⟨by omega, hpz⟩, hpp⟩
    · rintro ((rfl | rfl) | ⟨⟨hp4, hpz⟩, hpp⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_three⟩
      · exact ⟨⟨by omega, hpz⟩, hpp⟩
  have hdisj : Disjoint ({2, 3} : Finset ℕ) ((Finset.Ioc 4 z).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp2
    rcases hp1 with rfl | rfl <;> omega
  rw [hsplit, Finset.prod_union hdisj]
  -- Bound the `p = 2` and `p = 3` factors.
  have h2_le : (1 - (2 : ℝ) ^ (-(1 - η)))⁻¹ ≤ 19 := by
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow : (2 : ℝ) ^ (-(1 - η)) = Real.exp (-((1 - η) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hpow]
    have hx_ge : (1 - 1 / (1.089 : ℝ)) * (0.693 : ℝ) ≤ (1 - η) * Real.log 2 :=
      mul_le_mul h1mη_ge hlog2_gt.le (by norm_num) h1mη_pos.le
    have hx_pos : 0 < (1 - η) * Real.log 2 := by linarith
    refine (inv_one_sub_exp_neg_le hx_pos).trans ?_
    have hinv : 1 / ((1 - η) * Real.log 2) ≤ 1 / ((1 - 1 / (1.089 : ℝ)) * (0.693 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) hx_ge
    linarith
  have h3_le : (1 - (3 : ℝ) ^ (-(1 - η)))⁻¹ ≤ 13 := by
    have hpow : (3 : ℝ) ^ (-(1 - η)) = Real.exp (-((1 - η) * Real.log 3)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      ring_nf
    rw [hpow]
    have hx_ge : (1 - 1 / (1.089 : ℝ)) * (1.089 : ℝ) ≤ (1 - η) * Real.log 3 :=
      mul_le_mul h1mη_ge hlog3.le (by norm_num) h1mη_pos.le
    have hx_pos : 0 < (1 - η) * Real.log 3 := by linarith
    refine (inv_one_sub_exp_neg_le hx_pos).trans ?_
    have hinv : 1 / ((1 - η) * Real.log 3) ≤ 1 / ((1 - 1 / (1.089 : ℝ)) * (1.089 : ℝ)) :=
      one_div_le_one_div_of_le (by norm_num) hx_ge
    linarith
  have h23_le : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤ 19 * 13 := by
    rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    have h2_pos : 0 ≤ (1 - (2 : ℝ) ^ (-(1 - η)))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
    have h3_pos : 0 ≤ (1 - (3 : ℝ) ^ (-(1 - η)))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
    exact mul_le_mul h2_le h3_le h3_pos (by norm_num)
  -- Bound the tail product over primes `5 ≤ p ≤ z`.
  let P5 := (Finset.Ioc 4 z).filter Nat.Prime
  have hp_u_le : ∀ p ∈ P5, (p : ℝ) ^ (-(1 - η)) ≤ (11 / 4 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hsplit_pow : (p : ℝ) ^ (-(1 - η)) = (p : ℝ) ^ η / (p : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
      congr 1; ring
    rw [hsplit_pow]
    gcongr
    rw [Real.rpow_def_of_pos hp_pos]
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp_mem.2)
    have hmul_le : Real.log (p : ℝ) * η ≤ 1 := by
      dsimp only [η]
      rw [mul_one_div, div_le_one hlogz_pos]
      exact hlogp_le
    calc Real.exp (Real.log (p : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr hmul_le
      _ ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
  have hp_pos_fac : ∀ p ∈ P5, 0 < 1 - (p : ℝ) ^ (-(1 - η)) := by
    intro p hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact_mod_cast (show 5 ≤ p by omega)
    have hu := hp_u_le p hp
    have hlt : (11 / 4 : ℝ) / (p : ℝ) ≤ 11 / 20 := by
      calc (11 / 4 : ℝ) / (p : ℝ) ≤ (11 / 4 : ℝ) / 5 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
        _ = 11 / 20 := by norm_num
    linarith
  have htail_eq_exp : ∏ p ∈ P5, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ =
      Real.exp (∑ p ∈ P5, -Real.log (1 - (p : ℝ) ^ (-(1 - η)))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Real.exp_neg, Real.exp_log (hp_pos_fac p hp)]
  -- For `p ≥ 5`: `-log(1 - u) ≤ 3 / p + (21 / 2) / (p * (p - 1))` (actually `≤ 3/p + 8.41 / (p*(p-1))`).
  have hsum_P5 : ∑ p ∈ P5, -Real.log (1 - (p : ℝ) ^ (-(1 - η))) ≤
      3 * (∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ))) + 4 * Real.log 2 := by
    have hpt : ∀ p ∈ P5, -Real.log (1 - (p : ℝ) ^ (-(1 - η))) ≤
        3 * (-Real.log (1 - (1 : ℝ) / (p : ℝ))) + (17 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact_mod_cast (show 5 ≤ p by omega)
      set u := (p : ℝ) ^ (-(1 - η))
      have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
      have hu_le : u ≤ (11 / 4 : ℝ) / (p : ℝ) := hp_u_le p hp
      have hu_le_const : u ≤ 11 / 20 := by
        refine hu_le.trans ?_
        calc (11 / 4 : ℝ) / (p : ℝ) ≤ (11 / 4 : ℝ) / 5 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
          _ = 11 / 20 := by norm_num
      have hnl := neg_log_one_sub_le hu0 (by linarith : u < 1)
      -- Compare `u ≤ 3 / p ≤ 3 * (-log (1 - 1/p))`.
      have h1p_le : (1 : ℝ) / (p : ℝ) ≤ -Real.log (1 - (1 : ℝ) / (p : ℝ)) := by
        have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 5 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
          linarith
        have h := Real.log_le_sub_one_of_pos hpos
        linarith
      have hu_le_3 : u ≤ 3 * (-Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
        have h1 : (11 / 4 : ℝ) / (p : ℝ) ≤ 3 * ((1 : ℝ) / (p : ℝ)) := by
          have : (0 : ℝ) < (p : ℝ) := by linarith
          rw [show 3 * ((1 : ℝ) / (p : ℝ)) = 3 / (p : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) this.le
        linarith
      -- Bound `u ^ 2 / (2 * (1 - u)) ≤ (17 / 2) / (p * (p - 1))`.
      have hu2_le : u ^ 2 / (2 * (1 - u)) ≤ (17 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        have hden : (9 / 10 : ℝ) ≤ 2 * (1 - u) := by linarith
        have hsq : u ^ 2 ≤ ((11 / 4 : ℝ) / (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hu0 hu_le 2
        have hp2_le : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 := by nlinarith
        have hpp_pos : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
        calc u ^ 2 / (2 * (1 - u))
            ≤ ((11 / 4 : ℝ) / (p : ℝ)) ^ 2 / (9 / 10 : ℝ) :=
              div_le_div₀ (by positivity) hsq (by norm_num) hden
          _ = (1210 / 144 : ℝ) * (1 / (p : ℝ) ^ 2) := by ring
          _ ≤ (17 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              have h1 : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
                one_div_le_one_div_of_le hpp_pos hp2_le
              have h2 : (1210 / 144 : ℝ) ≤ 17 / 2 := by norm_num
              have hnn : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
              nlinarith
      linarith
    calc ∑ p ∈ P5, -Real.log (1 - (p : ℝ) ^ (-(1 - η)))
        ≤ ∑ p ∈ P5, (3 * (-Real.log (1 - (1 : ℝ) / (p : ℝ))) +
            (17 / 2 : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          Finset.sum_le_sum hpt
      _ = 3 * (∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ))) +
            (17 / 2 : ℝ) * ∑ p ∈ P5, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * (∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ))) + 4 * Real.log 2 := by
          have hsum_inv : ∑ p ∈ P5, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4 := by
            by_cases hz4 : 4 ≤ z
            · calc ∑ p ∈ P5, 1 / ((p : ℝ) * ((p : ℝ) - 1))
                  ≤ ∑ n ∈ Finset.Ioc 4 z, 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun n hn _ => ?_
                    have hn4 : (4 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
                    have : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
                    positivity
                _ ≤ 1 / (4 : ℝ) := by
                    simpa using sum_Ioc_inv_mul_pred_le (by norm_num : 1 ≤ 4) hz4
            · have hempty : P5 = ∅ := by
                simp only [P5, Finset.Ioc_eq_empty_of_le (by omega : z ≤ 4), Finset.filter_empty]
              rw [hempty, Finset.sum_empty]; norm_num
          have h2 := Real.log_two_gt_d9
          linarith
  -- Compare `exp(3 * ∑_{p ∈ P5} -log(1 - 1/p)) = (∏_{p ∈ P5} (1 - 1/p)⁻¹)^3 ≤ (4/3 * log (2z))^3`.
  have hP5_prod_le : ∏ p ∈ P5, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ (4 / 3 : ℝ) * Real.log (2 * (z : ℝ)) := by
    have hfull := prod_one_sub_prime_inv_inv_le (le_trans (by norm_num : 1 ≤ 3) hz)
    rw [hsplit, Finset.prod_union hdisj] at hfull
    have h23 : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 3 := by
      rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
      norm_num
    rw [h23] at hfull
    linarith
  have hP5_prod_nn : 0 ≤ ∏ p ∈ P5, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
  have htail_le : ∏ p ∈ P5, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤
      16 * ((4 / 3 : ℝ) * Real.log (2 * (z : ℝ))) ^ 3 := by
    rw [htail_eq_exp]
    have hP5_exp : Real.exp (3 * ∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ))) =
        (∏ p ∈ P5, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 3 := by
      rw [show (3 : ℝ) * ∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ)) =
        ((3 : ℕ) : ℝ) * ∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
        linarith
      rw [Real.exp_neg, Real.exp_log hpos]
    have hexp4 : Real.exp (4 * Real.log 2) = 16 := by
      rw [show (4 : ℝ) * Real.log 2 = ((4 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    calc Real.exp (∑ p ∈ P5, -Real.log (1 - (p : ℝ) ^ (-(1 - η))))
        ≤ Real.exp (3 * (∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ))) + 4 * Real.log 2) :=
          Real.exp_le_exp.mpr hsum_P5
      _ = Real.exp (3 * ∑ p ∈ P5, -Real.log (1 - (1 : ℝ) / (p : ℝ))) * Real.exp (4 * Real.log 2) :=
          Real.exp_add _ _
      _ = 16 * (∏ p ∈ P5, (1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 3 := by
          rw [hP5_exp, hexp4]; ring
      _ ≤ 16 * ((4 / 3 : ℝ) * Real.log (2 * (z : ℝ))) ^ 3 := by
          gcongr
  have htail_nn : 0 ≤ ∏ p ∈ P5, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ :=
    Finset.prod_nonneg fun p hp => inv_nonneg.mpr (hp_pos_fac p hp).le
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  calc (∏ p ∈ ({2, 3} : Finset ℕ), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹) *
        (∏ p ∈ P5, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹)
      ≤ (19 * 13 : ℝ) * (16 * ((4 / 3 : ℝ) * Real.log (2 * (z : ℝ))) ^ 3) :=
        mul_le_mul h23_le htail_le htail_nn (by norm_num)
    _ = (19 * 13 * 16 * (64 / 27) : ℝ) * (Real.log (2 * (z : ℝ))) ^ 3 := by ring
    _ ≤ 10000 * (Real.log (2 * (z : ℝ))) ^ 3 := by
        refine mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hlog2z_nn 3)

/-- Smooth sum bounded by the tilted Euler product at `η = 1 / log z` for `z ≥ 3`. -/
theorem sum_smooth_rpow_le_euler {z : ℕ} (hz : 3 ≤ z) (M : ℕ) :
    let η : ℝ := 1 / Real.log (z : ℝ)
    ∑ a ∈ (Finset.Icc 1 M).filter (isSmooth z), (a : ℝ) ^ (-(1 - η)) ≤
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ := by
  intro η
  have hlogz : (1 : ℝ) < Real.log (z : ℝ) := by
    have h3 := log_three_gt
    have hle : Real.log 3 ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hz)
    linarith
  have h1mη_pos : 0 < 1 - η := by
    dsimp only [η]
    have : 1 / Real.log (z : ℝ) < 1 := (div_lt_one (by linarith)).mpr hlogz
    linarith
  exact sum_smooth_rpow_le_euler_general h1mη_pos z M

/-- **Rankin Smooth-Number Tail Bound**: for all `z ≥ 3`, `M : ℕ`, and `Y > 0`:
`∑_{1 ≤ a ≤ M, P^+(a) ≤ z, a > Y} 1 / a ≤ 10000 * (log (2 * z)) ^ 3 * exp (-log Y / log z)`. -/
theorem rankin_smooth_tail {z M : ℕ} (hz : 3 ≤ z) {Y : ℝ} (hY : 0 < Y) :
    ∑ a ∈ (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)), (1 : ℝ) / (a : ℝ) ≤
      10000 * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log Y) / Real.log (z : ℝ)) := by
  let η : ℝ := 1 / Real.log (z : ℝ)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by
    have h3 := log_three_gt
    have hle : Real.log 3 ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hz)
    linarith
  have hη_pos : 0 < η := one_div_pos.mpr hlogz_pos
  have hY_rpow : Y ^ (-η) = Real.exp (-(Real.log Y) / Real.log (z : ℝ)) := by
    rw [Real.rpow_def_of_pos hY]
    dsimp only [η]
    congr 1; ring
  have hpt : ∀ a ∈ (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)),
      (1 : ℝ) / (a : ℝ) ≤ Real.exp (-(Real.log Y) / Real.log (z : ℝ)) * (a : ℝ) ^ (-(1 - η)) := by
    intro a ha
    have haY : Y < (a : ℝ) := (Finset.mem_filter.mp ha).2.2
    have ha_pos : (0 : ℝ) < (a : ℝ) := lt_trans hY haY
    have hsplit : (1 : ℝ) / (a : ℝ) = (a : ℝ) ^ (-η) * (a : ℝ) ^ (-(1 - η)) := by
      rw [← Real.rpow_add ha_pos]
      have : -η + -(1 - η) = (-1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one, one_div]
    rw [hsplit, ← hY_rpow]
    have ha_le : (a : ℝ) ^ (-η) ≤ Y ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hY haY.le (neg_nonpos.mpr hη_pos.le)
    exact mul_le_mul_of_nonneg_right ha_le (Real.rpow_nonneg ha_pos.le _)
  have hsub : (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)) ⊆
      (Finset.Icc 1 M).filter (isSmooth z) := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1⟩
  calc ∑ a ∈ (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)), (1 : ℝ) / (a : ℝ)
      ≤ ∑ a ∈ (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)),
          Real.exp (-(Real.log Y) / Real.log (z : ℝ)) * (a : ℝ) ^ (-(1 - η)) :=
        Finset.sum_le_sum hpt
    _ = Real.exp (-(Real.log Y) / Real.log (z : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 M).filter (fun a => isSmooth z a ∧ Y < (a : ℝ)),
            (a : ℝ) ^ (-(1 - η)) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp (-(Real.log Y) / Real.log (z : ℝ)) *
          ∑ a ∈ (Finset.Icc 1 M).filter (isSmooth z), (a : ℝ) ^ (-(1 - η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg a) _
    _ ≤ Real.exp (-(Real.log Y) / Real.log (z : ℝ)) *
          ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_smooth_rpow_le_euler hz M) (Real.exp_pos _).le
    _ ≤ Real.exp (-(Real.log Y) / Real.log (z : ℝ)) * (10000 * (Real.log (2 * (z : ℝ))) ^ 3) :=
        mul_le_mul_of_nonneg_left (prod_one_sub_prime_rpow_inv_le hz) (Real.exp_pos _).le
    _ = 10000 * (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log Y) / Real.log (z : ℝ)) := by
        ring

end RankinTail

/-! ### Section 4: Sieve Local Product `V(z)` Bounds -/

section SieveLocalProduct

/-- Sieve local product `V(z) = ∏_{p ≤ z} (1 - 1 / p)`. -/
noncomputable def sieveV (z : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))

/-- Positivity of the sieve local product: `0 < V(z)` for all `z`. -/
theorem V_z_pos (z : ℕ) : 0 < sieveV z := by
  unfold sieveV
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
  linarith

/-- Trivial upper bound `V(z) ≤ 1`. -/
theorem V_z_le_one (z : ℕ) : sieveV z ≤ 1 := by
  unfold sieveV
  have hle : ∀ s : Finset ℕ,
      (∀ p ∈ s, 0 ≤ (1 - (1 : ℝ) / (p : ℝ)) ∧ (1 - (1 : ℝ) / (p : ℝ)) ≤ 1) →
      ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha]
      have ha' := h a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, 0 ≤ (1 - (1 : ℝ) / (p : ℝ)) ∧ (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 :=
        fun p hp => h p (Finset.mem_insert_of_mem hp)
      calc (1 - (1 : ℝ) / (a : ℝ)) * ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ))
          ≤ 1 * 1 := mul_le_mul ha'.2 (ih hs')
            (Finset.prod_nonneg fun p hp => (hs' p hp).1) zero_le_one
        _ = 1 := one_mul 1
  refine hle _ fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
  have h2 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Upper bound on the reciprocal: `(V(z))⁻¹ ≤ 4 * log (2 * z)` for `z ≥ 1`. -/
theorem V_z_inv_le {z : ℕ} (hz : 1 ≤ z) :
    (sieveV z)⁻¹ ≤ 4 * Real.log (2 * (z : ℝ)) := by
  unfold sieveV
  rw [← Finset.prod_inv_distrib]
  exact prod_one_sub_prime_inv_inv_le hz

/-- Elementary upper bound `V(z) ≤ 1 / log z` for `z ≥ 2` via `∑_{n=1}^z 1/n ≤ V(z)⁻¹`. -/
theorem V_z_le_inv_log {z : ℕ} (hz : 2 ≤ z) :
    sieveV z ≤ 1 / Real.log (z : ℝ) := by
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hall_smooth : (Finset.Icc 1 z).filter (isSmooth z) = Finset.Icc 1 z := by
    rw [Finset.filter_eq_self]
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨Nat.pos_of_ne_zero (by omega), fun p _ hpn =>
      le_trans (Nat.le_of_dvd (by omega) hpn) hn.2⟩
  have hharm_eq : (harmonic z : ℝ) = ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine Finset.sum_congr rfl fun n _ => by rw [one_div]
  have hlog_le_inv : Real.log (z : ℝ) ≤ (sieveV z)⁻¹ := by
    calc Real.log (z : ℝ)
        ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
            (by exact_mod_cast Nat.le_succ z)
      _ ≤ (harmonic z : ℝ) := log_add_one_le_harmonic z
      _ = ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := hharm_eq
      _ = ∑ a ∈ (Finset.Icc 1 z).filter (isSmooth z), (1 : ℝ) / (a : ℝ) := by rw [hall_smooth]
      _ ≤ ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          sum_smooth_inv_le z z
      _ = (sieveV z)⁻¹ := by unfold sieveV; rw [Finset.prod_inv_distrib]
  have hVpos : 0 < sieveV z := V_z_pos z
  rw [one_div]
  calc sieveV z = ((sieveV z)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (Real.log (z : ℝ))⁻¹ := inv_anti₀ hlogz_pos hlog_le_inv

/-- Two-sided asymptotic bound on `V(z)`: for `z ≥ 2`,
`1 / (4 * log (2 * z)) ≤ V(z) ≤ 1 / log z`. -/
theorem V_z_asymp_bound {z : ℕ} (hz : 2 ≤ z) :
    1 / (4 * Real.log (2 * (z : ℝ))) ≤ sieveV z ∧ sieveV z ≤ 1 / Real.log (z : ℝ) := by
  refine ⟨?_, V_z_le_inv_log hz⟩
  have hVpos : 0 < sieveV z := V_z_pos z
  have hinv := V_z_inv_le (le_trans (by norm_num : 1 ≤ 2) hz)
  rw [one_div]
  calc (4 * Real.log (2 * (z : ℝ)))⁻¹
      ≤ ((sieveV z)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hVpos) hinv
    _ = sieveV z := inv_inv _

end SieveLocalProduct

end GoldbachE9
