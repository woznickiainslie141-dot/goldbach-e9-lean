import GoldbachE9.Main

/-!
# Published Corollaries of Theorem 1: Exact `1 + E_9`, Sum-of-Two-Squares `p = x² + y²`, and `1 + E_r` (`r ≥ 9`)

This module exposes crisp, standalone statements for **Corollary 1'(1)–(3)** of
`2026-12-03-grh-exact-e9-goldbach-and-chowla-engine-final-paper.md` under both general
`QRH σ₀` (`1 / 2 ≤ σ₀ < 1`) and standard Dirichlet `GRH` (`σ₀ = 1 / 2`).
-/

open scoped Topology
open Filter

namespace GoldbachE9

/-! ### Corollary 1'(1): Canonical Exact `1 + E_9` Goldbach Asymptotic and Existence -/

/-- **Corollary 1'(1a)**: Under `QRH σ₀`, both `bandCount` and pairwise-distinct
`bandDistinctCount` for canonical `k = 8` (`c_i = 2, r_sep = 8, α₀ = 1 / 500`) satisfy the
exact Hardy–Littlewood asymptotic `((log 2)^8 + o(1)) * 𝔖(N) * N / (log N)^2`. -/
theorem corollary_1_e9_asymptotic {σ₀ : ℝ} (hQRH : QRH σ₀) :
    Tendsto (fun N : ℕ =>
      (bandCount canonicalK8Config N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((Real.log 2) ^ 8)) ∧
    Tendsto (fun N : ℕ =>
      (bandDistinctCount canonicalK8Config N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((Real.log 2) ^ 8)) :=
  ⟨theorem_1_canonical_k8 hQRH, (corollary_1_part1_e9 hQRH).1⟩

/-- **Corollary 1'(1b)**: Under `QRH σ₀`, every sufficiently large even integer `N` has an exact
band-restricted `1 + E_9` representation `N = p + ℓ * r₀ * ⋯ * r₇` with 10 pairwise-distinct
primes (`p, ℓ, r₀, …, r₇`), `Squarefree (N - p)`, `ω(N - p) = Ω(N - p) = 9`, and `μ(N - p) = -1`. -/
theorem corollary_1_e9_existence {σ₀ : ℝ} (hQRH : QRH σ₀) :
    ∀ᶠ N in evenAtTop,
      ∃ p ℓ : ℕ, ∃ r : Fin 8 → ℕ,
        p.Prime ∧ p < N ∧ ℓ.Prime ∧
        (∀ i, r i ∈ canonicalK8Config.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = 9 ∧
        (N - p).primeFactorsList.length = 9 ∧
        ArithmeticFunction.moebius (N - p) = -1 :=
  (corollary_1_part1_e9 hQRH).2

/-! ### Corollary 1'(2): Exact `1 + E_9` with Sum-of-Two-Squares Prime `p = x² + y² ≡ 1 (mod 4)` -/

/-- **Corollary 1'(2)**: Under `QRH σ₀`, restricting `p ≡ 1 [MOD 4]` (hence `p = x² + y²`) halves
the asymptotic constant to `(1 / 2) * (log 2)^8` and yields exact `1 + E_9` representations with
`p = x² + y²` for every sufficiently large even `N`. -/
theorem corollary_1_e9_sum_two_squares {σ₀ : ℝ} (hQRH : QRH σ₀) :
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
        ArithmeticFunction.moebius (N - p) = -1 :=
  corollary_1_part2_e9_sum_two_squares hQRH

/-! ### Corollary 1'(3): General Exact `1 + E_r` for Every Fixed `r = k + 1 ≥ 9` -/

/-- **Corollary 1'(3a)**: Under `QRH σ₀`, for every `k ≥ 8` (`r = k + 1 ≥ 9`), every admissible
`WindowConfig k` (Config A or Config B), and every modulus `q₁ > 0`, the pairwise-distinct count
`bandDistinctCount cfg N q₁ a₀` satisfies the exact Hardy–Littlewood asymptotic `∏_i log(c_i)`
uniformly over all admissible residues `a₀ [MOD q₁]`. -/
theorem corollary_1_general_er_asymptotic {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k) {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∀ ε > 0, ∀ᶠ N : ℕ in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(bandDistinctCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε :=
  bandDistinctCount_uniform_asymptotic_of_bandCount cfg hq₁ (theorem_1_uniform hQRH hk cfg hq₁)

/-- **Corollary 1'(3b)**: Under `QRH σ₀`, for every `k ≥ 8` (`r = k + 1 ≥ 9`), every admissible
`WindowConfig k`, and every `q₁ > 0`, every sufficiently large even `N` and every admissible
`a₀ [MOD q₁]` admit pairwise-distinct exact `1 + E_{k+1}` representations with
`Squarefree (N - p)`, `ω(N - p) = Ω(N - p) = k + 1`, and `μ(N - p) = (-1)^(k + 1)`. -/
theorem corollary_1_general_er_existence {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k) {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      ∃ p ℓ : ℕ, ∃ r : Fin k → ℕ,
        p.Prime ∧ p < N ∧ p ≡ a₀ [MOD q₁] ∧ ℓ.Prime ∧
        (∀ i, r i ∈ cfg.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = k + 1 ∧
        (N - p).primeFactorsList.length = k + 1 ∧
        ArithmeticFunction.moebius (N - p) = (-1 : ℤ) ^ (k + 1) :=
  corollary_1_part3_exact_er hQRH hk cfg hq₁

/-! ### Direct Dirichlet `GRH` (`σ₀ = 1 / 2`) Specializations -/

/-- Theorem 1 (canonical `k = 8`, `1 + E_9`) stated directly under `GRH`. -/
theorem theorem_1_canonical_k8_GRH (hGRH : GRH) :
    Tendsto (fun N : ℕ =>
      (bandCount canonicalK8Config N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((Real.log 2) ^ 8)) :=
  theorem_1_canonical_k8 hGRH

/-- Corollary 1'(1) (exact `1 + E_9` asymptotic & existence) stated directly under `GRH`. -/
theorem corollary_1_e9_GRH (hGRH : GRH) :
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
        ArithmeticFunction.moebius (N - p) = -1 :=
  corollary_1_part1_e9 hGRH

/-- Corollary 1'(2) (exact `1 + E_9` with `p = x² + y² ≡ 1 [MOD 4]`) stated directly under `GRH`. -/
theorem corollary_1_e9_sum_two_squares_GRH (hGRH : GRH) :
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
        ArithmeticFunction.moebius (N - p) = -1 :=
  corollary_1_e9_sum_two_squares hGRH

/-- Corollary 1'(3) (general exact `1 + E_{k+1}` for all `k ≥ 8`) stated directly under `GRH`. -/
theorem corollary_1_general_er_GRH (hGRH : GRH)
    {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k) {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∀ᶠ N in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      ∃ p ℓ : ℕ, ∃ r : Fin k → ℕ,
        p.Prime ∧ p < N ∧ p ≡ a₀ [MOD q₁] ∧ ℓ.Prime ∧
        (∀ i, r i ∈ cfg.primeWindow N i) ∧
        N = p + ℓ * ∏ i, r i ∧
        Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i) ∧
        Squarefree (N - p) ∧
        (N - p).primeFactors.card = k + 1 ∧
        (N - p).primeFactorsList.length = k + 1 ∧
        ArithmeticFunction.moebius (N - p) = (-1 : ℤ) ^ (k + 1) :=
  corollary_1_general_er_existence hGRH hk cfg hq₁

end GoldbachE9
