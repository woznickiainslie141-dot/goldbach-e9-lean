import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Statements for Exact Band-Restricted `1 + E_r` (`r ≥ 9`) Goldbach Asymptotics under QRH

This module defines the exact mathematical objects appearing in Theorem 1 and Corollary 1':

- `QRH σ₀`: Quasi-Generalized Riemann Hypothesis for `riemannZeta` (away from the pole `s = 1`)
  and all nontrivial primitive Dirichlet `L`-functions `DirichletCharacter.LFunction χ`.
- `WindowConfig k`: admissible subexponential window configurations (A) and (B), together with
  the canonical `k = 8` (`1 + E_9`) instance `canonicalK8Config`.
- `primeWindow`, `activeProducts`, `bandPred`, `bandCount` (`R_k^{band}(N; q₁, a₀)`), and
  `bandDistinctPred` (pairwise distinct primes `p, ℓ, r₁, ..., r_k`).
- `twinPrimeConst` (`C₂`), `singularSeries` (`𝔖(N)`), `singularSeriesMod` (`𝔖(N; q₁)`),
  together with the proved positivity bounds `0 < twinPrimeConst` and
  `2 * twinPrimeConst ≤ singularSeries N`.
- `evenAtTop`: the filter of even natural numbers tending to infinity.
-/

open scoped Classical ArithmeticFunction.Moebius
open Filter Topology Finset

namespace GoldbachE9

/-- Quasi-Generalized Riemann Hypothesis `QRH(σ₀)` for `1/2 ≤ σ₀ < 1`.
The pole of `riemannZeta` at `s = 1` (modulus `q = 1`) is excluded explicitly. -/
def QRH (σ₀ : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ σ₀ ∧ σ₀ < 1 ∧
  (∀ s : ℂ, σ₀ < s.re → s ≠ 1 → riemannZeta s ≠ 0) ∧
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → χ ≠ 1 → ∀ s : ℂ, σ₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0)

/-- Standard Dirichlet GRH is `QRH (1 / 2)`. -/
abbrev GRH : Prop := QRH (1 / 2)

/-- Unified form of `QRH σ₀` for any primitive Dirichlet character (including `q = 1`). -/
lemma QRH.LFunction_ne_zero_of_isPrimitive {σ₀ : ℝ} (h : QRH σ₀)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive)
    {s : ℂ} (hs : σ₀ < s.re) (hpole : χ = 1 → s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    have hq1 : q = 1 := by
      rw [← hprim]
      exact DirichletCharacter.conductor_one
    subst hq1
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact h.2.2.1 s hs (hpole rfl)
  · exact h.2.2.2 q χ hprim hχ s hs

/-- Admissible window configuration for `k ≥ 8` prime windows.
- When `isConfigA = true`: Configuration (A), `λ_i(N) = (log N)^(α i)` with `α` strictly increasing.
- When `isConfigA = false`: Configuration (B), `λ_i(N) = r_sep^i * (log N)^(α i)` with `α` constant. -/
structure WindowConfig (k : ℕ) where
  c : Fin k → ℝ
  hc : ∀ i, 1 < c i
  α : Fin k → ℝ
  hα_pos : ∀ i, 0 < α i
  hα_lt : ∀ i, α i < ((k : ℝ) - 7) / (2 * (k : ℝ) + 3)
  r_sep : ℝ
  hr_sep : ∀ i, 1 + (8 / 3 : ℝ) * c i < r_sep
  isConfigA : Bool
  hA_mono : isConfigA = true → StrictMono α
  hB_const : isConfigA = false → ∀ i j : Fin k, α i = α j

namespace WindowConfig

/-- The `i`-th window scale `λ_i(N)`. -/
noncomputable def lam {k : ℕ} (cfg : WindowConfig k) (N : ℕ) (i : Fin k) : ℝ :=
  if cfg.isConfigA then
    (Real.log (N : ℝ)) ^ (cfg.α i)
  else
    cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ (cfg.α i)

/-- The `i`-th prime window `P_i(N) = {p prime : exp(λ_i) < p ≤ exp(c_i λ_i), p ∤ N}`. -/
noncomputable def primeWindow {k : ℕ} (cfg : WindowConfig k) (N : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (cfg.c i * cfg.lam N i)⌋₊).filter fun p =>
    p.Prime ∧ Real.exp (cfg.lam N i) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i) ∧ ¬ p ∣ N

lemma mem_primeWindow_iff {k : ℕ} (cfg : WindowConfig k) (N : ℕ) (i : Fin k) {p : ℕ} :
    p ∈ cfg.primeWindow N i ↔
      p.Prime ∧ Real.exp (cfg.lam N i) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i) ∧ ¬ p ∣ N := by
  unfold primeWindow
  simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro ⟨hp, _, hle, _⟩
  exact ⟨hp.one_le, Nat.le_floor hle⟩

/-- The set `A(N)` of active `k`-prime products `r_0 * ... * r_{k-1}` with `r_i ∈ P_i(N)`. -/
noncomputable def activeProducts {k : ℕ} (cfg : WindowConfig k) (N : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i : Fin k => cfg.primeWindow N i)).image (fun r => ∏ i : Fin k, r i)

lemma mem_activeProducts_iff {k : ℕ} (cfg : WindowConfig k) (N : ℕ) {a : ℕ} :
    a ∈ cfg.activeProducts N ↔
      ∃ r : Fin k → ℕ, (∀ i, r i ∈ cfg.primeWindow N i) ∧ (∏ i, r i) = a := by
  unfold activeProducts
  simp [Fintype.mem_piFinset]

/-- Window scale upper product `S_A(N) = ∏_i exp(c_i λ_i(N))`. -/
noncomputable def activeScaleUpper {k : ℕ} (cfg : WindowConfig k) (N : ℕ) : ℝ :=
  ∏ i : Fin k, Real.exp (cfg.c i * cfg.lam N i)

/-- The asymptotic constant `∏_i log(c_i)`. -/
noncomputable def windowConstant {k : ℕ} (cfg : WindowConfig k) : ℝ :=
  ∏ i : Fin k, Real.log (cfg.c i)

lemma windowConstant_pos {k : ℕ} (cfg : WindowConfig k) : 0 < cfg.windowConstant := by
  unfold windowConstant
  exact Finset.prod_pos fun i _ => Real.log_pos (cfg.hc i)

end WindowConfig

/-- Canonical `k = 8` (`1 + E_9`) window configuration: `c_i = 2`, `r_sep = 8`, `α₀ = 1/500`. -/
noncomputable def canonicalK8Config : WindowConfig 8 where
  c := fun _ => 2
  hc := fun _ => by norm_num
  α := fun _ => 1 / 500
  hα_pos := fun _ => by norm_num
  hα_lt := fun _ => by norm_num
  r_sep := 8
  hr_sep := fun _ => by norm_num
  isConfigA := false
  hA_mono := by intro h; cases h
  hB_const := fun _ _ _ => rfl

lemma canonicalK8Config_windowConstant :
    canonicalK8Config.windowConstant = (Real.log 2) ^ 8 := by
  unfold WindowConfig.windowConstant canonicalK8Config
  simp [Finset.prod_const]

/-- Exact band-restricted representation predicate for `N = p + ℓ * ∏ r_i` with `p ≡ a₀ [MOD q₁]`. -/
def bandPred {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ p : ℕ) : Prop :=
  p.Prime ∧ p < N ∧ p ≡ a₀ [MOD q₁] ∧
    ∃ (ℓ : ℕ) (r : Fin k → ℕ), ℓ.Prime ∧
      (∀ i, r i ∈ cfg.primeWindow N i) ∧ N - p = ℓ * ∏ i, r i

/-- Exact band-restricted representation count `R_k^{band}(N; q₁, a₀)` as a cardinality over primes `p < N`. -/
noncomputable def bandCount {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p)).card

/-- Stronger predicate requiring all `k + 2` primes `p, ℓ, r_0, ..., r_{k-1}` to be pairwise distinct. -/
def bandDistinctPred {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ p : ℕ) : Prop :=
  p.Prime ∧ p < N ∧ p ≡ a₀ [MOD q₁] ∧
    ∃ (ℓ : ℕ) (r : Fin k → ℕ), ℓ.Prime ∧
      (∀ i, r i ∈ cfg.primeWindow N i) ∧ N - p = ℓ * ∏ i, r i ∧
      Function.Injective r ∧ (∀ i, ℓ ≠ r i) ∧ p ≠ ℓ ∧ (∀ i, p ≠ r i)

/-- Pairwise-distinct exact band-restricted representation count. -/
noncomputable def bandDistinctCount {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => bandDistinctPred cfg N q₁ a₀ p)).card

/-- Local factor of the twin-prime constant `C₂`. -/
noncomputable def twinPrimeFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin-prime constant `C₂ = ∏_{p > 2} (1 - 1 / (p - 1)²)`. -/
noncomputable def twinPrimeConst : ℝ :=
  ∏' p : ℕ, twinPrimeFactor p

lemma twinPrimeFactor_pos (p : ℕ) : 0 < twinPrimeFactor p := by
  unfold twinPrimeFactor
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  · norm_num

lemma summable_twinPrimeFactor_sub_one :
    Summable (fun p : ℕ => twinPrimeFactor p - 1) := by
  have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hdom : Summable (fun p : ℕ => (4 : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2)) := h1.mul_left 4
  refine Summable.of_norm_bounded hdom (fun p => ?_)
  unfold twinPrimeFactor
  split_ifs with hp
  · have hp3_nat : 3 ≤ p := hp.2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3_nat
    have hsub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hsq : (p : ℝ) ^ 2 / 4 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hpos : (0 : ℝ) < (p : ℝ) ^ 2 / 4 := by positivity
    rw [sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / ((p : ℝ) ^ 2 / 4) := one_div_le_one_div_of_le hpos hsq
      _ = 4 * (1 / (p : ℝ) ^ 2) := by ring
  · simp [mul_nonneg, div_nonneg]

lemma twinPrimeConst_pos : 0 < twinPrimeConst := by
  unfold twinPrimeConst
  have hlog : Summable (fun p : ℕ => Real.log (twinPrimeFactor p)) := by
    have h1 := Real.summable_log_one_add_of_summable summable_twinPrimeFactor_sub_one
    simpa [add_sub_cancel] using h1
  rw [← Real.rexp_tsum_eq_tprod twinPrimeFactor_pos hlog]
  exact Real.exp_pos _

/-- Goldbach singular series `𝔖(N) = 2 C₂ ∏_{p ∣ N, p > 2} (p - 1)/(p - 2)`. -/
noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConst *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Congruence-modified singular series `𝔖(N; q₁) = 𝔖(N) ∏_{p ∣ q₁, p ∤ N} (p - 1)/(p - 2)`. -/
noncomputable def singularSeriesMod (N q₁ : ℕ) : ℝ :=
  singularSeries N *
    ∏ p ∈ q₁.primeFactors.filter (fun p => ¬ p ∣ N), ((p : ℝ) - 1) / ((p : ℝ) - 2)

lemma two_mul_twinPrimeConst_le_singularSeries (N : ℕ) :
    2 * twinPrimeConst ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 ≤ 2 * twinPrimeConst := by linarith [twinPrimeConst_pos]
  have hprod : (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hle : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro s
      refine Finset.induction_on s (by simp) fun a t hat ih ht => ?_
      rw [Finset.prod_insert hat]
      have ha3_nat : 3 ≤ a := ht a (Finset.mem_insert_self a t)
      have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3_nat
      have ha1 : (1 : ℝ) ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by
        rw [one_le_div (by linarith)]; linarith
      have ht1 : (1 : ℝ) ≤ ∏ p ∈ t, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        ih fun p hp => ht p (Finset.mem_insert_of_mem hp)
      nlinarith
    exact hle _ fun p hp => (Finset.mem_filter.mp hp).2
  nlinarith

lemma singularSeries_pos (N : ℕ) : 0 < singularSeries N :=
  lt_of_lt_of_le (by linarith [twinPrimeConst_pos]) (two_mul_twinPrimeConst_le_singularSeries N)

@[simp]
lemma singularSeriesMod_one (N : ℕ) : singularSeriesMod N 1 = singularSeries N := by
  unfold singularSeriesMod
  simp

lemma singularSeriesMod_four_of_even {N : ℕ} (hN : Even N) :
    singularSeriesMod N 4 = singularSeries N := by
  unfold singularSeriesMod
  have h2 : 2 ∣ N := even_iff_two_dvd.mp hN
  have hempty : ((4 : ℕ).primeFactors.filter (fun p => ¬ p ∣ N)) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hp, hp4, _⟩
    have hp2 : p = 2 := by
      have : p ∣ 2 ^ 2 := hp4
      have := hp.dvd_of_dvd_pow this
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    subst hp2
    exact not_not.mpr h2
  rw [hempty, Finset.prod_empty, mul_one]

lemma singularSeriesMod_pos_of_even {N q₁ : ℕ} (hN : Even N) :
    0 < singularSeriesMod N q₁ := by
  unfold singularSeriesMod
  refine mul_pos (singularSeries_pos N) (Finset.prod_pos fun p hp => ?_)
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp.2 (even_iff_two_dvd.mp hN)
  have hp3 : (3 : ℝ) ≤ p := by
    have := hp.1.1.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  exact div_pos (by linarith) (by linarith)

/-- Filter of even natural numbers tending to infinity. -/
def evenAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}

instance : NeBot evenAtTop := by
  rw [evenAtTop, Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  obtain ⟨M, hM⟩ := hs
  exact ⟨2 * M, hM (2 * M) (by omega), ⟨M, by ring⟩⟩

/-- Admissibility condition `(a₀, q₁) = (N - a₀, q₁) = 1` for a residue class modulo `q₁`. -/
def AdmissibleResidue (N q₁ a₀ : ℕ) : Prop :=
  0 < q₁ ∧ Nat.Coprime a₀ q₁ ∧ Nat.Coprime (N - a₀) q₁

lemma admissibleResidue_one (N : ℕ) : AdmissibleResidue N 1 0 :=
  ⟨by norm_num, Nat.coprime_one_right _, Nat.coprime_one_right _⟩

lemma admissibleResidue_four_one {N : ℕ} (hN : Even N) (hN2 : 2 ≤ N) :
    AdmissibleResidue N 4 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  obtain ⟨m, rfl⟩ := hN
  have hodd : Odd (m + m - 1) := by
    refine ⟨m - 1, ?_⟩
    omega
  have h2 : Nat.Coprime (m + m - 1) 2 := hodd.coprime_two_right
  simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_right 2

end GoldbachE9
