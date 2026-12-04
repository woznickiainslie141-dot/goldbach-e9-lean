import GoldbachE9.Statement
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Combinatorial Sieve Tools: Bonferroni, Brun's Pure Sieve, and 1D/2D Selberg Upper Bound Sieves

This module formalizes the sieve machinery needed across the `1 + E_9` proof:

1. **Exact Combinatorial Bonferroni Inequalities** (`bonferroni_upper`, `bonferroni_lower`,
   `moebius_bonferroni_upper`, `moebius_bonferroni_lower`).
2. **Brun's Pure Sieve (1D Fundamental Lemma)** (`brun_pure_sieve`) with explicit factorial-exponential
   tail bound `(S_g ^ (2 * m + 1) / (2 * m + 1)!) * Real.exp S_g`.
3. **Selberg Upper Bound Sieve** (`selberg_upper_bound`) built directly on Mathlib's
   `Mathlib.NumberTheory.SelbergSieve`, via the optimal weights `selbergOptimalWeight` satisfying
   `w 1 = 1`, `|w d| ≤ 1`, and `s.mainSum (lambdaSquared w) = (selbergG s)⁻¹`.
4. **1D and 2D Lower Bounds on the Selberg Main Sum `G`** (`selberg_G_lower_1d`,
   `selberg_G_lower_2d`, `selberg_G_lower_2d_coprime`).
5. **Ready-to-Call Concrete Sieve Bounds**:
   - `rough_count_upper_1d`: 1D Selberg upper bound for `z`-rough integers in `(M, 2M]`.
   - `twin_linear_sieve_upper_2d` (and `twin_linear_sieve_upper_2d_singularSeriesMod`):
     2D Selberg upper bound for prime pairs `(ℓ, N - a * ℓ)` in arithmetic progressions mod `q₁`.
-/

open scoped Classical ArithmeticFunction ArithmeticFunction.Moebius
open Finset

namespace GoldbachE9

/-! ### Section 1: Exact Combinatorial Bonferroni Inequalities -/

section Bonferroni

/-- Elementary alternating binomial sum identity: for `1 ≤ n` and any `r : ℕ`,
`∑_{j=0}^{r} (-1)^j C(n, j) = (-1)^r C(n - 1, r)`. -/
lemma alt_sum_choose {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (n - 1) r : ℝ) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hpascal : Nat.choose n (r + 1) = Nat.choose (n - 1) r + Nat.choose (n - 1) (r + 1) := by
      conv_lhs => rw [hn_eq]
      rw [Nat.choose_succ_succ]
    rw [hpascal]
    push_cast
    ring

/-- Rewriting the truncated alternating powerset sum via binomial coefficients. -/
lemma sum_powerset_filter_card_le {α : Type*} (S : Finset α) (r : ℕ) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
  have hmaps : ∀ T ∈ S.powerset.filter (fun T => T.card ≤ r), T.card ∈ Finset.range (r + 1) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hT.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfiber : (S.powerset.filter (fun T => T.card ≤ r)).filter (fun T => T.card = j) =
      S.powersetCard j := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, hcard⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub, hcard ▸ hjr⟩, hcard⟩
  rw [hfiber]
  have hconst : ∀ T ∈ S.powersetCard j, (-1 : ℝ) ^ T.card = (-1 : ℝ) ^ j := by
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    mul_comm]

/-- Exact combinatorial Bonferroni upper bound (even truncation `2 * m`). -/
theorem bonferroni_upper {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) :
    (if S = ∅ then (1 : ℝ) else 0) ≤
      ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * m), (-1 : ℝ) ^ T.card := by
  by_cases hS : S = ∅
  · subst hS
    simp [Finset.filter_singleton]
  · simp only [hS, ↓reduceIte]
    rw [sum_powerset_filter_card_le]
    have hcard : 1 ≤ S.card :=
      Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    rw [alt_sum_choose hcard (2 * m)]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
    exact Nat.cast_nonneg _

/-- Exact combinatorial Bonferroni lower bound (odd truncation `2 * m + 1`). -/
theorem bonferroni_lower {α : Type*} [DecidableEq α] (S : Finset α) (m : ℕ) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * m + 1), (-1 : ℝ) ^ T.card ≤
      (if S = ∅ then (1 : ℝ) else 0) := by
  by_cases hS : S = ∅
  · subst hS
    simp [Finset.filter_singleton]
  · simp only [hS, ↓reduceIte]
    rw [sum_powerset_filter_card_le]
    have hcard : 1 ≤ S.card :=
      Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
    rw [alt_sum_choose hcard (2 * m + 1)]
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd, neg_one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (S.card - 1) (2 * m + 1))]

/-- For squarefree `d`, the prime-factor multiplicity count `Ω(d) = cardFactors d` equals `ω(d)`. -/
lemma cardFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ArithmeticFunction.cardFactors d = d.primeFactors.card := by
  have hto : d.primeFactorsList.toFinset = d.primeFactors := by
    ext p
    simp [Nat.mem_primeFactors]
  rw [ArithmeticFunction.cardFactors_apply,
    ← List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hd.ne_zero).mp hd),
    hto]

/-- Helper: for any `T ⊆ g.primeFactors` with `Squarefree g`, the product `d = ∏ p ∈ T, p`
is squarefree, divides `g`, has `d.primeFactors = T`, and `μ d = (-1)^T.card`. -/
lemma prod_subset_primeFactors_props {g : ℕ} (hg : Squarefree g) {T : Finset ℕ}
    (hT : T ⊆ g.primeFactors) :
    let d := ∏ p ∈ T, p
    d ∣ g ∧ Squarefree d ∧ d.primeFactors = T ∧
      (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ T.card := by
  intro d
  have hprime : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hT hp)
  have hdvd : d ∣ g := by
    have h1 : d ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset T g.primeFactors id hT
    rwa [Nat.prod_primeFactors_of_squarefree hg] at h1
  have hsq : Squarefree d := hg.squarefree_of_dvd hdvd
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hpf : d.primeFactors = T := by
    ext p
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, _⟩
      obtain ⟨q, hqT, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpd
      have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hprime q hqT)).mp hpq
      exact hEq ▸ hqT
    · intro hpT
      exact ⟨hprime p hpT, Finset.dvd_prod_of_mem id hpT, hd0⟩
  have hmob : (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ T.card := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, cardFactors_of_squarefree hsq, hpf]
    push_cast
    rfl
  exact ⟨hdvd, hsq, hpf, hmob⟩

/-- Bijection between `g.primeFactors.powerset` and `g.divisors` for squarefree `g`. -/
lemma sum_divisors_eq_sum_powerset {g : ℕ} (hg : Squarefree g) (f : ℕ → ℝ) :
    ∑ d ∈ g.divisors, f d = ∑ T ∈ g.primeFactors.powerset, f (∏ p ∈ T, p) := by
  symm
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    have hprops := prod_subset_primeFactors_props hg (Finset.mem_powerset.mp hT)
    exact Nat.mem_divisors.mpr ⟨hprops.1, hg.ne_zero⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := (prod_subset_primeFactors_props hg (Finset.mem_powerset.mp hT₁)).2.2.1
    have h2 := (prod_subset_primeFactors_props hg (Finset.mem_powerset.mp hT₂)).2.2.1
    rw [← h1, ← h2, heq]
  · intro d hd
    have hdvd : d ∣ g := (Nat.mem_divisors.mp hd).1
    have hsq : Squarefree d := hg.squarefree_of_dvd hdvd
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hg.ne_zero), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro _ _; rfl

/-- Filtered version of the powerset–divisor bijection for squarefree `g`. -/
lemma sum_divisors_filter_card_moebius {g : ℕ} (hg : Squarefree g) (r : ℕ) :
    ∑ d ∈ g.divisors.filter (fun d => d.primeFactors.card ≤ r),
        (ArithmeticFunction.moebius d : ℝ) =
      ∑ T ∈ g.primeFactors.powerset.filter (fun T => T.card ≤ r), (-1 : ℝ) ^ T.card := by
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hg, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hprops := prod_subset_primeFactors_props hg (Finset.mem_powerset.mp hT)
  rw [hprops.2.2.1, hprops.2.2.2]

/-- Möbius Bonferroni upper bound for squarefree `P`:
`1_{(n, P) = 1} ≤ ∑_{d ∣ P, d ∣ n, ω(d) ≤ 2m} μ(d)`. -/
theorem moebius_bonferroni_upper {P : ℕ} (hP : Squarefree P) (n m : ℕ) :
    (if Nat.Coprime n P then (1 : ℝ) else 0) ≤
      ∑ d ∈ P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ 2 * m),
        (ArithmeticFunction.moebius d : ℝ) := by
  let g := Nat.gcd n P
  have hg_dvd : g ∣ P := Nat.gcd_dvd_right n P
  have hg : Squarefree g := hP.squarefree_of_dvd hg_dvd
  have hfilt : P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ 2 * m) =
      g.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, g]
    constructor
    · rintro ⟨⟨hdP, _⟩, hdn, hcard⟩
      exact ⟨⟨Nat.dvd_gcd hdn hdP, hg.ne_zero⟩, hcard⟩
    · rintro ⟨⟨hdg, _⟩, hcard⟩
      exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right n P), hP.ne_zero⟩,
        dvd_trans hdg (Nat.gcd_dvd_left n P), hcard⟩
  have hcop : Nat.Coprime n P ↔ g.primeFactors = ∅ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    change g = 1 ↔ g.primeFactors = ∅
    constructor
    · intro h1; simp [h1]
    · intro hempty
      have hprod := Nat.prod_primeFactors_of_squarefree hg
      rw [hempty, Finset.prod_empty] at hprod
      exact hprod.symm
  rw [hfilt, sum_divisors_filter_card_moebius hg (2 * m)]
  have hite : (if Nat.Coprime n P then (1 : ℝ) else 0) =
      (if g.primeFactors = ∅ then (1 : ℝ) else 0) := by
    simp [hcop]
  rw [hite]
  convert bonferroni_upper g.primeFactors m

/-- Möbius Bonferroni lower bound for squarefree `P`:
`∑_{d ∣ P, d ∣ n, ω(d) ≤ 2m + 1} μ(d) ≤ 1_{(n, P) = 1}`. -/
theorem moebius_bonferroni_lower {P : ℕ} (hP : Squarefree P) (n m : ℕ) :
    ∑ d ∈ P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ 2 * m + 1),
        (ArithmeticFunction.moebius d : ℝ) ≤
      (if Nat.Coprime n P then (1 : ℝ) else 0) := by
  let g := Nat.gcd n P
  have hg_dvd : g ∣ P := Nat.gcd_dvd_right n P
  have hg : Squarefree g := hP.squarefree_of_dvd hg_dvd
  have hfilt : P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ 2 * m + 1) =
      g.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, g]
    constructor
    · rintro ⟨⟨hdP, _⟩, hdn, hcard⟩
      exact ⟨⟨Nat.dvd_gcd hdn hdP, hg.ne_zero⟩, hcard⟩
    · rintro ⟨⟨hdg, _⟩, hcard⟩
      exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right n P), hP.ne_zero⟩,
        dvd_trans hdg (Nat.gcd_dvd_left n P), hcard⟩
  have hcop : Nat.Coprime n P ↔ g.primeFactors = ∅ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    change g = 1 ↔ g.primeFactors = ∅
    constructor
    · intro h1; simp [h1]
    · intro hempty
      have hprod := Nat.prod_primeFactors_of_squarefree hg
      rw [hempty, Finset.prod_empty] at hprod
      exact hprod.symm
  rw [hfilt, sum_divisors_filter_card_moebius hg (2 * m + 1)]
  have hite : (if Nat.Coprime n P then (1 : ℝ) else 0) =
      (if g.primeFactors = ∅ then (1 : ℝ) else 0) := by
    simp [hcop]
  rw [hite]
  convert bonferroni_lower g.primeFactors m

end Bonferroni

/-! ### Section 2: Brun's Pure Sieve (1D Fundamental Lemma) -/

section BrunPureSieve

/-- Elementary symmetric polynomial bound: for nonnegative `f` on a finite set `F`,
`∑_{T ⊆ F, |T| = j} ∏_{x ∈ T} f(x) ≤ (∑_{x ∈ F} f(x))^j / j!`. -/
lemma sum_powersetCard_prod_le {α : Type*} (F : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ F, 0 ≤ f x) (j : ℕ) :
    ∑ T ∈ F.powersetCard j, ∏ x ∈ T, f x ≤ (∑ x ∈ F, f x) ^ j / (j.factorial : ℝ) := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((j + 1).factorial : ℝ))]
    -- Prove `(j + 1) * ∑_{T ∈ powersetCard (j+1)} ∏ f ≤ (∑ f) * ∑_{S ∈ powersetCard j} ∏ f`.
    have hstep : ((j : ℝ) + 1) * ∑ T ∈ F.powersetCard (j + 1), ∏ x ∈ T, f x ≤
        (∑ x ∈ F, f x) * ∑ S ∈ F.powersetCard j, ∏ y ∈ S, f y := by
      -- Rewrite LHS as `∑ T ∈ powersetCard (j+1), ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y`.
      have hLHS : ((j : ℝ) + 1) * ∑ T ∈ F.powersetCard (j + 1), ∏ x ∈ T, f x =
          ∑ T ∈ F.powersetCard (j + 1), ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hcard : T.card = j + 1 := (Finset.mem_powersetCard.mp hT).2
        have hconst : ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y = ∑ _x ∈ T, ∏ y ∈ T, f y := by
          refine Finset.sum_congr rfl fun x hx => ?_
          exact Finset.mul_prod_erase T f hx
        rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]
        push_cast
        rfl
      -- Biject pairs `(T, x)` (`|T| = j+1, x ∈ T`) with `(S, x)` (`|S| = j, x ∈ F \ S`).
      have hbij : ∑ T ∈ F.powersetCard (j + 1), ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y =
          ∑ S ∈ F.powersetCard j, ∑ x ∈ F \ S, f x * ∏ y ∈ S, f y := by
        have h1 : ∑ T ∈ F.powersetCard (j + 1), ∑ x ∈ T, f x * ∏ y ∈ T.erase x, f y =
            ∑ p ∈ (F.powersetCard (j + 1)).sigma (fun T => T), f p.2 * ∏ y ∈ p.1.erase p.2, f y :=
          (Finset.sum_sigma (F.powersetCard (j + 1)) (fun T => T)
            (fun p => f p.2 * ∏ y ∈ p.1.erase p.2, f y)).symm
        have h2 : ∑ S ∈ F.powersetCard j, ∑ x ∈ F \ S, f x * ∏ y ∈ S, f y =
            ∑ p ∈ (F.powersetCard j).sigma (fun S => F \ S), f p.2 * ∏ y ∈ p.1, f y :=
          (Finset.sum_sigma (F.powersetCard j) (fun S => F \ S)
            (fun p => f p.2 * ∏ y ∈ p.1, f y)).symm
        rw [h1, h2]
        refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨T, x⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
          refine ⟨⟨Finset.Subset.trans (Finset.erase_subset x T) hp.1.1, ?_⟩,
            hp.1.1 hp.2, Finset.notMem_erase x T⟩
          rw [Finset.card_erase_of_mem hp.2, hp.1.2]
          omega
        · intro ⟨T₁, x₁⟩ hp₁ ⟨T₂, x₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨herase, rfl⟩ := heq
          simp only [Finset.mem_sigma] at hp₁ hp₂
          have hT : T₁ = T₂ := by
            rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, herase]
          subst hT
          rfl
        · intro ⟨S, x⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
          refine ⟨⟨insert x S, x⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_insert]
            refine ⟨⟨Finset.insert_subset hp.2.1 hp.1.1, ?_⟩, Or.inl trivial⟩
            rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]
          · simp only [Finset.erase_insert hp.2.2]
        · intro ⟨T, x⟩ _; rfl
      rw [hLHS, hbij, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      rw [Finset.sum_mul]
      have hprod_nonneg : 0 ≤ ∏ y ∈ S, f y :=
        Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hS).1 hy)
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => ?_
      exact mul_nonneg (hf x hx) hprod_nonneg
    have hsum_nonneg : 0 ≤ ∑ x ∈ F, f x := Finset.sum_nonneg hf
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have h1 : (∑ T ∈ F.powersetCard (j + 1), ∏ x ∈ T, f x) * ((j + 1).factorial : ℝ) =
        (((j : ℝ) + 1) * ∑ T ∈ F.powersetCard (j + 1), ∏ x ∈ T, f x) * (j.factorial : ℝ) := by
      rw [hfac]; ring
    rw [h1]
    calc (((j : ℝ) + 1) * ∑ T ∈ F.powersetCard (j + 1), ∏ x ∈ T, f x) * (j.factorial : ℝ)
        ≤ ((∑ x ∈ F, f x) * ∑ S ∈ F.powersetCard j, ∏ y ∈ S, f y) * (j.factorial : ℝ) := by
          gcongr
      _ ≤ ((∑ x ∈ F, f x) * ((∑ x ∈ F, f x) ^ j / (j.factorial : ℝ))) * (j.factorial : ℝ) := by
          gcongr
      _ = (∑ x ∈ F, f x) ^ (j + 1) := by
          have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hjf]
          ring

/-- Finite tail bound for the exponential series:
for `0 ≤ x`, `∑_{j=k}^{N} x^j / j! ≤ (x^k / k!) * exp(x)`. -/
lemma exp_tail_bound {x : ℝ} (hx : 0 ≤ x) (k N : ℕ) :
    ∑ j ∈ Finset.Icc k N, x ^ j / (j.factorial : ℝ) ≤
      (x ^ k / (k.factorial : ℝ)) * Real.exp x := by
  by_cases hkN : N < k
  · have hempty : Finset.Icc k N = ∅ := Finset.Icc_eq_empty_of_lt hkN
    rw [hempty, Finset.sum_empty]
    positivity
  · push Not at hkN
    have hreindex : ∑ j ∈ Finset.Icc k N, x ^ j / (j.factorial : ℝ) =
        ∑ t ∈ Finset.range (N + 1 - k), x ^ (k + t) / ((k + t).factorial : ℝ) := by
      symm
      refine Finset.sum_bij (fun t _ => k + t) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_range] at ht
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_right k t, by omega⟩
      · intro t₁ _ t₂ _ h; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreindex]
    have hterm : ∀ t ∈ Finset.range (N + 1 - k),
        x ^ (k + t) / ((k + t).factorial : ℝ) ≤
          (x ^ k / (k.factorial : ℝ)) * (x ^ t / (t.factorial : ℝ)) := by
      intro t _
      have hfac_le : k.factorial * t.factorial ≤ (k + t).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k t)
        rw [Nat.add_sub_cancel_left] at hch
        have hpos : 1 ≤ Nat.choose (k + t) k := Nat.choose_pos (Nat.le_add_right k t)
        calc k.factorial * t.factorial = 1 * (k.factorial * t.factorial) := (one_mul _).symm
          _ ≤ Nat.choose (k + t) k * (k.factorial * t.factorial) :=
              Nat.mul_le_mul_right _ hpos
          _ = (k + t).factorial := by rw [← mul_assoc]; exact hch
      have hfac_leR : (k.factorial : ℝ) * (t.factorial : ℝ) ≤ ((k + t).factorial : ℝ) := by
        exact_mod_cast hfac_le
      rw [pow_add, ← mul_div_mul_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_leR
    calc ∑ t ∈ Finset.range (N + 1 - k), x ^ (k + t) / ((k + t).factorial : ℝ)
        ≤ ∑ t ∈ Finset.range (N + 1 - k),
            (x ^ k / (k.factorial : ℝ)) * (x ^ t / (t.factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (x ^ k / (k.factorial : ℝ)) *
            ∑ t ∈ Finset.range (N + 1 - k), x ^ t / (t.factorial : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (x ^ k / (k.factorial : ℝ)) * Real.exp x := by
          gcongr
          exact Real.sum_le_exp_of_nonneg hx _

/-- Exact expansion `∏_{p ∣ P} (1 - g p) = ∑_{d ∣ P} μ(d) g(d)` for squarefree `P`. -/
lemma prod_one_sub_eq_sum_divisors_moebius {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    (hg_prod : ∀ d, d ∣ P → g d = ∏ p ∈ d.primeFactors, g p) :
    ∏ p ∈ P.primeFactors, (1 - g p) =
      ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * g d := by
  have h1 : ∏ p ∈ P.primeFactors, (1 - g p) =
      ∏ p ∈ P.primeFactors, (1 + (-g p)) := by
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [h1, Finset.prod_one_add, sum_divisors_eq_sum_powerset hP]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hprops := prod_subset_primeFactors_props hP (Finset.mem_powerset.mp hT)
  rw [hprops.2.2.2, hg_prod _ hprops.1, hprops.2.2.1]
  have hneg : ∏ p ∈ T, (-g p) = (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
    simp [Finset.prod_neg]
  exact hneg

/-- Tail estimate for the truncated Möbius-weighted Euler product. -/
lemma abs_trunc_euler_sub_prod_le {P : ℕ} (hP : Squarefree P) {g : ℕ → ℝ}
    (hg_prod : ∀ d, d ∣ P → g d = ∏ p ∈ d.primeFactors, g p)
    (hg_nonneg : ∀ p ∈ P.primeFactors, 0 ≤ g p) (r k : ℕ) (hkr : k ≤ r + 1) :
    |(∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ) * g d) -
        ∏ p ∈ P.primeFactors, (1 - g p)| ≤
      ((∑ p ∈ P.primeFactors, g p) ^ k / (k.factorial : ℝ)) *
        Real.exp (∑ p ∈ P.primeFactors, g p) := by
  rw [prod_one_sub_eq_sum_divisors_moebius hP hg_prod]
  have hsplit := Finset.sum_filter_add_sum_filter_not P.divisors
    (fun d => d.primeFactors.card ≤ r) (fun d => (ArithmeticFunction.moebius d : ℝ) * g d)
  have hdiff : (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
        (ArithmeticFunction.moebius d : ℝ) * g d) -
      ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) * g d =
      - ∑ d ∈ P.divisors.filter (fun d => ¬ d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ) * g d := by
    linarith
  rw [hdiff, abs_neg]
  have habs : |∑ d ∈ P.divisors.filter (fun d => ¬ d.primeFactors.card ≤ r),
        (ArithmeticFunction.moebius d : ℝ) * g d| ≤
      ∑ d ∈ P.divisors.filter (fun d => r < d.primeFactors.card), g d := by
    calc |∑ d ∈ P.divisors.filter (fun d => ¬ d.primeFactors.card ≤ r),
            (ArithmeticFunction.moebius d : ℝ) * g d|
        ≤ ∑ d ∈ P.divisors.filter (fun d => ¬ d.primeFactors.card ≤ r),
            |(ArithmeticFunction.moebius d : ℝ) * g d| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ P.divisors.filter (fun d => r < d.primeFactors.card), g d := by
          have hfilt : P.divisors.filter (fun d => ¬ d.primeFactors.card ≤ r) =
              P.divisors.filter (fun d => r < d.primeFactors.card) := by
            congr 1; ext d; simp [not_le]
          rw [hfilt]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hsq : Squarefree d := hP.squarefree_of_dvd hdP
          have hmob : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            push_cast
            simp
          have hg_nn : 0 ≤ g d := by
            rw [hg_prod d hdP]
            exact Finset.prod_nonneg fun p hp =>
              hg_nonneg p (Nat.primeFactors_mono hdP hP.ne_zero hp)
          rw [abs_mul, hmob, one_mul, abs_of_nonneg hg_nn]
  -- Convert the tail sum over `P.divisors` into a sum over `P.primeFactors.powersetCard j`.
  have hpow : ∑ d ∈ P.divisors.filter (fun d => r < d.primeFactors.card), g d =
      ∑ T ∈ P.primeFactors.powerset.filter (fun T => r < T.card), ∏ p ∈ T, g p := by
    rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hprops := prod_subset_primeFactors_props hP (Finset.mem_powerset.mp hT)
    rw [hprops.2.2.1, hg_prod _ hprops.1, hprops.2.2.1]
  have hmaps : ∀ T ∈ P.primeFactors.powerset.filter (fun T => r < T.card),
      T.card ∈ Finset.Icc (r + 1) P.primeFactors.card := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact Finset.mem_Icc.mpr ⟨hT.2, Finset.card_le_card hT.1⟩
  have hgroup : ∑ T ∈ P.primeFactors.powerset.filter (fun T => r < T.card), ∏ p ∈ T, g p =
      ∑ j ∈ Finset.Icc (r + 1) P.primeFactors.card,
        ∑ T ∈ P.primeFactors.powersetCard j, ∏ p ∈ T, g p := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : r < j := (Finset.mem_Icc.mp hj).1
    have hfib : (P.primeFactors.powerset.filter (fun T => r < T.card)).filter (fun T => T.card = j) =
        P.primeFactors.powersetCard j := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, _⟩, hc⟩; exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩; exact ⟨⟨hsub, hc ▸ hjr⟩, hc⟩
    rw [hfib]
  have hSg_nn : 0 ≤ ∑ p ∈ P.primeFactors, g p := Finset.sum_nonneg hg_nonneg
  calc |∑ d ∈ P.divisors.filter (fun d => ¬ d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ) * g d|
      ≤ ∑ d ∈ P.divisors.filter (fun d => r < d.primeFactors.card), g d := habs
    _ = ∑ j ∈ Finset.Icc (r + 1) P.primeFactors.card,
          ∑ T ∈ P.primeFactors.powersetCard j, ∏ p ∈ T, g p := by rw [hpow, hgroup]
    _ ≤ ∑ j ∈ Finset.Icc (r + 1) P.primeFactors.card,
          (∑ p ∈ P.primeFactors, g p) ^ j / (j.factorial : ℝ) :=
        Finset.sum_le_sum fun j _ => sum_powersetCard_prod_le P.primeFactors g hg_nonneg j
    _ ≤ ∑ j ∈ Finset.Icc k P.primeFactors.card,
          (∑ p ∈ P.primeFactors, g p) ^ j / (j.factorial : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hkr)
          fun _ _ _ => by positivity
    _ ≤ ((∑ p ∈ P.primeFactors, g p) ^ k / (k.factorial : ℝ)) *
          Real.exp (∑ p ∈ P.primeFactors, g p) := exp_tail_bound hSg_nn k P.primeFactors.card

/-- **Brun's Pure Sieve (1D Fundamental Lemma)**:
For any finite set `A : Finset ℕ`, nonnegative weights `w`, squarefree `P`, main mass `X ≥ 0`,
multiplicative density `g` on divisors of `P` with `g p ≥ 0`, and any cutoff `m : ℕ`:
`|∑_{n ∈ A, (n, P) = 1} w n - X * W| ≤ X * (S_g^(2m+1) / (2m+1)!) * exp(S_g) + ∑_{d ∣ P, ω(d) ≤ 2m+1} |R d|`. -/
theorem brun_pure_sieve {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {P : ℕ} (hP : Squarefree P) {X : ℝ} (hX : 0 ≤ X)
    {g : ℕ → ℝ} (hg_prod : ∀ d, d ∣ P → g d = ∏ p ∈ d.primeFactors, g p)
    (hg_nonneg : ∀ p ∈ P.primeFactors, 0 ≤ g p) (m : ℕ) :
    let W := ∏ p ∈ P.primeFactors, (1 - g p)
    let S_g := ∑ p ∈ P.primeFactors, g p
    let R := fun d : ℕ => (∑ n ∈ A.filter (d ∣ ·), w n) - g d * X
    |(∑ n ∈ A.filter (fun n => Nat.Coprime n P), w n) - X * W| ≤
      X * (S_g ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * Real.exp S_g +
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1), |R d| := by
  intro W S_g R
  -- Helper identity swapping sums over `n ∈ A` and `d ∣ P, ω(d) ≤ r`.
  have hswap : ∀ r : ℕ,
      ∑ n ∈ A, w n * (∑ d ∈ P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ)) =
        X * (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
              (ArithmeticFunction.moebius d : ℝ) * g d) +
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ) * R d := by
    intro r
    have h1 : ∑ n ∈ A, w n * (∑ d ∈ P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ)) =
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ) * (∑ n ∈ A.filter (d ∣ ·), w n) := by
      have hfilt : ∀ n : ℕ,
          P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ r) =
            (P.divisors.filter (fun d => d.primeFactors.card ≤ r)).filter (fun d => d ∣ n) := by
        intro n; ext d; simp only [Finset.mem_filter]; tauto
      calc ∑ n ∈ A, w n * (∑ d ∈ P.divisors.filter (fun d => d ∣ n ∧ d.primeFactors.card ≤ r),
            (ArithmeticFunction.moebius d : ℝ))
          = ∑ n ∈ A, ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
              if d ∣ n then w n * (ArithmeticFunction.moebius d : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [hfilt n, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
        _ = ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
              ∑ n ∈ A, if d ∣ n then w n * (ArithmeticFunction.moebius d : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
              (ArithmeticFunction.moebius d : ℝ) * (∑ n ∈ A.filter (d ∣ ·), w n) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [R]
    ring
  have hsift : ∑ n ∈ A.filter (fun n => Nat.Coprime n P), w n =
      ∑ n ∈ A, w n * (if Nat.Coprime n P then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  have hrem_abs : ∀ r : ℕ,
      |∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
          (ArithmeticFunction.moebius d : ℝ) * R d| ≤
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r), |R d| := by
    intro r
    calc |∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
            (ArithmeticFunction.moebius d : ℝ) * R d|
        ≤ ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r),
            |(ArithmeticFunction.moebius d : ℝ) * R d| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ r), |R d| := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hsq : Squarefree d :=
            hP.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          rw [abs_mul, ArithmeticFunction.moebius_apply_of_squarefree hsq]
          push_cast
          simp
  rw [abs_sub_le_iff]
  constructor
  · -- Upper bound: truncate at `r = 2 * m`.
    have hub : ∑ n ∈ A.filter (fun n => Nat.Coprime n P), w n ≤
        X * (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m),
              (ArithmeticFunction.moebius d : ℝ) * g d) +
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m),
          (ArithmeticFunction.moebius d : ℝ) * R d := by
      rw [hsift, ← hswap (2 * m)]
      exact Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (moebius_bonferroni_upper hP n m) (hw n)
    have htail := abs_trunc_euler_sub_prod_le hP hg_prod hg_nonneg (2 * m) (2 * m + 1) le_rfl
    have htail_le : (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m),
          (ArithmeticFunction.moebius d : ℝ) * g d) - W ≤
        (S_g ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * Real.exp S_g :=
      le_trans (le_abs_self _) htail
    have hrem_le : ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m),
          (ArithmeticFunction.moebius d : ℝ) * R d ≤
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1), |R d| :=
      calc _ ≤ |∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m),
              (ArithmeticFunction.moebius d : ℝ) * R d| := le_abs_self _
        _ ≤ ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m), |R d| :=
            hrem_abs (2 * m)
        _ ≤ ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1), |R d| :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun d hd => by
                simp only [Finset.mem_filter] at hd ⊢
                exact ⟨hd.1, Nat.le_succ_of_le hd.2⟩)
              (fun _ _ _ => abs_nonneg _)
    have hXmul : X * ((∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m),
          (ArithmeticFunction.moebius d : ℝ) * g d) - W) ≤
        X * ((S_g ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * Real.exp S_g) :=
      mul_le_mul_of_nonneg_left htail_le hX
    linarith
  · -- Lower bound: truncate at `r = 2 * m + 1`.
    have hlb : X * (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1),
              (ArithmeticFunction.moebius d : ℝ) * g d) +
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1),
          (ArithmeticFunction.moebius d : ℝ) * R d ≤
        ∑ n ∈ A.filter (fun n => Nat.Coprime n P), w n := by
      rw [hsift, ← hswap (2 * m + 1)]
      exact Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (moebius_bonferroni_lower hP n m) (hw n)
    have htail := abs_trunc_euler_sub_prod_le hP hg_prod hg_nonneg (2 * m + 1) (2 * m + 1)
      (Nat.le_succ _)
    have htail_le : W - (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1),
          (ArithmeticFunction.moebius d : ℝ) * g d) ≤
        (S_g ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * Real.exp S_g := by
      have := (abs_sub_le_iff.mp htail).2
      exact this
    have hrem_le : -(∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1),
          (ArithmeticFunction.moebius d : ℝ) * R d) ≤
        ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1), |R d| :=
      le_trans (neg_le_abs _) (hrem_abs (2 * m + 1))
    have hXmul : X * (W - ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * m + 1),
          (ArithmeticFunction.moebius d : ℝ) * g d) ≤
        X * ((S_g ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * Real.exp S_g) :=
      mul_le_mul_of_nonneg_left htail_le hX
    linarith

end BrunPureSieve

/-! ### Section 3: Selberg Upper Bound Sieve Wrapper -/

section SelbergUpperBound

/-- The Selberg main sum denominator `G = ∑_{l ∣ P, l ≤ level} g(l)`. -/
noncomputable def selbergG (s : SelbergSieve) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l

lemma one_mem_selbergSupport (s : SelbergSieve) :
    1 ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level) := by
  simp only [Finset.mem_filter, Nat.mem_divisors, one_dvd, true_and]
  exact ⟨s.prodPrimes_ne_zero, by simpa using s.one_le_level⟩

lemma selbergG_pos (s : SelbergSieve) : 0 < selbergG s := by
  unfold selbergG
  have h1 : s.selbergTerms 1 = 1 := s.selbergTerms_isMultiplicative.map_one
  calc (0 : ℝ) < s.selbergTerms 1 := by rw [h1]; norm_num
    _ ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l :=
      Finset.single_le_sum
        (fun l hl => le_of_lt (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1))
        (one_mem_selbergSupport s)

/-- Optimal Selberg sieve weights `w(d) = (μ(d) / (G * ν(d))) * ∑_{m ∣ P, m ≤ level, d ∣ m} g(m)`. -/
noncomputable def selbergOptimalWeight (s : SelbergSieve) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    (ArithmeticFunction.moebius d : ℝ) / (selbergG s * s.nu d) *
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ => (m : ℝ) ≤ s.level),
        if d ∣ m then s.selbergTerms m else 0
  else 0

lemma selbergOptimalWeight_one (s : SelbergSieve) : selbergOptimalWeight s 1 = 1 := by
  unfold selbergOptimalWeight
  simp only [one_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_one, Int.cast_one,
    s.nu_mult.map_one, mul_one, one_div]
  change (selbergG s)⁻¹ * selbergG s = 1
  exact inv_mul_cancel₀ (selbergG_pos s).ne'

lemma selbergOptimalWeight_eq_zero_of_gt (s : SelbergSieve) {d : ℕ} (hd : s.level < (d : ℝ)) :
    selbergOptimalWeight s d = 0 := by
  unfold selbergOptimalWeight
  split_ifs with hdP
  · have hsum0 : (∑ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ => (m : ℝ) ≤ s.level),
        if d ∣ m then s.selbergTerms m else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_filter, Nat.mem_divisors] at hm
      have hnot : ¬ d ∣ m := by
        intro hdm
        have hm_pos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hm.1.1)
        have hle : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm_pos hdm
        linarith [hm.2]
      simp [hnot]
    rw [hsum0, mul_zero]
  · rfl

/-- Classic Selberg weight bound: `|w(d)| ≤ 1` for every `d : ℕ`. -/
lemma abs_selbergOptimalWeight_le_one (s : SelbergSieve) (d : ℕ) :
    |selbergOptimalWeight s d| ≤ 1 := by
  unfold selbergOptimalWeight
  split_ifs with hdP
  · have hsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have hGpos : 0 < selbergG s := selbergG_pos s
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hmob : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; simp
    have hsum_nn : 0 ≤ ∑ m ∈ s.prodPrimes.divisors.filter (fun m : ℕ => (m : ℝ) ≤ s.level),
        if d ∣ m then s.selbergTerms m else 0 := by
      refine Finset.sum_nonneg fun m hm => ?_
      split_ifs
      · exact le_of_lt (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1)
      · exact le_rfl
    rw [abs_mul, abs_div, hmob, abs_of_pos (mul_pos hGpos hnu_pos), abs_of_nonneg hsum_nn]
    rw [one_div, inv_mul_eq_div, div_le_one (mul_pos hGpos hnu_pos)]
    -- Rewrite the sum over `m = d * r` with `r ∣ P`, `Coprime d r`, `d * r ≤ level`.
    let D := s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level)
    let R := s.prodPrimes.divisors.filter (fun r => Nat.Coprime d r ∧ ((d * r : ℕ) : ℝ) ≤ s.level)
    have hsum_eq : (∑ m ∈ D, if d ∣ m then s.selbergTerms m else 0) =
        s.selbergTerms d * ∑ r ∈ R, s.selbergTerms r := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [D, R, Finset.mem_filter, Nat.mem_divisors] at hm ⊢
        have hd_mul : d * (m / d) = m := Nat.mul_div_cancel' hm.2
        have hrmP : m / d ∣ s.prodPrimes := dvd_trans (Nat.div_dvd_of_dvd hm.2) hm.1.1.1
        have hcop : Nat.Coprime d (m / d) := by
          have hsqm : Squarefree m := s.squarefree_of_dvd_prodPrimes hm.1.1.1
          rw [← hd_mul] at hsqm
          exact Nat.coprime_of_squarefree_mul hsqm
        exact ⟨⟨hrmP, s.prodPrimes_ne_zero⟩, hcop, hd_mul.symm ▸ hm.1.2⟩
      · intro m₁ hm₁ m₂ hm₂ hdiv
        simp only [Finset.mem_filter] at hm₁ hm₂
        calc m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' hm₁.2).symm
          _ = d * (m₂ / d) := by rw [hdiv]
          _ = m₂ := Nat.mul_div_cancel' hm₂.2
      · intro r hr
        simp only [D, R, Finset.mem_filter, Nat.mem_divisors] at hr ⊢
        refine ⟨d * r, ⟨⟨⟨hr.2.1.mul_dvd_of_dvd_of_dvd hdP hr.1.1, s.prodPrimes_ne_zero⟩, hr.2.2⟩,
          dvd_mul_right d r⟩, Nat.mul_div_cancel_left r (Nat.pos_of_ne_zero hsq.ne_zero)⟩
      · intro m hm
        simp only [D, Finset.mem_filter, Nat.mem_divisors] at hm
        have hd_mul : d * (m / d) = m := Nat.mul_div_cancel' hm.2
        have hsqm : Squarefree m := s.squarefree_of_dvd_prodPrimes hm.1.1.1
        have hcop : Nat.Coprime d (m / d) := Nat.coprime_of_squarefree_mul (hd_mul.symm ▸ hsqm)
        conv_lhs => rw [← hd_mul]
        exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
    -- Multiply by `(s.nu d)⁻¹` and use Mathlib's `sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv`.
    have hnu_inv : (s.selbergTerms d * ∑ r ∈ R, s.selbergTerms r) * (s.nu d)⁻¹ =
        (∑ k ∈ d.divisors, s.selbergTerms k) * ∑ r ∈ R, s.selbergTerms r := by
      have hmath := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
      rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP] at hmath
      rw [mul_right_comm, ← hmath]
    have hprod_le : (∑ k ∈ d.divisors, s.selbergTerms k) * ∑ r ∈ R, s.selbergTerms r ≤ selbergG s := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let f : ℕ × ℕ → ℕ := fun p => p.1 * p.2
      have hinj : Set.InjOn f ((d.divisors ×ˢ R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro ⟨k₁, r₁⟩ h₁ ⟨k₂, r₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, R, Finset.mem_filter] at h₁ h₂
        dsimp only [f] at heq
        have hk₁ : Nat.gcd (k₁ * r₁) d = k₁ := by
          have hcop : Nat.Coprime r₁ d := h₁.2.2.1.symm
          rw [mul_comm, hcop.gcd_mul_left_cancel, Nat.gcd_eq_left h₁.1.1]
        have hk₂ : Nat.gcd (k₂ * r₂) d = k₂ := by
          have hcop : Nat.Coprime r₂ d := h₂.2.2.1.symm
          rw [mul_comm, hcop.gcd_mul_left_cancel, Nat.gcd_eq_left h₂.1.1]
        have hk : k₁ = k₂ := by rw [← hk₁, heq, hk₂]
        subst hk
        have hkpos : 0 < k₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pos_of_ne_zero hsq.ne_zero)
        have hr : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left hkpos heq
        subst hr; rfl
      have hmap : (d.divisors ×ˢ R).image f ⊆ D := by
        intro l hl
        obtain ⟨⟨k, r⟩, hkr, rfl⟩ := Finset.mem_image.mp hl
        simp only [Finset.mem_product, Nat.mem_divisors, R, D, Finset.mem_filter] at hkr ⊢
        have hcop : Nat.Coprime k r := hkr.2.2.1.coprime_dvd_left hkr.1.1
        have hkdP : k ∣ s.prodPrimes := dvd_trans hkr.1.1 hdP
        have hle_kd : k ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hkr.1.1
        have hle_kr : ((k * r : ℕ) : ℝ) ≤ ((d * r : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right r hle_kd
        exact ⟨⟨hcop.mul_dvd_of_dvd_of_dvd hkdP hkr.2.1.1, s.prodPrimes_ne_zero⟩,
          le_trans hle_kr hkr.2.2.2⟩
      have hterm_eq : ∑ p ∈ d.divisors ×ˢ R, s.selbergTerms p.1 * s.selbergTerms p.2 =
          ∑ l ∈ (d.divisors ×ˢ R).image f, s.selbergTerms l := by
        rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
        refine Finset.sum_congr rfl fun ⟨k, r⟩ hkr => ?_
        simp only [Finset.mem_product, Nat.mem_divisors, R, Finset.mem_filter] at hkr
        have hcop : Nat.Coprime k r := hkr.2.2.1.coprime_dvd_left hkr.1.1
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
      rw [hterm_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmap
        (fun l hl _ => le_of_lt (s.selbergTerms_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1))
    rw [hsum_eq]
    have hfinal : s.selbergTerms d * ∑ r ∈ R, s.selbergTerms r ≤ selbergG s * s.nu d := by
      have := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hnu_pos)
      rw [← hnu_inv, mul_assoc, inv_mul_cancel₀ hnu_pos.ne', mul_one] at this
      exact this
    exact hfinal
  · simp

/-- Exact evaluation of the diagonalized Selberg main sum for `selbergOptimalWeight`. -/
lemma mainSum_lambdaSquared_optimal (s : SelbergSieve) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergOptimalWeight s)) = (selbergG s)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  let D := s.prodPrimes.divisors.filter (fun m : ℕ => (m : ℝ) ≤ s.level)
  have hGpos : 0 < selbergG s := selbergG_pos s
  -- Compute the inner diagonal coordinate `y_l = ∑_{d ∣ P, l ∣ d} ν(d) w(d)`.
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergOptimalWeight s d else 0) =
        if l ∈ D then (selbergG s)⁻¹ * (ArithmeticFunction.moebius l : ℝ) * s.selbergTerms l else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := (Nat.mem_divisors.mp hl).1
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergOptimalWeight s d else 0) =
        (selbergG s)⁻¹ * ∑ m ∈ D, s.selbergTerms m *
          (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) := by
      have hterm : ∀ d ∈ s.prodPrimes.divisors,
          (if l ∣ d then s.nu d * selbergOptimalWeight s d else 0) =
            (selbergG s)⁻¹ * ∑ m ∈ D,
              if l ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius d : ℝ) * s.selbergTerms m else 0 := by
        intro d hd
        have hdP : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hd).1
        have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hdP
        unfold selbergOptimalWeight
        simp only [hdP, ↓reduceIte]
        by_cases hld : l ∣ d
        · simp only [hld, ↓reduceIte, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs
          · field_simp [hGpos.ne', hnu0]
          · ring
        · simp [hld]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hstep1]
    -- Evaluate the Möbius sum `∑_{d ∣ P, l ∣ d ∣ m} μ(d) = if m = l then μ(l) else 0`.
    have hmob_sum : ∀ m ∈ D,
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) =
          if m = l then (ArithmeticFunction.moebius l : ℝ) else 0 := by
      intro m hm
      have hmP : m ∣ s.prodPrimes := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
      have hsqm : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
      by_cases hlm : l ∣ m
      · have hl_mul : l * (m / l) = m := Nat.mul_div_cancel' hlm
        have hcop : Nat.Coprime l (m / l) := Nat.coprime_of_squarefree_mul (hl_mul.symm ▸ hsqm)
        have hbij : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) =
            (ArithmeticFunction.moebius l : ℝ) * ∑ k ∈ (m / l).divisors, (ArithmeticFunction.moebius k : ℝ) := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
            have hml0 : m / l ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hl_mul
              exact hsqm.ne_zero hl_mul.symm
            have hdl : d / l ∣ m / l := by
              obtain ⟨c, hc⟩ := hd.2.2
              refine ⟨c, ?_⟩
              have hl_pos : 0 < l := Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hlP).ne_zero
              apply Nat.eq_of_mul_eq_mul_left hl_pos
              rw [hl_mul, ← mul_assoc, Nat.mul_div_cancel' hd.2.1, hc]
            exact ⟨hdl, hml0⟩
          · intro d₁ hd₁ d₂ hd₂ heq
            simp only [Finset.mem_filter] at hd₁ hd₂
            calc d₁ = l * (d₁ / l) := (Nat.mul_div_cancel' hd₁.2.1).symm
              _ = l * (d₂ / l) := by rw [heq]
              _ = d₂ := Nat.mul_div_cancel' hd₂.2.1
          · intro k hk
            simp only [Finset.mem_filter, Nat.mem_divisors] at hk ⊢
            have hl_pos : 0 < l := Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hlP).ne_zero
            have hlkm : l * k ∣ m := by
              rw [← hl_mul]
              exact mul_dvd_mul_left l hk.1
            exact ⟨l * k, ⟨⟨dvd_trans hlkm hmP, s.prodPrimes_ne_zero⟩, dvd_mul_right l k, hlkm⟩,
              Nat.mul_div_cancel_left k hl_pos⟩
          · intro d hd
            simp only [Finset.mem_filter] at hd
            have hdl : l * (d / l) = d := Nat.mul_div_cancel' hd.2.1
            have hdk : d / l ∣ m / l := by
              obtain ⟨c, hc⟩ := hd.2.2
              refine ⟨c, ?_⟩
              have hl_pos : 0 < l := Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hlP).ne_zero
              apply Nat.eq_of_mul_eq_mul_left hl_pos
              rw [hl_mul, ← mul_assoc, hdl, hc]
            have hcop_dk : Nat.Coprime l (d / l) := hcop.coprime_dvd_right hdk
            have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dk
            rw [hdl] at hmul
            rw [hmul]
            push_cast; rfl
        rw [hbij]
        have hmz : (∑ k ∈ (m / l).divisors, (ArithmeticFunction.moebius k : ℝ)) =
            if m / l = 1 then 1 else 0 := by
          have h2 : ∑ k ∈ (m / l).divisors, ArithmeticFunction.moebius k =
              if m / l = 1 then 1 else 0 := by
            have hmz' := congrArg (fun f : ArithmeticFunction ℤ => f (m / l))
              ArithmeticFunction.moebius_mul_coe_zeta
            rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz'
            have hsum_eq : ∑ x ∈ (m / l).divisorsAntidiagonal,
                ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
                ∑ k ∈ (m / l).divisors, ArithmeticFunction.moebius k := by
              rw [← Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.moebius d)]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx2 : x.2 ≠ 0 := by
                have ⟨hprod_x, hml0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
                intro h0; rw [h0, mul_zero] at hprod_x; exact hml0 hprod_x.symm
              simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
            rwa [hsum_eq] at hmz'
          have hcast : (∑ k ∈ (m / l).divisors, (ArithmeticFunction.moebius k : ℝ)) =
              ((∑ k ∈ (m / l).divisors, ArithmeticFunction.moebius k : ℤ) : ℝ) := by
            push_cast; rfl
          rw [hcast, h2]
          split_ifs <;> simp
        rw [hmz]
        have hiff : m / l = 1 ↔ m = l := by
          constructor
          · intro h1; rw [← hl_mul, h1, mul_one]
          · rintro rfl
            exact Nat.div_self (Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hlP).ne_zero)
        simp only [hiff]
        split_ifs <;> ring
      · have hne : m ≠ l := fun h => hlm (h ▸ dvd_refl l)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ (l ∣ d ∧ d ∣ m) := fun ⟨h1, h2⟩ => hlm (dvd_trans h1 h2)
        simp [hnot]
    rw [Finset.sum_congr rfl fun m hm => by rw [hmob_sum m hm]]
    by_cases hlD : l ∈ D
    · simp only [hlD, ↓reduceIte]
      rw [Finset.sum_eq_single l]
      · simp; ring
      · intro m _ hne; simp [hne]
      · intro hnot; exact absurd hlD hnot
    · simp only [hlD, ↓reduceIte]
      have h0 : ∑ m ∈ D, s.selbergTerms m * (if m = l then (ArithmeticFunction.moebius l : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne : m ≠ l := fun h => hlD (h ▸ hm)
        simp [hne]
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl fun l hl => by rw [hinner l hl]]
  have hfilt : ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (if l ∈ D then (selbergG s)⁻¹ * (ArithmeticFunction.moebius l : ℝ) * s.selbergTerms l else 0) ^ 2 =
      ∑ l ∈ D, (selbergG s)⁻¹ ^ 2 * s.selbergTerms l := by
    have hsub : D ⊆ s.prodPrimes.divisors := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun l hl => ?_
      simp only [hl, ↓reduceIte]
      have hlP : l ∣ s.prodPrimes := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
      have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
      have hmob_sq : (ArithmeticFunction.moebius l : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hg_pos : 0 < s.selbergTerms l := s.selbergTerms_pos hlP
      calc (s.selbergTerms l)⁻¹ * ((selbergG s)⁻¹ * (ArithmeticFunction.moebius l : ℝ) * s.selbergTerms l) ^ 2
          = (selbergG s)⁻¹ ^ 2 * (ArithmeticFunction.moebius l : ℝ) ^ 2 *
              ((s.selbergTerms l)⁻¹ * s.selbergTerms l * s.selbergTerms l) := by ring
        _ = (selbergG s)⁻¹ ^ 2 * 1 * (1 * s.selbergTerms l) := by
            rw [hmob_sq, inv_mul_cancel₀ hg_pos.ne']
        _ = (selbergG s)⁻¹ ^ 2 * s.selbergTerms l := by ring
    · intro l _ hlD
      simp [hlD]
  rw [hfilt, ← Finset.mul_sum]
  change (selbergG s)⁻¹ ^ 2 * selbergG s = (selbergG s)⁻¹
  rw [sq, mul_assoc, inv_mul_cancel₀ hGpos.ne', mul_one]

/-- For squarefree `d`, there are at most `3 ^ ω(d)` pairs `(d₁, d₂)` of divisors with `lcm d₁ d₂ = d`. -/
lemma card_lcm_eq_le_three_pow {d : ℕ} (hd : Squarefree d) :
    ((d.divisors ×ˢ d.divisors).filter (fun p => d = Nat.lcm p.1 p.2)).card ≤
      3 ^ d.primeFactors.card := by
  let S := (d.divisors ×ˢ d.divisors).filter (fun p => d = Nat.lcm p.1 p.2)
  let f : ℕ × ℕ → (d.primeFactors → Fin 3) := fun p q =>
    if (q : ℕ) ∣ p.1 then (if (q : ℕ) ∣ p.2 then 2 else 0) else 1
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hfeq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have ha₁ : Squarefree a₁ := hd.squarefree_of_dvd h₁.1.1.1
    have hb₁ : Squarefree b₁ := hd.squarefree_of_dvd h₁.1.2.1
    have ha₂ : Squarefree a₂ := hd.squarefree_of_dvd h₂.1.1.1
    have hb₂ : Squarefree b₂ := hd.squarefree_of_dvd h₂.1.2.1
    have hpf_a : a₁.primeFactors = a₂.primeFactors := by
      ext q
      constructor <;> intro hq
      · have hqd : q ∈ d.primeFactors := Nat.primeFactors_mono h₁.1.1.1 hd.ne_zero hq
        have hq1 : q ∣ a₁ := Nat.dvd_of_mem_primeFactors hq
        have hfval := congrFun hfeq ⟨q, hqd⟩
        dsimp only [f] at hfval
        simp only [hq1, ↓reduceIte] at hfval
        have hq2 : q ∣ a₂ := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hfval
          split_ifs at hfval <;> omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hq2, ha₂.ne_zero⟩
      · have hqd : q ∈ d.primeFactors := Nat.primeFactors_mono h₂.1.1.1 hd.ne_zero hq
        have hq2 : q ∣ a₂ := Nat.dvd_of_mem_primeFactors hq
        have hfval := congrFun hfeq ⟨q, hqd⟩
        dsimp only [f] at hfval
        simp only [hq2, ↓reduceIte] at hfval
        have hq1 : q ∣ a₁ := by
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hfval
          split_ifs at hfval <;> omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hq1, ha₁.ne_zero⟩
    have hpf_b : b₁.primeFactors = b₂.primeFactors := by
      ext q
      constructor <;> intro hq
      · have hqd : q ∈ d.primeFactors := Nat.primeFactors_mono h₁.1.2.1 hd.ne_zero hq
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqb1 : q ∣ b₁ := Nat.dvd_of_mem_primeFactors hq
        have hfval := congrFun hfeq ⟨q, hqd⟩
        dsimp only [f] at hfval
        have hqb2 : q ∣ b₂ := by
          by_cases hqa1 : q ∣ a₁
          · simp only [hqa1, hqb1, ↓reduceIte] at hfval
            by_cases hqa2 : q ∣ a₂
            · simp only [hqa2, ↓reduceIte] at hfval
              by_contra hnot; simp only [hnot, ↓reduceIte] at hfval; omega
            · simp only [hqa2, ↓reduceIte] at hfval; omega
          · have hqa2 : ¬ q ∣ a₂ := by
              intro h; apply hqa1
              have : q ∈ a₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, h, ha₂.ne_zero⟩
              rw [← hpf_a] at this
              exact Nat.dvd_of_mem_primeFactors this
            have hq_lcm : q ∣ Nat.lcm a₂ b₂ := h₂.2 ▸ Nat.dvd_of_mem_primeFactors hqd
            have hq_mul : q ∣ a₂ * b₂ := dvd_trans hq_lcm (Nat.lcm_dvd_mul a₂ b₂)
            rcases hqprime.dvd_mul.mp hq_mul with h | h
            · exact absurd h hqa2
            · exact h
        exact Nat.mem_primeFactors.mpr ⟨hqprime, hqb2, hb₂.ne_zero⟩
      · have hqd : q ∈ d.primeFactors := Nat.primeFactors_mono h₂.1.2.1 hd.ne_zero hq
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqb2 : q ∣ b₂ := Nat.dvd_of_mem_primeFactors hq
        have hfval := congrFun hfeq ⟨q, hqd⟩
        dsimp only [f] at hfval
        have hqb1 : q ∣ b₁ := by
          by_cases hqa2 : q ∣ a₂
          · simp only [hqa2, hqb2, ↓reduceIte] at hfval
            by_cases hqa1 : q ∣ a₁
            · simp only [hqa1, ↓reduceIte] at hfval
              by_contra hnot; simp only [hnot, ↓reduceIte] at hfval; omega
            · simp only [hqa1, ↓reduceIte] at hfval; omega
          · have hqa1 : ¬ q ∣ a₁ := by
              intro h; apply hqa2
              have : q ∈ a₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, h, ha₁.ne_zero⟩
              rw [hpf_a] at this
              exact Nat.dvd_of_mem_primeFactors this
            have hq_lcm : q ∣ Nat.lcm a₁ b₁ := h₁.2 ▸ Nat.dvd_of_mem_primeFactors hqd
            have hq_mul : q ∣ a₁ * b₁ := dvd_trans hq_lcm (Nat.lcm_dvd_mul a₁ b₁)
            rcases hqprime.dvd_mul.mp hq_mul with h | h
            · exact absurd h hqa1
            · exact h
        exact Nat.mem_primeFactors.mpr ⟨hqprime, hqb1, hb₁.ne_zero⟩
    have ha_eq : a₁ = a₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree ha₁, ← Nat.prod_primeFactors_of_squarefree ha₂, hpf_a]
    have hb_eq : b₁ = b₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree hb₁, ← Nat.prod_primeFactors_of_squarefree hb₂, hpf_b]
    exact Prod.ext ha_eq hb_eq
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (d.primeFactors → Fin 3)).card := Finset.card_le_univ _
    _ = 3 ^ d.primeFactors.card := by simp

/-- Support and magnitude bounds for `lambdaSquared (selbergOptimalWeight s)`. -/
lemma lambdaSquared_optimal_bounds (s : SelbergSieve) {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (s.level ^ 2 < (d : ℝ) → BoundingSieve.lambdaSquared (selbergOptimalWeight s) d = 0) ∧
    |BoundingSieve.lambdaSquared (selbergOptimalWeight s) d| ≤ (3 : ℝ) ^ d.primeFactors.card := by
  let w := selbergOptimalWeight s
  constructor
  · intro hgt
    unfold BoundingSieve.lambdaSquared
    refine Finset.sum_eq_zero fun d₁ _ => Finset.sum_eq_zero fun d₂ _ => ?_
    split_ifs with hlcm
    · by_cases h1 : s.level < (d₁ : ℝ)
      · rw [selbergOptimalWeight_eq_zero_of_gt s h1, zero_mul]
      · by_cases h2 : s.level < (d₂ : ℝ)
        · rw [selbergOptimalWeight_eq_zero_of_gt s h2, mul_zero]
        · push Not at h1 h2
          exfalso
          have hdle : d ≤ d₁ * d₂ := by
            rw [hlcm]
            by_cases hmul0 : d₁ * d₂ = 0
            · rcases mul_eq_zero.mp hmul0 with rfl | rfl <;> simp
            · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hmul0) (Nat.lcm_dvd_mul d₁ d₂)
          have hdleR : (d : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) := by exact_mod_cast hdle
          have hsq : (d₁ : ℝ) * (d₂ : ℝ) ≤ s.level ^ 2 := by
            rw [sq]
            exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (le_trans (by norm_num) s.one_le_level)
          linarith
    · rfl
  · unfold BoundingSieve.lambdaSquared
    rw [← Finset.sum_product', ← Finset.sum_filter]
    calc |∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p => d = Nat.lcm p.1 p.2), w p.1 * w p.2|
        ≤ ∑ p ∈ (d.divisors ×ˢ d.divisors).filter (fun p => d = Nat.lcm p.1 p.2), |w p.1 * w p.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ (d.divisors ×ˢ d.divisors).filter (fun p => d = Nat.lcm p.1 p.2), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul]
          have h1 := abs_selbergOptimalWeight_le_one s p.1
          have h2 := abs_selbergOptimalWeight_le_one s p.2
          nlinarith [abs_nonneg (w p.1), abs_nonneg (w p.2)]
      _ = (((d.divisors ×ˢ d.divisors).filter (fun p => d = Nat.lcm p.1 p.2)).card : ℝ) := by simp
      _ ≤ (3 : ℝ) ^ d.primeFactors.card := by
          exact_mod_cast card_lcm_eq_le_three_pow (s.squarefree_of_dvd_prodPrimes hdP)

/-- **Selberg Upper Bound Theorem**:
For any `s : SelbergSieve`, letting `G = ∑_{l ∣ P, l ≤ level} s.selbergTerms l`:
`s.siftedSum ≤ s.totalMass / G + ∑_{d ∣ P, d ≤ level^2} 3^{ω(d)} * |s.rem d|`. -/
theorem selberg_upper_bound (s : SelbergSieve) :
    let G := ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l
    s.siftedSum ≤ s.totalMass / G +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
  intro G
  let w := selbergOptimalWeight s
  have hup := BoundingSieve.upperMoebius_lambdaSquared w (selbergOptimalWeight_one s)
  have hbase := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w) hup
  rw [mainSum_lambdaSquared_optimal s] at hbase
  have hG_eq : selbergG s = G := rfl
  rw [hG_eq, ← div_eq_mul_inv] at hbase
  have herr : s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| := by
    unfold BoundingSieve.errSum
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdP : d ∣ s.prodPrimes := (Nat.mem_divisors.mp hd).1
    have ⟨hzero, hbound⟩ := lambdaSquared_optimal_bounds s hdP
    by_cases hle : (d : ℝ) ≤ s.level ^ 2
    · simp only [hle, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    · simp only [hle, ↓reduceIte]
      rw [hzero (lt_of_not_ge hle), abs_zero, zero_mul]
  linarith

end SelbergUpperBound

/-! ### Section 4: Primorials, Harmonic Sums, Divisor-Power Sums, and 1D/2D `G` Lower Bounds -/

section GBounds

/-- Product of all primes `≤ u`. -/
def primorial (u : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 u).filter Nat.Prime, p

/-- Product of all primes `≤ u` not dividing `q`. -/
def primorialCoprime (q u : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 u).filter (fun p => p.Prime ∧ ¬ p ∣ q), p

/-- Squarefree radical `rad(n) = ∏_{p ∣ n} p`. -/
def radical (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Basic properties of a product of a finite set of distinct primes. -/
lemma prod_primes_props {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S ∧ 0 < ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsqS, hpfS, hposS⟩ := ih hS'
    have hprod : ∏ q ∈ insert p S, q = p * ∏ q ∈ S, q := Finset.prod_insert hpS
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS' q hqS)).mp hpq
      exact hpS (heq ▸ hqS)
    have hsq : Squarefree (∏ q ∈ insert p S, q) := by
      rw [hprod, Nat.squarefree_mul hcop]
      exact ⟨hp.squarefree, hsqS⟩
    have hpf : (∏ q ∈ insert p S, q).primeFactors = insert p S := by
      rw [hprod, Nat.primeFactors_mul hp.ne_zero hposS.ne', hp.primeFactors, hpfS]
      ext q; simp
    have hpos : 0 < ∏ q ∈ insert p S, q := by
      rw [hprod]
      exact Nat.mul_pos hp.pos hposS
    exact ⟨hsq, hpf, hpos⟩

lemma squarefree_primorial (u : ℕ) : Squarefree (primorial u) :=
  (prod_primes_props fun _ hp => (Finset.mem_filter.mp hp).2).1

lemma primeFactors_primorial (u : ℕ) :
    (primorial u).primeFactors = (Finset.Icc 2 u).filter Nat.Prime :=
  (prod_primes_props fun _ hp => (Finset.mem_filter.mp hp).2).2.1

lemma squarefree_primorialCoprime (q u : ℕ) : Squarefree (primorialCoprime q u) :=
  (prod_primes_props fun _ hp => (Finset.mem_filter.mp hp).2.1).1

lemma primeFactors_primorialCoprime (q u : ℕ) :
    (primorialCoprime q u).primeFactors = (Finset.Icc 2 u).filter (fun p => p.Prime ∧ ¬ p ∣ q) :=
  (prod_primes_props fun _ hp => (Finset.mem_filter.mp hp).2.1).2.1

lemma radical_props {n : ℕ} (hn : 0 < n) :
    radical n ∣ n ∧ radical n ≤ n ∧ Squarefree (radical n) ∧ (radical n).primeFactors = n.primeFactors := by
  have h1 : radical n ∣ n := Nat.prod_primeFactors_dvd n
  have h2 : radical n ≤ n := Nat.le_of_dvd hn h1
  have h3 := prod_primes_props (S := n.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  exact ⟨h1, h2, h3.1, h3.2.1⟩

lemma radical_dvd_primorialCoprime {n q u : ℕ} (hn : 0 < n) (hnu : n ≤ u) (hcop : Nat.Coprime n q) :
    radical n ∣ primorialCoprime q u := by
  unfold radical primorialCoprime
  refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hple : p ≤ u := le_trans (Nat.le_of_dvd hn hpn) hnu
  have hndvd : ¬ p ∣ q := by
    intro hpq
    exact hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn hpq)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hple⟩, hp_prime, hndvd⟩

/-- Lower bound on the harmonic sum: `log (u + 1) ≤ ∑_{n=1}^{u} 1 / n`. -/
lemma log_le_harmonic_sum (u : ℕ) :
    Real.log ((u : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ) := by
  induction u with
  | zero =>
    simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : u + 1 ∉ Finset.Icc 1 u := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
    have hu2 : (0 : ℝ) < (u : ℝ) + 2 := by positivity
    have hstep : Real.log ((u : ℝ) + 2) - Real.log ((u : ℝ) + 1) ≤ 1 / ((u : ℝ) + 1) := by
      rw [← Real.log_div hu2.ne' hu1.ne']
      calc Real.log (((u : ℝ) + 2) / ((u : ℝ) + 1))
          ≤ ((u : ℝ) + 2) / ((u : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hu2 hu1)
        _ = 1 / ((u : ℝ) + 1) := by field_simp [hu1.ne']; ring
    push_cast
    have hu_eq : (u : ℝ) + 1 + 1 = (u : ℝ) + 2 := by ring
    rw [hu_eq]
    linarith

/-- Upper bound on the harmonic sum: `∑_{n=1}^{u} 1 / n ≤ 1 + log u` for `1 ≤ u`. -/
lemma harmonic_sum_le_one_add_log {u : ℕ} (hu : 1 ≤ u) :
    ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (u : ℝ) := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hu1 : 1 ≤ u := by omega
      have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : u + 1 ∉ Finset.Icc 1 u := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hu1_pos : (0 : ℝ) < (u : ℝ) + 1 := by positivity
      have hstep : 1 / ((u : ℝ) + 1) ≤ Real.log ((u : ℝ) + 1) - Real.log (u : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hu1_pos)
        rw [Real.log_div hu_pos.ne' hu1_pos.ne'] at hlog
        have hEq : (u : ℝ) / ((u : ℝ) + 1) - 1 = -(1 / ((u : ℝ) + 1)) := by
          field_simp [hu1_pos.ne']; ring
        linarith
      push_cast
      linarith [ih hu1]

/-- Finite geometric series upper bound: `∑_{e=0}^{K-1} p^{-e} ≤ p / (p - 1)` for `p ≥ 2`. -/
lemma geom_sum_prime_range_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ e ∈ Finset.range K, (1 / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hne : (1 / (p : ℝ)) ≠ 1 := by
    intro h
    have : (1 : ℝ) = (p : ℝ) := by field_simp [hp0] at h; linarith
    linarith
  rw [geom_sum_eq hne K]
  have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
    linarith
  have hrew : ((1 / (p : ℝ)) ^ K - 1) / (1 / (p : ℝ) - 1) =
      (1 - (1 / (p : ℝ)) ^ K) / (1 - 1 / (p : ℝ)) := by
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [hrew]
  calc (1 - (1 / (p : ℝ)) ^ K) / (1 - 1 / (p : ℝ))
      ≤ 1 / (1 - 1 / (p : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hden)
        linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) K]
    _ = (p : ℝ) / ((p : ℝ) - 1) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]

/-- Finite geometric series starting at `e = 1`: `∑_{e=1}^{K} p^{-e} ≤ 1 / (p - 1)` for `p ≥ 2`. -/
lemma geom_sum_prime_Icc_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ e ∈ Finset.Icc 1 K, (1 / (p : ℝ)) ^ e ≤ 1 / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hshift : ∑ e ∈ Finset.Icc 1 K, (1 / (p : ℝ)) ^ e =
      (1 / (p : ℝ)) * ∑ j ∈ Finset.range K, (1 / (p : ℝ)) ^ j := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro e he; rw [Finset.mem_Icc] at he
      exact ⟨e - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rw [pow_succ']
  rw [hshift]
  calc (1 / (p : ℝ)) * ∑ j ∈ Finset.range K, (1 / (p : ℝ)) ^ j
      ≤ (1 / (p : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (geom_sum_prime_range_le hp K) (by positivity)
    _ = 1 / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0]

/-- 2D prime-power sum bound: for `p ≥ 3`,
`∑_{0 ≤ e₁, e₂ ≤ K, e₁ + e₂ ≥ 1} p^{-(e₁ + e₂)} ≤ 2 / (p - 2)`. -/
lemma geom_sum_prime_2d_le {p : ℕ} (hp : 3 ≤ p) (K : ℕ) :
    ∑ e ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun e => 1 ≤ e.1 + e.2),
        (1 / (p : ℝ)) ^ (e.1 + e.2) ≤ 2 / ((p : ℝ) - 2) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  let S := Finset.range (K + 1) ×ˢ Finset.range (K + 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun e => 1 ≤ e.1 + e.2)
    (fun e => (1 / (p : ℝ)) ^ (e.1 + e.2))
  have hzero : S.filter (fun e => ¬ 1 ≤ e.1 + e.2) = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, h⟩; omega
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hzero, Finset.sum_singleton] at hsplit
  simp only [add_zero, pow_zero] at hsplit
  have hfull : ∑ e ∈ S, (1 / (p : ℝ)) ^ (e.1 + e.2) =
      (∑ e ∈ Finset.range (K + 1), (1 / (p : ℝ)) ^ e) ^ 2 := by
    simp_rw [S, Finset.sum_product, pow_add, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hge := geom_sum_prime_range_le (show 2 ≤ p by omega) (K + 1)
  have hsum_nn : 0 ≤ ∑ e ∈ Finset.range (K + 1), (1 / (p : ℝ)) ^ e :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsq : (∑ e ∈ Finset.range (K + 1), (1 / (p : ℝ)) ^ e) ^ 2 ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
    pow_le_pow_left₀ hsum_nn hge 2
  have hdiff : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ 2 / ((p : ℝ) - 2) := by
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    rw [← sub_nonneg]
    have halg : 2 / ((p : ℝ) - 2) - (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1) =
        (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [halg]
    positivity
  linarith

/-- Divisor-power sum bound over squarefree divisors:
for every `m : ℕ`, `Y ≥ 1`, and squarefree `P`:
`∑_{d ∣ P, d ≤ Y} (m + 1)^ω(d) ≤ Y * (1 + log Y)^m`. -/
lemma sum_pow_primeFactors_le (m : ℕ) :
    ∀ {P Y : ℕ}, Squarefree P → 1 ≤ Y →
      ∑ d ∈ P.divisors.filter (· ≤ Y), ((m + 1 : ℕ) : ℝ) ^ d.primeFactors.card ≤
        (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ m := by
  induction m with
  | zero =>
    intro P Y hP hY
    simp only [Nat.zero_add, Nat.cast_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      pow_zero]
    have hsub : P.divisors.filter (· ≤ Y) ⊆ Finset.Icc 1 Y := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hdpos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hd.1.1)
      exact Finset.mem_Icc.mpr ⟨hdpos, hd.2⟩
    have hcard : (P.divisors.filter (· ≤ Y)).card ≤ Y := by
      calc (P.divisors.filter (· ≤ Y)).card ≤ (Finset.Icc 1 Y).card := Finset.card_le_card hsub
        _ = Y := by simp
    exact_mod_cast hcard
  | succ m ih =>
    intro P Y hP hY
    -- For squarefree `d`, `(m + 2)^ω(d) = ∑_{b ∣ d} (m + 1)^ω(b)`.
    have hbinom : ∀ d ∈ P.divisors.filter (· ≤ Y),
        ((m + 2 : ℕ) : ℝ) ^ d.primeFactors.card =
          ∑ b ∈ d.divisors, ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card := by
      intro d hd
      have hsq : Squarefree d := hP.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      rw [sum_divisors_eq_sum_powerset hsq]
      have hprod : ((m + 2 : ℕ) : ℝ) ^ d.primeFactors.card =
          ∏ _p ∈ d.primeFactors, (1 + ((m + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_const]
        congr 1; push_cast; ring
      rw [hprod, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hpf := (prod_subset_primeFactors_props hsq (Finset.mem_powerset.mp hT)).2.2.1
      rw [hpf, Finset.prod_const]
    rw [Finset.sum_congr rfl hbinom]
    -- Reindex pairs `(d, b)` with `b ∣ d ∣ P, d ≤ Y` via `(a, b) = (d / b, b)` with `a * b ≤ Y`.
    have hswap : ∑ d ∈ P.divisors.filter (· ≤ Y), ∑ b ∈ d.divisors, ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card ≤
        ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ P.divisors.filter (· ≤ Y / a), ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card := by
      have hL : ∑ d ∈ P.divisors.filter (· ≤ Y), ∑ b ∈ d.divisors, ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card =
          ∑ p ∈ (P.divisors.filter (· ≤ Y)).sigma (fun d => d.divisors),
            ((m + 1 : ℕ) : ℝ) ^ p.2.primeFactors.card :=
        (Finset.sum_sigma (P.divisors.filter (· ≤ Y)) (fun d => d.divisors)
          (fun p => ((m + 1 : ℕ) : ℝ) ^ p.2.primeFactors.card)).symm
      have hR : ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ P.divisors.filter (· ≤ Y / a),
            ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card =
          ∑ q ∈ (Finset.Icc 1 Y).sigma (fun a => P.divisors.filter (· ≤ Y / a)),
            ((m + 1 : ℕ) : ℝ) ^ q.2.primeFactors.card :=
        (Finset.sum_sigma (Finset.Icc 1 Y) (fun a => P.divisors.filter (· ≤ Y / a))
          (fun q => ((m + 1 : ℕ) : ℝ) ^ q.2.primeFactors.card)).symm
      rw [hL, hR]
      let f : Sigma (fun _ : ℕ => ℕ) → Sigma (fun _ : ℕ => ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
      have hinj : Set.InjOn f
          (((P.divisors.filter (· ≤ Y)).sigma (fun d => d.divisors) : Finset _) : Set _) := by
        intro ⟨d₁, b₁⟩ h₁ ⟨d₂, b₂⟩ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h₁ h₂
        simp only [f, Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hdiv, rfl⟩ := heq
        have hd : d₁ = d₂ := by
          calc d₁ = d₁ / b₁ * b₁ := (Nat.div_mul_cancel h₁.2.1).symm
            _ = d₂ / b₁ * b₁ := by rw [hdiv]
            _ = d₂ := Nat.div_mul_cancel h₂.2.1
        subst hd; rfl
      have hmap : ((P.divisors.filter (· ≤ Y)).sigma (fun d => d.divisors)).image f ⊆
          (Finset.Icc 1 Y).sigma (fun a => P.divisors.filter (· ≤ Y / a)) := by
        intro q hq
        obtain ⟨⟨d, b⟩, hdb, rfl⟩ := Finset.mem_image.mp hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, f] at hdb ⊢
        have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hdb.1.1.1)
        have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hdb.2.1 hd_pos
        have ha_pos : 1 ≤ d / b := Nat.div_pos (Nat.le_of_dvd hd_pos hdb.2.1) hb_pos
        have ha_le : d / b ≤ Y := le_trans (Nat.div_le_self d b) hdb.1.2
        have hmul : d / b * b = d := Nat.div_mul_cancel hdb.2.1
        have hb_le : b ≤ Y / (d / b) := (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm, hmul]; exact hdb.1.2)
        exact ⟨⟨ha_pos, ha_le⟩, ⟨dvd_trans hdb.2.1 hdb.1.1.1, hP.ne_zero⟩, hb_le⟩
      have hsum_img : ∑ p ∈ (P.divisors.filter (· ≤ Y)).sigma (fun d => d.divisors),
            ((m + 1 : ℕ) : ℝ) ^ p.2.primeFactors.card =
          ∑ q ∈ ((P.divisors.filter (· ≤ Y)).sigma (fun d => d.divisors)).image f,
            ((m + 1 : ℕ) : ℝ) ^ q.2.primeFactors.card := by
        rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ => by positivity
    have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
    calc ∑ d ∈ P.divisors.filter (· ≤ Y), ∑ b ∈ d.divisors, ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card
        ≤ ∑ a ∈ Finset.Icc 1 Y, ∑ b ∈ P.divisors.filter (· ≤ Y / a), ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card :=
          hswap
      _ ≤ ∑ a ∈ Finset.Icc 1 Y, ((Y : ℝ) / (a : ℝ)) * (1 + Real.log (Y : ℝ)) ^ m := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.mem_Icc] at ha
          have hYa : 1 ≤ Y / a := Nat.div_pos ha.2 ha.1
          have h1 := ih hP hYa
          have hYa_le : ((Y / a : ℕ) : ℝ) ≤ (Y : ℝ) / (a : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast ha.1 : (0 : ℝ) < a)]
            exact_mod_cast Nat.div_mul_le_self Y a
          have hlog_le : Real.log ((Y / a : ℕ) : ℝ) ≤ Real.log (Y : ℝ) :=
            Real.log_le_log (by exact_mod_cast hYa) (by exact_mod_cast Nat.div_le_self Y a)
          have hlogYa_nn : 0 ≤ Real.log ((Y / a : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hYa)
          calc ∑ b ∈ P.divisors.filter (· ≤ Y / a), ((m + 1 : ℕ) : ℝ) ^ b.primeFactors.card
              ≤ ((Y / a : ℕ) : ℝ) * (1 + Real.log ((Y / a : ℕ) : ℝ)) ^ m := h1
            _ ≤ ((Y : ℝ) / (a : ℝ)) * (1 + Real.log (Y : ℝ)) ^ m := by
                gcongr
      _ = (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ m * ∑ a ∈ Finset.Icc 1 Y, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ m * (1 + Real.log (Y : ℝ)) := by
          gcongr
          exact harmonic_sum_le_one_add_log hY
      _ = (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ (m + 1) := by ring

/-- Euler product formula for `φ(B) / B` over `ℝ`. -/
lemma totient_div_self_eq_prod {B : ℕ} (hB : 0 < B) :
    (Nat.totient B : ℝ) / (B : ℝ) =
      ∏ p ∈ B.primeFactors, ((p : ℝ) - 1) / (p : ℝ) := by
  have hQ := Nat.totient_eq_mul_prod_factors B
  have hR : (Nat.totient B : ℝ) = (B : ℝ) * ∏ p ∈ B.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hQ
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using this
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [hR, mul_div_cancel_left₀ _ hB0]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hp0]

/-- Lower bound for the coprime harmonic sum:
`(φ(B) / B) * ∑_{n=1}^{v} 1/n ≤ ∑_{1 ≤ r ≤ v, (r, B) = 1} 1/r`. -/
lemma coprime_harmonic_sum_ge {B : ℕ} (hB : 0 < B) (v : ℕ) :
    ((Nat.totient B : ℝ) / (B : ℝ)) * (∑ n ∈ Finset.Icc 1 v, (1 : ℝ) / (n : ℝ)) ≤
      ∑ r ∈ (Finset.Icc 1 v).filter (fun r => Nat.Coprime r B), (1 : ℝ) / (r : ℝ) := by
  have hphi_pos : (0 : ℝ) < (Nat.totient B : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hratio_pos : (0 : ℝ) < (Nat.totient B : ℝ) / (B : ℝ) := div_pos hphi_pos hB_pos
  -- Equivalently, prove `∑_{n ≤ v} 1/n ≤ (B / φ(B)) * ∑_{r ≤ v, (r, B) = 1} 1/r`.
  have hinv : ((Nat.totient B : ℝ) / (B : ℝ))⁻¹ =
      ∏ p ∈ B.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [totient_div_self_eq_prod hB, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => inv_div _ _
  suffices h : ∑ n ∈ Finset.Icc 1 v, (1 : ℝ) / (n : ℝ) ≤
      (∏ p ∈ B.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        ∑ r ∈ (Finset.Icc 1 v).filter (fun r => Nat.Coprime r B), (1 : ℝ) / (r : ℝ) by
    rw [← hinv] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hratio_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ hratio_pos.ne', one_mul] at hmul
  -- Expand `∏_{p ∈ B.primeFactors} ∑_{e ≤ v} p^{-e}` via `Finset.prod_univ_sum`.
  have hgeom : ∏ p ∈ B.primeFactors, (∑ e ∈ Finset.range (v + 1), (1 / (p : ℝ)) ^ e) ≤
      ∏ p ∈ B.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) (fun p hp => ?_)
    exact geom_sum_prime_range_le (Nat.prime_of_mem_primeFactors hp).two_le (v + 1)
  have hrsum_nn : 0 ≤ ∑ r ∈ (Finset.Icc 1 v).filter (fun r => Nat.Coprime r B), (1 : ℝ) / (r : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hgeom hrsum_nn)
  let I := Fintype.piFinset (fun _ : B.primeFactors => Finset.range (v + 1))
  let R := (Finset.Icc 1 v).filter (fun r => Nat.Coprime r B)
  have hexpand : (∏ p ∈ B.primeFactors, ∑ e ∈ Finset.range (v + 1), (1 / (p : ℝ)) ^ e) *
      ∑ r ∈ R, (1 : ℝ) / (r : ℝ) =
      ∑ x ∈ I ×ˢ R, (∏ p : B.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ (x.1 p)) * ((1 : ℝ) / (x.2 : ℝ)) := by
    have h1 : ∏ p ∈ B.primeFactors, ∑ e ∈ Finset.range (v + 1), (1 / (p : ℝ)) ^ e =
        ∏ p : B.primeFactors, ∑ e ∈ Finset.range (v + 1), (1 / ((p : ℕ) : ℝ)) ^ e :=
      (Finset.prod_coe_sort B.primeFactors _).symm
    rw [h1, Finset.prod_univ_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hexpand]
  -- Map each `n ∈ Icc 1 v` injectively to `(p ↦ n.factorization p, n / s)`.
  let sPart : ℕ → ℕ := fun n => ∏ p : B.primeFactors, (p : ℕ) ^ (n.factorization p)
  let mapN : ℕ → (B.primeFactors → ℕ) × ℕ := fun n =>
    (fun p => n.factorization p, n / sPart n)
  have hs_dvd : ∀ n ∈ Finset.Icc 1 v, sPart n ∣ n := by
    intro n hn
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    let g : ℕ →₀ ℕ := n.factorization.filter (· ∈ B.primeFactors)
    have hgle : g ≤ n.factorization := by
      intro p
      simp only [g, Finsupp.filter_apply]
      split_ifs <;> simp
    have hprod_eq : g.prod (· ^ ·) = sPart n := by
      dsimp only [sPart, g]
      rw [Finsupp.prod]
      conv_rhs => rw [Finset.prod_coe_sort B.primeFactors (fun p => p ^ (n.factorization p))]
      have hsub : (n.factorization.filter (· ∈ B.primeFactors)).support ⊆ B.primeFactors := by
        intro p hp
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hp
        split_ifs at hp with hmem
        · exact hmem
        · exact absurd rfl hp
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hmem : p ∈ B.primeFactors := hsub hp
        simp only [Finsupp.filter_apply, hmem, ↓reduceIte]
      · intro p hp hnot
        simp only [Finsupp.mem_support_iff, Finsupp.filter_apply, hp, ↓reduceIte, not_not] at hnot
        simp [hnot]
    rw [← hprod_eq]
    exact Nat.prod_pow_dvd_of_le_factorization hgle
  have hinj : Set.InjOn mapN ((Finset.Icc 1 v : Finset ℕ) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [mapN, Prod.mk.injEq] at heq
    obtain ⟨hf, hdiv⟩ := heq
    have hs_eq : sPart n₁ = sPart n₂ := by
      dsimp only [sPart]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [congrFun hf p]
    calc n₁ = sPart n₁ * (n₁ / sPart n₁) := (Nat.mul_div_cancel' (hs_dvd n₁ hn₁)).symm
      _ = sPart n₂ * (n₂ / sPart n₂) := by rw [hdiv, hs_eq]
      _ = n₂ := Nat.mul_div_cancel' (hs_dvd n₂ hn₂)
  have hmap : (Finset.Icc 1 v).image mapN ⊆ I ×ˢ R := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hn_Icc := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hs_pos : 0 < sPart n :=
      Finset.prod_pos fun p _ => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
    have hmul : sPart n * (n / sPart n) = n := Nat.mul_div_cancel' (hs_dvd n hn)
    have hr_pos : 1 ≤ n / sPart n := Nat.div_pos (Nat.le_of_dvd (by omega) (hs_dvd n hn)) hs_pos
    have hr_le : n / sPart n ≤ v := le_trans (Nat.div_le_self n _) hn_Icc.2
    have hcop_r : Nat.Coprime (n / sPart n) B := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd (n / sPart n) B).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp_r : p ∣ n / sPart n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp_B : p ∣ B := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hp_mem : p ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_B, hB.ne'⟩
      have hpow_dvd_s : p ^ (n.factorization p) ∣ sPart n :=
        Finset.dvd_prod_of_mem (fun q : B.primeFactors => (q : ℕ) ^ (n.factorization q))
          (Finset.mem_univ ⟨p, hp_mem⟩)
      have hpow_succ : p ^ (n.factorization p + 1) ∣ n :=
        calc p ^ (n.factorization p + 1) = p ^ (n.factorization p) * p := pow_succ _ _
          _ ∣ sPart n * (n / sPart n) := mul_dvd_mul hpow_dvd_s hp_r
          _ = n := hmul
      have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hpow_succ
      omega
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hcop_r⟩⟩
    refine Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr ?_
    dsimp only [mapN]
    have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hpow_le : (p : ℕ) ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have h2pow : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have h2p : 2 ^ (n.factorization p) ≤ (p : ℕ) ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp_prime.two_le _
    omega
  have hval : ∑ n ∈ Finset.Icc 1 v, (1 : ℝ) / (n : ℝ) =
      ∑ x ∈ (Finset.Icc 1 v).image mapN,
        (∏ p : B.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ (x.1 p)) * ((1 : ℝ) / (x.2 : ℝ)) := by
    rw [Finset.sum_image (fun n₁ hn₁ n₂ hn₂ h => hinj hn₁ hn₂ h)]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmul : (sPart n : ℝ) * ((n / sPart n : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (hs_dvd n hn)
    have hs_cast : (∏ p : B.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ (n.factorization p)) =
        (1 : ℝ) / (sPart n : ℝ) := by
      dsimp only [sPart]
      rw [one_div, Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [one_div, inv_pow, Nat.cast_pow]
    dsimp only [mapN]
    rw [hs_cast, one_div_mul_one_div, hmul]
  rw [hval]
  exact Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/-- **1D Selberg `G` Lower Bound**:
For any real `y ≥ 1`, with `u = ⌊y⌋₊` and `P = primorial u`:
`Real.log y ≤ ∑_{d ∣ P, d ≤ y} ∏_{p ∣ d} 1 / (p - 1)`. -/
theorem selberg_G_lower_1d {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤
      ∑ d ∈ (primorial ⌊y⌋₊).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
  let u := ⌊y⌋₊
  let P := primorial u
  have hP : Squarefree P := squarefree_primorial u
  have hfilt : P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y) = P.divisors.filter (· ≤ u) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hle⟩; exact ⟨hd, Nat.le_floor hle⟩
    · rintro ⟨hd, hle⟩
      exact ⟨hd, le_trans (by exact_mod_cast hle) (Nat.floor_le (by linarith))⟩
  rw [hfilt]
  -- Step 1: `log y ≤ log (u + 1) ≤ ∑_{n=1}^{u} 1 / n`.
  have hlog : Real.log y ≤ ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ) := by
    calc Real.log y ≤ Real.log ((u : ℝ) + 1) :=
          Real.log_le_log (by linarith) (le_of_lt (Nat.lt_floor_add_one y))
      _ ≤ ∑ n ∈ Finset.Icc 1 u, (1 : ℝ) / (n : ℝ) := log_le_harmonic_sum u
  -- Step 2: Group `Finset.Icc 1 u` by `radical n ∈ P.divisors.filter (· ≤ u)`.
  have hmaps : ∀ n ∈ Finset.Icc 1 u, radical n ∈ P.divisors.filter (· ≤ u) := by
    intro n hn
    have hn_Icc := Finset.mem_Icc.mp hn
    have hrad := radical_props (show 0 < n by omega)
    have hdvd : radical n ∣ P := by
      have := radical_dvd_primorialCoprime (q := 1) (show 0 < n by omega) hn_Icc.2
        (Nat.coprime_one_right n)
      have hPeq : primorialCoprime 1 u = P := by
        dsimp only [P]
        unfold primorialCoprime primorial
        congr 1; ext p; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h2.not_dvd_one⟩⟩
      rwa [hPeq] at this
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hP.ne_zero⟩, le_trans hrad.2.1 hn_Icc.2⟩
  refine le_trans hlog ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hsqd : Squarefree d := hP.squarefree_of_dvd hdP
  -- Bound each fiber `rad n = d` by `∏_{p ∈ d.primeFactors} ∑_{e=1}^{u} p^{-e} ≤ ∏ 1/(p-1)`.
  have hgeom : ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 u, (1 / (p : ℝ)) ^ e) ≤
      ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (fun p hp => ?_)
    exact geom_sum_prime_Icc_le (Nat.prime_of_mem_primeFactors hp).two_le u
  refine le_trans ?_ hgeom
  let F := (Finset.Icc 1 u).filter (fun n => radical n = d)
  let I := Fintype.piFinset (fun _ : d.primeFactors => Finset.Icc 1 u)
  have hexp : ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.Icc 1 u, (1 / (p : ℝ)) ^ e) =
      ∑ f ∈ I, ∏ p : d.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ (f p) := by
    rw [← Finset.prod_coe_sort d.primeFactors _, Finset.prod_univ_sum]
  rw [hexp]
  let mapF : ℕ → (d.primeFactors → ℕ) := fun n p => n.factorization p
  have hinj : Set.InjOn mapF (F : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hpf₁ : n₁.primeFactors = d.primeFactors := by
      rw [← hn₁.2, (radical_props (show 0 < n₁ by omega)).2.2.2]
    have hpf₂ : n₂.primeFactors = d.primeFactors := by
      rw [← hn₂.2, (radical_props (show 0 < n₂ by omega)).2.2.2]
    have h1 := Nat.prod_factorization_pow_eq_self (show n₁ ≠ 0 by omega)
    have h2 := Nat.prod_factorization_pow_eq_self (show n₂ ≠ 0 by omega)
    rw [Finsupp.prod, Nat.support_factorization, hpf₁] at h1
    rw [Finsupp.prod, Nat.support_factorization, hpf₂] at h2
    rw [← h1, ← h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hval := congrFun heq ⟨p, hp⟩
    dsimp only [mapF] at hval
    rw [hval]
  have hsub : F.image mapF ⊆ I := by
    intro f hf
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hf
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
    have hpf : n.primeFactors = d.primeFactors := by
      rw [← hn.2, (radical_props (show 0 < n by omega)).2.2.2]
    refine Fintype.mem_piFinset.mpr fun p => Finset.mem_Icc.mpr ?_
    have hp_mem : (p : ℕ) ∈ n.primeFactors := hpf.symm ▸ p.2
    have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hge1 : 1 ≤ n.factorization p := by
      have hne0 : n.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp_mem
      omega
    have hle : n.factorization p ≤ u := by
      have hpow_le : (p : ℕ) ^ (n.factorization p) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2pow : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
      have h2p : 2 ^ (n.factorization p) ≤ (p : ℕ) ^ (n.factorization p) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      omega
    exact ⟨hge1, hle⟩
  have hval : ∑ n ∈ F, (1 : ℝ) / (n : ℝ) =
      ∑ f ∈ F.image mapF, ∏ p : d.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ (f p) := by
    rw [Finset.sum_image (fun n₁ hn₁ n₂ hn₂ h => hinj hn₁ hn₂ h)]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
    have hpf : n.primeFactors = d.primeFactors := by
      rw [← hn.2, (radical_props (show 0 < n by omega)).2.2.2]
    have hprod := Nat.prod_factorization_pow_eq_self (show n ≠ 0 by omega)
    rw [Finsupp.prod, Nat.support_factorization, hpf] at hprod
    have hprodR : (n : ℝ) = ∏ p : d.primeFactors, ((p : ℕ) : ℝ) ^ (n.factorization p) := by
      have h1 : (n : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (n.factorization p) := by
        conv_lhs => rw [← hprod]
        push_cast; rfl
      rw [h1, ← Finset.prod_coe_sort d.primeFactors (fun p => (p : ℝ) ^ (n.factorization p))]
    rw [hprodR]
    simp_rw [mapF, one_div, inv_pow, Finset.prod_inv_distrib]
  rw [hval]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => by positivity

/-- **2D Selberg `G` Lower Bound (with excluded primes `p ∣ q₁`)**:
For any `y ≥ 1`, `0 < M`, `0 < q₁`, with `u = ⌊y⌋₊`, `P = primorialCoprime q₁ u`,
and `g₂(d) = ∏_{p ∣ d} (if p ∣ M ∨ p = 2 then 1/(p - 1) else 2/(p - 2))`:
`(1/8) * (φ(q₁) / q₁) * (∏_{p ∣ M * q₁, p > 2} (p - 2)/(p - 1)) * (log y)^2 ≤ ∑_{d ∣ P, d ≤ y} g₂(d)`. -/
theorem selberg_G_lower_2d_coprime {y : ℝ} (hy : 1 ≤ y) {M q₁ : ℕ} (hM : 0 < M) (hq₁ : 0 < q₁) :
    (1 / 8 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
        (∏ p ∈ (M * q₁).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        (Real.log y) ^ 2 ≤
      ∑ d ∈ (primorialCoprime q₁ ⌊y⌋₊).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        ∏ p ∈ d.primeFactors,
          if p ∣ M ∨ p = 2 then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := by
  let u := ⌊y⌋₊
  let v := Nat.sqrt u
  let P := primorialCoprime q₁ u
  have hP : Squarefree P := squarefree_primorialCoprime q₁ u
  have hfilt : P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y) = P.divisors.filter (· ≤ u) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hle⟩; exact ⟨hd, Nat.le_floor hle⟩
    · rintro ⟨hd, hle⟩
      exact ⟨hd, le_trans (by exact_mod_cast hle) (Nat.floor_le (by linarith))⟩
  rw [hfilt]
  -- Step 1: `(1/4) * (log y)^2 ≤ (log (v + 1))^2`.
  have hlog_v : Real.log y / 2 ≤ Real.log ((v : ℝ) + 1) := by
    have hsq_gt : y < ((v : ℝ) + 1) ^ 2 := by
      have h1 : u + 1 ≤ (v + 1) * (v + 1) := Nat.succ_le_of_lt (Nat.lt_succ_sqrt u)
      have h2 : (u : ℝ) + 1 ≤ ((v : ℝ) + 1) ^ 2 := by
        rw [sq]; exact_mod_cast h1
      exact lt_of_lt_of_le (Nat.lt_floor_add_one y) h2
    have hlog := Real.log_le_log (by linarith) (le_of_lt hsq_gt)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog_sq : (1 / 4 : ℝ) * (Real.log y) ^ 2 ≤ (Real.log ((v : ℝ) + 1)) ^ 2 := by
    have h := pow_le_pow_left₀ (by linarith) hlog_v 2
    linarith [show (Real.log y / 2) ^ 2 = (1 / 4 : ℝ) * (Real.log y) ^ 2 by ring]
  -- Step 2: Euler factor comparison `φ(2Mq₁)/(2Mq₁) ≥ (1/2) * ∏_{p ∣ Mq₁, p > 2} (p - 2)/(p - 1)`.
  have h2Mq_pos : 0 < 2 * M * q₁ := by positivity
  have heuler : (1 / 2 : ℝ) *
      (∏ p ∈ (M * q₁).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) ≤
      (Nat.totient (2 * M * q₁) : ℝ) / ((2 * M * q₁ : ℕ) : ℝ) := by
    rw [totient_div_self_eq_prod h2Mq_pos]
    have h2mem : 2 ∈ (2 * M * q₁).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, h2Mq_pos.ne'⟩
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 M) q₁
    rw [← Finset.mul_prod_erase _ _ h2mem]
    have h2val : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h2val]
    have herase : (2 * M * q₁).primeFactors.erase 2 = (M * q₁).primeFactors.filter (2 < ·) := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
        mul_eq_zero, not_or]
      constructor
      · rintro ⟨hp2, hp, hdvd, _, _⟩
        have hp_gt : 2 < p := by have := hp.two_le; omega
        have hdvd' : p ∣ M * q₁ := by
          have hmul : 2 * M * q₁ = 2 * (M * q₁) := by ring
          rw [hmul] at hdvd
          rcases hp.dvd_mul.mp hdvd with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
          · exact h
        exact ⟨⟨hp, hdvd', hM.ne', hq₁.ne'⟩, hp_gt⟩
      · rintro ⟨⟨hp, hdvd, _, _⟩, hp_gt⟩
        exact ⟨by omega, hp, dvd_trans hdvd ⟨2, by ring⟩, ⟨by omega, hM.ne'⟩, hq₁.ne'⟩
    rw [herase]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  -- Step 3: Combine with `coprime_harmonic_sum_ge` for `q₁` and `2 * M * q₁`.
  let Aset := (Finset.Icc 1 v).filter (fun a => Nat.Coprime a q₁)
  let Bset := (Finset.Icc 1 v).filter (fun b => Nat.Coprime b (2 * M * q₁))
  have hA_ge : ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) * Real.log ((v : ℝ) + 1) ≤
      ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (log_le_harmonic_sum v) (by positivity))
      (coprime_harmonic_sum_ge hq₁ v)
  have hB_ge : ((Nat.totient (2 * M * q₁) : ℝ) / ((2 * M * q₁ : ℕ) : ℝ)) * Real.log ((v : ℝ) + 1) ≤
      ∑ b ∈ Bset, (1 : ℝ) / (b : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (log_le_harmonic_sum v) (by positivity))
      (coprime_harmonic_sum_ge h2Mq_pos v)
  have hlogv_nn : 0 ≤ Real.log ((v : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) v])
  have hprod_ge : (1 / 8 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
      (∏ p ∈ (M * q₁).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      (Real.log y) ^ 2 ≤
      (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) := by
    have hprod_nn : 0 ≤ ∏ p ∈ (M * q₁).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    calc (1 / 8 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
          (∏ p ∈ (M * q₁).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
          (Real.log y) ^ 2
        = ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
          ((1 / 2 : ℝ) * ∏ p ∈ (M * q₁).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
          ((1 / 4 : ℝ) * (Real.log y) ^ 2) := by ring
      _ ≤ ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
          ((Nat.totient (2 * M * q₁) : ℝ) / ((2 * M * q₁ : ℕ) : ℝ)) *
          (Real.log ((v : ℝ) + 1)) ^ 2 := by
          gcongr
      _ = (((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) * Real.log ((v : ℝ) + 1)) *
          (((Nat.totient (2 * M * q₁) : ℝ) / ((2 * M * q₁ : ℕ) : ℝ)) * Real.log ((v : ℝ) + 1)) := by
          ring
      _ ≤ (∑ a ∈ Aset, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ Bset, (1 : ℝ) / (b : ℝ)) := by
          gcongr
  refine le_trans hprod_ge ?_
  -- Step 4: Group `(a, b) ∈ Aset ×ˢ Bset` by `d = radical (a * b) ∈ P.divisors.filter (· ≤ u)`.
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ ab ∈ Aset ×ˢ Bset, radical (ab.1 * ab.2) ∈ P.divisors.filter (· ≤ u) := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Aset, Bset, Finset.mem_filter, Finset.mem_Icc] at hab
    have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    have hab_le : a * b ≤ u := le_trans (Nat.mul_le_mul hab.1.1.2 hab.2.1.2) (Nat.sqrt_le u)
    have hcop_b : Nat.Coprime b q₁ := hab.2.2.coprime_dvd_right (dvd_mul_left q₁ (2 * M))
    have hcop_ab : Nat.Coprime (a * b) q₁ := hab.1.2.mul_left hcop_b
    have hrad := radical_props hab_pos
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨radical_dvd_primorialCoprime hab_pos hab_le hcop_ab, hP.ne_zero⟩,
       le_trans hrad.2.1 hab_le⟩
  have hrew : ∑ ab ∈ Aset ×ˢ Bset, (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) =
      ∑ ab ∈ Aset ×ˢ Bset, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun ab _ => by push_cast; ring
  rw [hrew, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd => ?_
  -- For each `d ∈ P.divisors.filter (· ≤ u)`, bound the fiber sum by `g₂ d`.
  let Ip : ℕ → Finset (ℕ × ℕ) := fun p =>
    if p ∣ M ∨ p = 2 then
      (Finset.Icc 1 u).image (fun e => (e, 0))
    else
      (Finset.range (u + 1) ×ˢ Finset.range (u + 1)).filter (fun e => 1 ≤ e.1 + e.2)
  have hIp_bound : ∀ p ∈ d.primeFactors,
      ∑ e ∈ Ip p, (1 / (p : ℝ)) ^ (e.1 + e.2) ≤
        if p ∣ M ∨ p = 2 then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    dsimp only [Ip]
    split_ifs with hbad
    · rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      simp only [add_zero]
      exact geom_sum_prime_Icc_le hp_prime.two_le u
    · push Not at hbad
      have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
      exact geom_sum_prime_2d_le hp3 u
  have hprod_bound : ∏ p ∈ d.primeFactors, (∑ e ∈ Ip p, (1 / (p : ℝ)) ^ (e.1 + e.2)) ≤
      ∏ p ∈ d.primeFactors,
        if p ∣ M ∨ p = 2 then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) :=
    Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hIp_bound
  refine le_trans ?_ hprod_bound
  let Fib := (Aset ×ˢ Bset).filter (fun ab => radical (ab.1 * ab.2) = d)
  let PiSet := Fintype.piFinset (fun p : d.primeFactors => Ip p)
  have hexp : ∏ p ∈ d.primeFactors, (∑ e ∈ Ip p, (1 / (p : ℝ)) ^ (e.1 + e.2)) =
      ∑ f ∈ PiSet, ∏ p : d.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ ((f p).1 + (f p).2) := by
    rw [← Finset.prod_coe_sort d.primeFactors _, Finset.prod_univ_sum]
  rw [hexp]
  let mapAB : ℕ × ℕ → (d.primeFactors → ℕ × ℕ) := fun ab p =>
    (ab.1.factorization p, ab.2.factorization p)
  have hinj : Set.InjOn mapAB (Fib : Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Fib, Finset.mem_filter, Finset.mem_product, Aset, Bset,
      Finset.mem_Icc] at h₁ h₂
    have ha₁0 : a₁ ≠ 0 := by omega
    have hb₁0 : b₁ ≠ 0 := by omega
    have ha₂0 : a₂ ≠ 0 := by omega
    have hb₂0 : b₂ ≠ 0 := by omega
    have hpf₁ : (a₁ * b₁).primeFactors = d.primeFactors := by
      rw [← h₁.2, (radical_props (Nat.mul_pos (by omega) (by omega))).2.2.2]
    have hpf₂ : (a₂ * b₂).primeFactors = d.primeFactors := by
      rw [← h₂.2, (radical_props (Nat.mul_pos (by omega) (by omega))).2.2.2]
    have hsub_a₁ : a₁.primeFactors ⊆ d.primeFactors := by
      rw [← hpf₁, Nat.primeFactors_mul ha₁0 hb₁0]; exact Finset.subset_union_left
    have hsub_b₁ : b₁.primeFactors ⊆ d.primeFactors := by
      rw [← hpf₁, Nat.primeFactors_mul ha₁0 hb₁0]; exact Finset.subset_union_right
    have hsub_a₂ : a₂.primeFactors ⊆ d.primeFactors := by
      rw [← hpf₂, Nat.primeFactors_mul ha₂0 hb₂0]; exact Finset.subset_union_left
    have hsub_b₂ : b₂.primeFactors ⊆ d.primeFactors := by
      rw [← hpf₂, Nat.primeFactors_mul ha₂0 hb₂0]; exact Finset.subset_union_right
    have ha_eq : a₁ = a₂ := by
      have hpa₁ := Nat.prod_factorization_pow_eq_self ha₁0
      have hpa₂ := Nat.prod_factorization_pow_eq_self ha₂0
      rw [Finsupp.prod, Nat.support_factorization] at hpa₁ hpa₂
      rw [← hpa₁, ← hpa₂]
      rw [Finset.prod_subset hsub_a₁ (fun p _ hnot => by
            have : a₁.factorization p = 0 := by
              rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
            simp [this]),
          Finset.prod_subset hsub_a₂ (fun p _ hnot => by
            have : a₂.factorization p = 0 := by
              rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
            simp [this])]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hval := congrArg Prod.fst (congrFun heq ⟨p, hp⟩)
      dsimp only [mapAB] at hval
      rw [hval]
    have hb_eq : b₁ = b₂ := by
      have hpb₁ := Nat.prod_factorization_pow_eq_self hb₁0
      have hpb₂ := Nat.prod_factorization_pow_eq_self hb₂0
      rw [Finsupp.prod, Nat.support_factorization] at hpb₁ hpb₂
      rw [← hpb₁, ← hpb₂]
      rw [Finset.prod_subset hsub_b₁ (fun p _ hnot => by
            have : b₁.factorization p = 0 := by
              rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
            simp [this]),
          Finset.prod_subset hsub_b₂ (fun p _ hnot => by
            have : b₂.factorization p = 0 := by
              rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
            simp [this])]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hval := congrArg Prod.snd (congrFun heq ⟨p, hp⟩)
      dsimp only [mapAB] at hval
      rw [hval]
    exact Prod.ext ha_eq hb_eq
  have hsub : Fib.image mapAB ⊆ PiSet := by
    intro f hf
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hf
    simp only [Fib, Finset.mem_filter, Finset.mem_product, Aset, Bset, Finset.mem_Icc] at hab
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hab_le : a * b ≤ u := le_trans (Nat.mul_le_mul hab.1.1.1.2 hab.1.2.1.2) (Nat.sqrt_le u)
    have hpf : (a * b).primeFactors = d.primeFactors := by
      rw [← hab.2, (radical_props (Nat.mul_pos (by omega) (by omega))).2.2.2]
    refine Fintype.mem_piFinset.mpr fun p => ?_
    have hp_prime : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_ab : (p : ℕ) ∈ (a * b).primeFactors := hpf.symm ▸ p.2
    have hsum_pos : 1 ≤ a.factorization p + b.factorization p := by
      have hne0 : (a * b).factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp_ab
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hne0
      omega
    have ha_le : a.factorization p ≤ u := by
      have h1 : (p : ℕ) ^ (a.factorization p) ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)
      have h2 : a.factorization p < 2 ^ (a.factorization p) := Nat.lt_two_pow_self
      have h3 : 2 ^ (a.factorization p) ≤ (p : ℕ) ^ (a.factorization p) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      have ha_u : a ≤ u := le_trans (Nat.le_mul_of_pos_right a (by omega : 0 < b)) hab_le
      omega
    have hb_le : b.factorization p ≤ u := by
      have h1 : (p : ℕ) ^ (b.factorization p) ≤ b := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b p)
      have h2 : b.factorization p < 2 ^ (b.factorization p) := Nat.lt_two_pow_self
      have h3 : 2 ^ (b.factorization p) ≤ (p : ℕ) ^ (b.factorization p) :=
        Nat.pow_le_pow_left hp_prime.two_le _
      have hb_u : b ≤ u := le_trans (Nat.le_mul_of_pos_left b (by omega : 0 < a)) hab_le
      omega
    dsimp only [Ip, mapAB]
    split_ifs with hbad
    · have hp_dvd_2Mq : (p : ℕ) ∣ 2 * M * q₁ := by
        rcases hbad with hpM | hp2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpM 2) q₁
        · rw [hp2]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 M) q₁
      have hp_ndvd_b : ¬ (p : ℕ) ∣ b := by
        intro hpb
        exact hp_prime.not_dvd_one (hab.1.2.2 ▸ Nat.dvd_gcd hpb hp_dvd_2Mq)
      have hb_zero : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_b
      rw [hb_zero]
      exact Finset.mem_image.mpr ⟨a.factorization p, Finset.mem_Icc.mpr ⟨by omega, ha_le⟩, rfl⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
         hsum_pos⟩
  have hval : ∑ ab ∈ Fib, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) =
      ∑ f ∈ Fib.image mapAB, ∏ p : d.primeFactors, (1 / ((p : ℕ) : ℝ)) ^ ((f p).1 + (f p).2) := by
    rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    simp only [Fib, Finset.mem_filter, Finset.mem_product, Aset, Bset, Finset.mem_Icc] at hab
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hpf : (a * b).primeFactors = d.primeFactors := by
      rw [← hab.2, (radical_props (Nat.mul_pos (by omega) (by omega))).2.2.2]
    have hprod := Nat.prod_factorization_pow_eq_self (mul_ne_zero ha0 hb0)
    rw [Finsupp.prod, Nat.support_factorization, hpf] at hprod
    have hprodR : ((a * b : ℕ) : ℝ) =
        ∏ p : d.primeFactors, ((p : ℕ) : ℝ) ^ (a.factorization p + b.factorization p) := by
      rw [← hprod, ← Finset.prod_coe_sort d.primeFactors _]
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
    rw [hprodR]
    simp_rw [mapAB, one_div, inv_pow, Finset.prod_inv_distrib]
  rw [hval]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => by positivity

/-- **2D Selberg `G` Lower Bound** (`q₁ = 1` specialization):
For `y ≥ 1`, `0 < M`, with `u = ⌊y⌋₊`, `P = primorial u`:
`(1/8) * (∏_{p ∣ M, p > 2} (p - 2)/(p - 1)) * (log y)^2 ≤ ∑_{d ∣ P, d ≤ y} g₂(d)`. -/
theorem selberg_G_lower_2d {y : ℝ} (hy : 1 ≤ y) {M : ℕ} (hM : 0 < M) :
    (1 / 8 : ℝ) *
        (∏ p ∈ M.primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        (Real.log y) ^ 2 ≤
      ∑ d ∈ (primorial ⌊y⌋₊).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
        ∏ p ∈ d.primeFactors,
          if p ∣ M ∨ p = 2 then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := by
  have h := selberg_G_lower_2d_coprime hy hM Nat.one_pos
  have hPeq : primorialCoprime 1 ⌊y⌋₊ = primorial ⌊y⌋₊ := by
    unfold primorialCoprime primorial
    congr 1; ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, h2.not_dvd_one⟩⟩
  simpa [hPeq, Nat.totient_one] using h

end GBounds

/-! ### Section 5: Ready-to-Call Concrete Sieve Bounds (1D Rough Count & 2D Twin Linear Sieve) -/

section ConcreteSieves

/-- Multiplicative arithmetic function `n ↦ 1 / n` (with `0 ↦ 0`). -/
noncomputable def invNatArith : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (1 : ℝ) / (n : ℝ)
  map_zero' := by simp

lemma invNatArith_isMultiplicative : invNatArith.IsMultiplicative := by
  refine ⟨by simp [invNatArith], fun {a b} _ => ?_⟩
  by_cases ha : a = 0
  · simp [ha, invNatArith]
  · by_cases hb : b = 0
    · simp [hb, invNatArith]
    · simp [invNatArith, ha, hb, mul_comm]

/-- Elementary interval residue counting bound:
for any `A ≤ B`, `0 < m`, `r < m`:
`| #{ℓ ∈ (A, B] | ℓ % m = r} - (B - A) / m | ≤ 1`. -/
lemma card_Ioc_mod_eq {A B m r : ℕ} (hAB : A ≤ B) (hm : 0 < m) (hr : r < m) :
    |(((Finset.Ioc A B).filter (fun ℓ => ℓ % m = r)).card : ℝ) -
      ((B - A : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  -- Block lemma: every interval `(C, C + m]` contains exactly 1 element `≡ r [MOD m]`.
  have hblock : ∀ C : ℕ, ((Finset.Ioc C (C + m)).filter (fun ℓ => ℓ % m = r)).card = 1 := by
    intro C
    let k := (r + m - (C + 1) % m) % m
    let ℓ₀ := C + 1 + k
    have hk_lt : k < m := Nat.mod_lt _ hm
    have hℓ₀_mem : ℓ₀ ∈ (Finset.Ioc C (C + m)).filter (fun ℓ => ℓ % m = r) := by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hc_lt : (C + 1) % m < m := Nat.mod_lt _ hm
      have hmod : ℓ₀ % m = ((C + 1) % m + (r + m - (C + 1) % m)) % m := by
        dsimp only [ℓ₀, k]
        rw [Nat.add_mod (C + 1), Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod ((C + 1) % m), Nat.mod_mod]
      rw [hmod]
      have hadd : (C + 1) % m + (r + m - (C + 1) % m) = r + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hsing : (Finset.Ioc C (C + m)).filter (fun ℓ => ℓ % m = r) = {ℓ₀} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hmod⟩
        have hℓ₀_Ioc := Finset.mem_filter.mp hℓ₀_mem
        have hℓ₀_bounds := Finset.mem_Ioc.mp hℓ₀_Ioc.1
        have hℓ₀_mod := hℓ₀_Ioc.2
        have hd1 : ℓ = m * (ℓ / m) + r := by rw [← hmod]; exact (Nat.div_add_mod ℓ m).symm
        have hd2 : ℓ₀ = m * (ℓ₀ / m) + r := by rw [← hℓ₀_mod]; exact (Nat.div_add_mod ℓ₀ m).symm
        have hq : ℓ / m = ℓ₀ / m := by nlinarith
        rw [hd1, hd2, hq]
      · rintro rfl
        have := Finset.mem_filter.mp hℓ₀_mem
        exact ⟨Finset.mem_Ioc.mp this.1, this.2⟩
    rw [hsing, Finset.card_singleton]
  -- Multi-block lemma: `(A, A + q * m]` contains exactly `q` elements `≡ r [MOD m]`.
  have hblocks : ∀ q : ℕ, ((Finset.Ioc A (A + q * m)).filter (fun ℓ => ℓ % m = r)).card = q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Ioc A (A + (q + 1) * m) =
          Finset.Ioc A (A + q * m) ∪ Finset.Ioc (A + q * m) (A + q * m + m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_union]
        have : A + (q + 1) * m = A + q * m + m := by ring
        omega
      have hdisj : Disjoint ((Finset.Ioc A (A + q * m)).filter (fun ℓ => ℓ % m = r))
          ((Finset.Ioc (A + q * m) (A + q * m + m)).filter (fun ℓ => ℓ % m = r)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblock]
  let q := (B - A) / m
  let rem := (B - A) % m
  have hrem_lt : rem < m := Nat.mod_lt _ hm
  have hBA : B - A = q * m + rem := by
    dsimp only [q, rem]; rw [mul_comm]; exact (Nat.div_add_mod (B - A) m).symm
  have hsplit : Finset.Ioc A B = Finset.Ioc A (A + q * m) ∪ Finset.Ioc (A + q * m) B := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Ioc A (A + q * m)).filter (fun ℓ => ℓ % m = r))
      ((Finset.Ioc (A + q * m) B).filter (fun ℓ => ℓ % m = r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
    omega
  have htail_le : ((Finset.Ioc (A + q * m) B).filter (fun ℓ => ℓ % m = r)).card ≤ 1 := by
    calc ((Finset.Ioc (A + q * m) B).filter (fun ℓ => ℓ % m = r)).card
        ≤ ((Finset.Ioc (A + q * m) (A + q * m + m)).filter (fun ℓ => ℓ % m = r)).card := by
          refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
          intro x hx; rw [Finset.mem_Ioc] at hx ⊢; omega
      _ = 1 := hblock (A + q * m)
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hblocks q]
  have htailR : (((Finset.Ioc (A + q * m) B).filter (fun ℓ => ℓ % m = r)).card : ℝ) ≤ 1 := by
    exact_mod_cast htail_le
  have hdiv : ((B - A : ℕ) : ℝ) / (m : ℝ) = (q : ℝ) + (rem : ℝ) / (m : ℝ) := by
    rw [hBA]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
  have hremR : (rem : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hm : (0 : ℝ) < m)]
    exact_mod_cast le_of_lt hrem_lt
  push_cast
  rw [hdiv, abs_sub_le_iff]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Ioc (A + q * m) B).filter (fun ℓ => ℓ % m = r)).card,
    div_nonneg (Nat.cast_nonneg (α := ℝ) rem) (Nat.cast_nonneg (α := ℝ) m)]

/-- Elementary polynomial-exponential bound: for `0 ≤ t`, `t ^ k ≤ k! * exp t`. -/
lemma pow_le_factorial_mul_exp {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t ^ k ≤ (k.factorial : ℝ) * Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht (k + 1)
  have hsingle : t ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), t ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => t ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hle : t ^ k / (k.factorial : ℝ) ≤ Real.exp t := le_trans hsingle h
  rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ)), mul_comm] at hle

/-- **1D Selberg Upper Bound for `z`-Rough Integers**:
For `M ≥ 1`, `z ≥ 2` with `z^2 ≤ M`:
`#{m ∈ (M, 2M] | isRough z m} ≤ 13 * M / log z`
(written with the definitional predicate `0 < m ∧ ∀ p, p.Prime → p ∣ m → z < p` so it matches
`GoldbachE9.isRough z m` definitionally without importing `Reduction.Vaughan`). -/
theorem rough_count_upper_1d {M z : ℕ} (hM : 1 ≤ M) (hz : 2 ≤ z) (hzM : z ^ 2 ≤ M) :
    (((Finset.Ioc M (2 * M)).filter (fun m => 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ) ≤
      13 * (M : ℝ) / Real.log (z : ℝ) := by
  let y : ℝ := Real.sqrt (z : ℝ)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hy1 : 1 ≤ y := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ z by omega))
  have hysq : y ^ 2 = (z : ℝ) := Real.sq_sqrt (Nat.cast_nonneg z)
  let u : ℕ := ⌊y⌋₊
  have hu_le_z : u ≤ z := by
    have hy_le_z : y ≤ (z : ℝ) := by
      have : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
        nlinarith
      exact le_trans (Real.sqrt_le_sqrt this) (by rw [Real.sqrt_sq (Nat.cast_nonneg z)])
    exact Nat.floor_le_of_le hy_le_z
  let s : SelbergSieve := {
    support := Finset.Ioc M (2 * M)
    prodPrimes := primorial u
    prodPrimes_squarefree := squarefree_primorial u
    weights := fun _ => (1 : ℝ)
    weights_nonneg := fun _ => by norm_num
    totalMass := (M : ℝ)
    nu := invNatArith
    nu_mult := invNatArith_isMultiplicative
    nu_pos_of_prime := fun p hp _ => by
      simp only [invNatArith, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
      exact div_pos zero_lt_one (by exact_mod_cast hp.pos)
    nu_lt_one_of_prime := fun p hp _ => by
      simp only [invNatArith, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte]
      rw [div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast hp.one_lt
    level := y
    one_le_level := hy1
  }
  -- Step 1: Compare rough count to `s.siftedSum`.
  have hrough_le : (((Finset.Ioc M (2 * M)).filter
      (fun m => 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ) ≤ s.siftedSum := by
    unfold BoundingSieve.siftedSum
    simp only [s, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card (fun m hm => by
      simp only [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd (primorial u) m).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpP : p ∣ primorial u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hpmem : p ∈ (primorial u).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpP, (squarefree_primorial u).ne_zero⟩
      rw [primeFactors_primorial] at hpmem
      have hple : p ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpmem).1).2
      have hpgt : z < p := hm.2.2 p hp hpm
      omega)
  -- Step 2: Apply `selberg_upper_bound s`.
  have hsel := selberg_upper_bound s
  -- Step 3: Evaluate `s.selbergTerms d` for `d ∣ primorial u` and lower-bound `G`.
  have hsel_terms : ∀ d ∈ (primorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
      s.selbergTerms d = ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    intro d hd
    have hdP : d ∣ primorial u := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hsqd : Squarefree d := (squarefree_primorial u).squarefree_of_dvd hdP
    rw [BoundingSieve.selbergTerms_apply]
    have hnu : s.nu d = ∏ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) := by
      have h1 := s.prod_primeFactors_nu hdP
      rw [← h1]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
      simp [s, invNatArith, hp0]
    rw [hnu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hsub : s.nu p = 1 / (p : ℝ) := by simp [s, invNatArith, hp_prime.ne_zero]
    rw [hsub]
    field_simp [hp0, hp1]
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogy : Real.log y = Real.log (z : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg z)
  have hG_ge : Real.log (z : ℝ) / 2 ≤
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l := by
    rw [← hlogy]
    calc Real.log y
        ≤ ∑ d ∈ (primorial u).divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
            ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := selberg_G_lower_1d hy1
      _ = ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l :=
          Finset.sum_congr rfl fun d hd => (hsel_terms d hd).symm
  have hmain : s.totalMass /
      (∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l) ≤
      2 * (M : ℝ) / Real.log (z : ℝ) := by
    calc (M : ℝ) / (∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l)
        ≤ (M : ℝ) / (Real.log (z : ℝ) / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg M) (by linarith) hG_ge
      _ = 2 * (M : ℝ) / Real.log (z : ℝ) := by ring
  -- Step 4: Remainder bound `|s.rem d| ≤ 1` for `d ∣ primorial u`.
  have hrem_le : ∀ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
      |s.rem d| ≤ 1 := by
    intro d hd
    have hdP : d ∣ primorial u := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (squarefree_primorial u).ne_zero hdP)
    unfold BoundingSieve.rem BoundingSieve.multSum
    simp only [s, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      invNatArith, ArithmeticFunction.coe_mk, hd_pos.ne', ↓reduceIte]
    have hfilt_eq : (Finset.Ioc M (2 * M)).filter (d ∣ ·) =
        (Finset.Ioc M (2 * M)).filter (fun m => m % d = 0) := by
      ext m; simp [Nat.dvd_iff_mod_eq_zero]
    rw [hfilt_eq]
    have hcard := card_Ioc_mod_eq (show M ≤ 2 * M by omega) hd_pos hd_pos
    have hsub : 2 * M - M = M := by omega
    rw [hsub] at hcard
    simpa [one_div, inv_mul_eq_div] using hcard
  -- Step 5: Error sum bound `≤ 11 * M / log z`.
  have herr : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| ≤ 11 * (M : ℝ) / Real.log (z : ℝ) := by
    have hfilt_z : s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2) =
        (primorial u).divisors.filter (· ≤ z) := by
      ext d
      simp only [s, hysq, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩⟩
    have h1 : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
          (3 : ℝ) ^ d.primeFactors.card * |s.rem d| ≤
        ∑ d ∈ (primorial u).divisors.filter (· ≤ z), (3 : ℝ) ^ d.primeFactors.card := by
      rw [← hfilt_z]
      refine Finset.sum_le_sum fun d hd => ?_
      calc (3 : ℝ) ^ d.primeFactors.card * |s.rem d|
          ≤ (3 : ℝ) ^ d.primeFactors.card * 1 :=
            mul_le_mul_of_nonneg_left (hrem_le d hd) (by positivity)
        _ = (3 : ℝ) ^ d.primeFactors.card := mul_one _
    have h2 : ∑ d ∈ (primorial u).divisors.filter (· ≤ z), (3 : ℝ) ^ d.primeFactors.card ≤
        (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 2 := by
      have := sum_pow_primeFactors_le 2 (squarefree_primorial u) (show 1 ≤ z by omega)
      simpa using this
    have h3 : (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 2 ≤ 11 * (z : ℝ) ^ 2 / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      set t := Real.log (z : ℝ)
      have ht_nn : 0 ≤ t := le_of_lt hlogz_pos
      have hexp : Real.exp t = (z : ℝ) := Real.exp_log hz_pos
      have h1t : t ≤ (z : ℝ) := by simpa [hexp] using pow_le_factorial_mul_exp ht_nn 1
      have h2t : t ^ 2 ≤ 2 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 2
      have h3t : t ^ 3 ≤ 6 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 3
      have halg : (1 + t) ^ 2 * t = t + 2 * t ^ 2 + t ^ 3 := by ring
      have hpoly : (1 + t) ^ 2 * t ≤ 11 * (z : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg z)
      linarith
    have h4 : 11 * (z : ℝ) ^ 2 / Real.log (z : ℝ) ≤ 11 * (M : ℝ) / Real.log (z : ℝ) := by
      have hzMR : (z : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hzM
      gcongr
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  dsimp only at hsel
  have hsum : 2 * (M : ℝ) / Real.log (z : ℝ) + 11 * (M : ℝ) / Real.log (z : ℝ) =
      13 * (M : ℝ) / Real.log (z : ℝ) := by ring
  linarith

/-- Number of roots `x ∈ ZMod d` of `x * (N - a * x) = 0`. -/
noncomputable def quadSolCount (N a d : ℕ) [NeZero d] : ℕ :=
  ((Finset.univ : Finset (ZMod d)).filter (fun x => x * ((N : ZMod d) - (a : ZMod d) * x) = 0)).card

lemma quadSolCount_one (N a : ℕ) : quadSolCount N a 1 = 1 := by
  unfold quadSolCount
  have h : (Finset.univ : Finset (ZMod 1)).filter
      (fun x => x * ((N : ZMod 1) - (a : ZMod 1) * x) = 0) = Finset.univ := by
    ext x; simp [Subsingleton.elim x 0]
  rw [h, Finset.card_univ, ZMod.card]

lemma quadSolCount_mul_of_coprime (N a : ℕ) {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (hcop : Nat.Coprime d₁ d₂) :
    haveI : NeZero (d₁ * d₂) := ⟨mul_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
    quadSolCount N a (d₁ * d₂) = quadSolCount N a d₁ * quadSolCount N a d₂ := by
  have : NeZero (d₁ * d₂) := ⟨mul_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  unfold quadSolCount
  let e := ZMod.chineseRemainder hcop
  let S := (Finset.univ : Finset (ZMod (d₁ * d₂))).filter
    (fun x => x * ((N : ZMod (d₁ * d₂)) - (a : ZMod (d₁ * d₂)) * x) = 0)
  let S₁ := (Finset.univ : Finset (ZMod d₁)).filter
    (fun x => x * ((N : ZMod d₁) - (a : ZMod d₁) * x) = 0)
  let S₂ := (Finset.univ : Finset (ZMod d₂)).filter
    (fun x => x * ((N : ZMod d₂) - (a : ZMod d₂) * x) = 0)
  have hbij : S.image e = S₁ ×ˢ S₂ := by
    ext ⟨x₁, x₂⟩
    simp only [Finset.mem_image, Finset.mem_product, S, S₁, S₂, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨x, hx, he⟩
      have h0 : e (x * ((N : ZMod (d₁ * d₂)) - (a : ZMod (d₁ * d₂)) * x)) = 0 := by rw [hx, map_zero]
      simp only [map_mul, map_sub, map_natCast, he, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      exact h0
    · rintro ⟨h1, h2⟩
      refine ⟨e.symm (x₁, x₂), ?_, e.apply_symm_apply (x₁, x₂)⟩
      apply e.injective
      simp only [map_mul, map_sub, map_natCast, map_zero, e.apply_symm_apply, Prod.ext_iff,
        Prod.fst_zero, Prod.snd_zero]
      exact ⟨h1, h2⟩
  rw [← Finset.card_product, ← hbij, Finset.card_image_of_injective _ e.injective]

lemma quadSolCount_prime {N a p : ℕ} (hp : p.Prime) (haN : Nat.Coprime a N) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    quadSolCount N a p = if p ∣ N * a then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold quadSolCount
  by_cases hpa : p ∣ a
  · have hpNa : p ∣ N * a := dvd_mul_of_dvd_right hpa N
    simp only [hpNa, ↓reduceIte]
    have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
    have hpN : ¬ p ∣ N := fun h => hp.not_dvd_one (haN ▸ Nat.dvd_gcd hpa h)
    have hN0 : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp hpN
    have hset : (Finset.univ : Finset (ZMod p)).filter
        (fun x => x * ((N : ZMod p) - (a : ZMod p) * x) = 0) = {0} := by
      ext x
      simp [ha0, hN0]
    rw [hset, Finset.card_singleton]
  · have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp hpa
    by_cases hpN : p ∣ N
    · have hpNa : p ∣ N * a := dvd_mul_of_dvd_left hpN a
      simp only [hpNa, ↓reduceIte]
      have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
      have hset : (Finset.univ : Finset (ZMod p)).filter
          (fun x => x * ((N : ZMod p) - (a : ZMod p) * x) = 0) = {0} := by
        ext x
        simp [hN0, ha0]
      rw [hset, Finset.card_singleton]
    · have hpNa : ¬ p ∣ N * a := fun h => by
        rcases hp.dvd_mul.mp h with h1 | h2
        · exact hpN h1
        · exact hpa h2
      simp only [hpNa, ↓reduceIte]
      have hN0 : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff N p).mp hpN
      let r : ZMod p := (a : ZMod p)⁻¹ * (N : ZMod p)
      have hr0 : r ≠ 0 := mul_ne_zero (inv_ne_zero ha0) hN0
      have hset : (Finset.univ : Finset (ZMod p)).filter
          (fun x => x * ((N : ZMod p) - (a : ZMod p) * x) = 0) = {0, r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, mul_eq_zero, sub_eq_zero]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl rfl
          · right
            dsimp only [r]
            rw [hx, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · right
            dsimp only [r]
            rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
      rw [hset, Finset.card_pair hr0.symm]

lemma quadSolCount_congr (N a : ℕ) {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (h : d₁ = d₂) :
    quadSolCount N a d₁ = quadSolCount N a d₂ := by
  subst h; rfl

lemma quadSolCount_of_squarefree {N a d : ℕ} (hd : Squarefree d) (haN : Nat.Coprime a N) :
    haveI : NeZero d := ⟨hd.ne_zero⟩
    quadSolCount N a d = ∏ p ∈ d.primeFactors, if p ∣ N * a then 1 else 2 := by
  have : NeZero d := ⟨hd.ne_zero⟩
  -- Induct on `d.primeFactors` via `d = ∏ p ∈ S, p`.
  suffices hmain : ∀ (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime),
      haveI : NeZero (∏ p ∈ S, p) := ⟨(prod_primes_props hS).2.2.ne'⟩
      quadSolCount N a (∏ p ∈ S, p) = ∏ p ∈ S, if p ∣ N * a then 1 else 2 by
    have hprod := Nat.prod_primeFactors_of_squarefree hd
    have hS : ∀ p ∈ d.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
    have : NeZero (∏ p ∈ d.primeFactors, p) := ⟨(prod_primes_props hS).2.2.ne'⟩
    rw [← quadSolCount_congr N a hprod]
    exact hmain d.primeFactors hS
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [quadSolCount_one]
  | insert p S hpS ih =>
    intro hS
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hposS := (prod_primes_props hS').2.2
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (∏ q ∈ S, q) := ⟨hposS.ne'⟩
    have : NeZero (p * ∏ q ∈ S, q) := ⟨mul_ne_zero hp.ne_zero hposS.ne'⟩
    have : NeZero (∏ q ∈ insert p S, q) := ⟨(prod_primes_props hS).2.2.ne'⟩
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      exact hpS ((Nat.prime_dvd_prime_iff_eq hp (hS' q hqS)).mp hpq ▸ hqS)
    have hmul : ∏ q ∈ insert p S, q = p * ∏ q ∈ S, q := Finset.prod_insert hpS
    have h1 := quadSolCount_mul_of_coprime N a hcop
    rw [quadSolCount_prime hp haN, ih hS'] at h1
    rw [quadSolCount_congr N a hmul, Finset.prod_insert hpS]
    exact h1

/-- 2D Selberg density arithmetic function `ν(d) = (∏_{p ∣ d} ω(p)) / d` where `ω(p) = 1` if `p ∣ N * a` else `2`. -/
noncomputable def nu2DArith (N a : ℕ) : ArithmeticFunction ℝ :=
  invNatArith.pmul (ArithmeticFunction.prodPrimeFactors fun p => if p ∣ N * a then (1 : ℝ) else 2)

lemma nu2DArith_apply {N a d : ℕ} (hd : d ≠ 0) :
    nu2DArith N a d = (∏ p ∈ d.primeFactors, if p ∣ N * a then (1 : ℝ) else 2) / (d : ℝ) := by
  unfold nu2DArith
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply hd]
  simp only [invNatArith, ArithmeticFunction.coe_mk, hd, ↓reduceIte]
  ring

lemma nu2DArith_apply_prime {N a p : ℕ} (hp : p.Prime) :
    nu2DArith N a p = (if p ∣ N * a then (1 : ℝ) else 2) / (p : ℝ) := by
  rw [nu2DArith_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]

lemma nu2DArith_isMultiplicative (N a : ℕ) : (nu2DArith N a).IsMultiplicative := by
  unfold nu2DArith
  exact invNatArith_isMultiplicative.pmul (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _)

/-- **2D Selberg Upper Bound for Twin Linear Prime Pairs `(ℓ, N - a * ℓ)` in Arithmetic Progressions**:
For even `N`, `0 < q₁`, `Nat.Coprime a N`, `Nat.Coprime a q₁`, `1 ≤ A < B`, `4 ≤ z` with
`z^2 ≤ (B - A) / q₁`:
`#{ℓ ∈ (A, B] | (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧ z < ℓ ∧ z < N - a * ℓ}`
`≤ 10144 * (∏_{p ∣ N * q₁ * a, p > 2} (p - 1)/(p - 2)) * ((B - A) / φ(q₁)) / (log z)^2`. -/
theorem twin_linear_sieve_upper_2d {a N q₁ a₀ A B z : ℕ}
    (hN : Even N) (hq₁ : 0 < q₁) (haN : Nat.Coprime a N) (haq₁ : Nat.Coprime a q₁)
    (hA : 1 ≤ A) (hAB : A < B) (hz : 4 ≤ z)
    (hzB : (z : ℝ) ^ 2 ≤ ((B - A : ℕ) : ℝ) / (q₁ : ℝ)) :
    (((Finset.Ioc A B).filter (fun ℓ =>
        (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧
        z < ℓ ∧ z < N - a * ℓ)).card : ℝ) ≤
      10144 *
        (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
  have _ := hA
  have _ := hAB
  let T := (Finset.Ioc A B).filter (fun ℓ =>
    (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧ z < ℓ ∧ z < N - a * ℓ)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hprod_ge1 : (1 : ℝ) ≤
      ∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h1 : (1 : ℝ) = ∏ _p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), (1 : ℝ) := by simp
    rw [h1]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [one_le_div (by linarith)]
    linarith
  have hphi_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have hRHS_nn : 0 ≤ 10144 *
      (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
    positivity
  -- Handle degenerate `N = 0` immediately.
  by_cases hN0 : N = 0
  · subst hN0
    have hT0 : T = ∅ := by
      ext ℓ; simp only [T, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ _ hpr _ _; rw [Nat.zero_sub] at hpr; exact absurd hpr Nat.not_prime_zero
    change (T.card : ℝ) ≤ _
    rw [hT0]; simpa using hRHS_nn
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
  have hN2 : 2 ≤ N := Nat.le_of_dvd hN_pos h2N
  have ha_pos : 0 < a := by
    by_contra ha0
    have haeq : a = 0 := by omega
    subst haeq
    rw [Nat.coprime_zero_left] at haN
    omega
  -- Restrict to `B' = min B ((N - 1) / a)` so `a * ℓ < N` holds on `Ioc A B'`.
  let B' := min B ((N - 1) / a)
  by_cases hAB' : B' ≤ A
  · have hT0 : T = ∅ := by
      ext ℓ; simp only [T, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
      intro hIoc _ _ hpr _ _
      have hpos : 0 < N - a * ℓ := hpr.pos
      have hle : a * ℓ ≤ N - 1 := by omega
      have hℓ_le : ℓ ≤ (N - 1) / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hle)
      have hℓ_B' : ℓ ≤ B' := le_min hIoc.2 hℓ_le
      omega
    change (T.card : ℝ) ≤ _
    rw [hT0]; simpa using hRHS_nn
  push Not at hAB'
  have hB'_le : B' ≤ B := min_le_left _ _
  have hlt_N : ∀ ℓ ∈ Finset.Ioc A B', a * ℓ < N := by
    intro ℓ hℓ
    have hℓ_le : ℓ ≤ (N - 1) / a := le_trans (Finset.mem_Ioc.mp hℓ).2 (min_le_right _ _)
    have hmul : a * ℓ ≤ N - 1 := by
      have := Nat.mul_le_mul_left a hℓ_le
      exact le_trans this (Nat.mul_div_le (N - 1) a)
    omega
  -- Set Selberg level `y = √z` and prime product `P = primorialCoprime q₁ ⌊y⌋₊`.
  let y : ℝ := Real.sqrt (z : ℝ)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hy2 : 2 ≤ y := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hz)
  have hy1 : 1 ≤ y := by linarith
  have hysq : y ^ 2 = (z : ℝ) := Real.sq_sqrt (Nat.cast_nonneg z)
  let u : ℕ := ⌊y⌋₊
  have hu_le_z : u ≤ z := by
    have hy_le_z : y ≤ (z : ℝ) := by
      have : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
        nlinarith
      exact le_trans (Real.sqrt_le_sqrt this) (by rw [Real.sqrt_sq (Nat.cast_nonneg z)])
    exact Nat.floor_le_of_le hy_le_z
  let P := primorialCoprime q₁ u
  have hP : Squarefree P := squarefree_primorialCoprime q₁ u
  let S₀ := (Finset.Ioc A B').filter (fun ℓ => (a * ℓ) % q₁ = (N - a₀) % q₁)
  let f : ℕ → ℕ := fun ℓ => ℓ * (N - a * ℓ)
  let s : SelbergSieve := {
    support := S₀.image f
    prodPrimes := P
    prodPrimes_squarefree := hP
    weights := fun n => ((S₀.filter (fun ℓ => f ℓ = n)).card : ℝ)
    weights_nonneg := fun _ => Nat.cast_nonneg _
    totalMass := ((B' - A : ℕ) : ℝ) / (q₁ : ℝ)
    nu := nu2DArith N a
    nu_mult := nu2DArith_isMultiplicative N a
    nu_pos_of_prime := fun p hp _ => by
      rw [nu2DArith_apply_prime hp]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      split_ifs <;> positivity
    nu_lt_one_of_prime := fun p hp _ => by
      rw [nu2DArith_apply_prime hp]
      split_ifs with hNa
      · rw [div_lt_one (by exact_mod_cast hp.pos)]
        exact_mod_cast hp.one_lt
      · have hp2 : p ≠ 2 := by
          rintro rfl; exact hNa (dvd_mul_of_dvd_left h2N a)
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        rw [div_lt_one (by exact_mod_cast hp.pos)]
        exact_mod_cast (show 2 < p by omega)
    level := y
    one_le_level := hy1
  }
  -- Fiber sum identity for `s.support` and `s.weights`.
  have hfiber_sum : ∀ (Q : ℕ → Prop),
      ∑ n ∈ S₀.image f, (if Q n then ((S₀.filter (fun ℓ => f ℓ = n)).card : ℝ) else 0) =
        ((S₀.filter (fun ℓ => Q (f ℓ))).card : ℝ) := by
    intro Q
    rw [← Finset.sum_filter]
    have h1 : ((S₀.filter (fun ℓ => Q (f ℓ))).card : ℝ) =
        ∑ ℓ ∈ S₀.filter (fun ℓ => Q (f ℓ)), (1 : ℝ) := by simp
    rw [h1]
    have hmaps : ∀ ℓ ∈ S₀.filter (fun ℓ => Q (f ℓ)), f ℓ ∈ (S₀.image f).filter Q := by
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      exact ⟨Finset.mem_image_of_mem f hℓ.1, hℓ.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hQn : Q n := (Finset.mem_filter.mp hn).2
    have hfib : (S₀.filter (fun ℓ => Q (f ℓ))).filter (fun ℓ => f ℓ = n) =
        S₀.filter (fun ℓ => f ℓ = n) := by
      ext ℓ; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.symm ▸ hQn⟩, h3⟩⟩
    rw [hfib, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 1: `T.card ≤ s.siftedSum`.
  have hT_le : (T.card : ℝ) ≤ s.siftedSum := by
    have hsift : s.siftedSum = ((S₀.filter (fun ℓ => Nat.Coprime P (f ℓ))).card : ℝ) := by
      unfold BoundingSieve.siftedSum
      convert hfiber_sum (fun n => Nat.Coprime P n)
    rw [hsift]
    exact_mod_cast Finset.card_le_card fun ℓ hℓ => by
      simp only [T, S₀, Finset.mem_filter, Finset.mem_Ioc] at hℓ ⊢
      have hℓ_le_N : ℓ ≤ (N - 1) / a :=
        (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; have := hℓ.2.2.2.1.pos; omega)
      refine ⟨⟨⟨hℓ.1.1, le_min hℓ.1.2 hℓ_le_N⟩, hℓ.2.1⟩, ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd P (f ℓ)).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpP : p ∣ P := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpf_dvd : p ∣ ℓ * (N - a * ℓ) := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hpmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpP, hP.ne_zero⟩
      rw [primeFactors_primorialCoprime] at hpmem
      have hple : p ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpmem).1).2
      rcases hp.dvd_mul.mp hpf_dvd with hpℓ | hpN
      · have heq := (Nat.prime_dvd_prime_iff_eq hp hℓ.2.2.1).mp hpℓ
        omega
      · have heq := (Nat.prime_dvd_prime_iff_eq hp hℓ.2.2.2.1).mp hpN
        omega
  -- Step 2: Apply `selberg_upper_bound s`.
  have hsel := selberg_upper_bound s
  -- Step 3: Evaluate `s.selbergTerms d` and lower-bound `G` via `selberg_G_lower_2d_coprime`.
  have hsel_terms : ∀ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
      s.selbergTerms d =
        ∏ p ∈ d.primeFactors,
          if p ∣ N * a ∨ p = 2 then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := by
    intro d hd
    have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hsqd : Squarefree d := hP.squarefree_of_dvd hdP
    rw [BoundingSieve.selbergTerms_apply]
    have hnu : s.nu d = ∏ p ∈ d.primeFactors, s.nu p := (s.prod_primeFactors_nu hdP).symm
    rw [hnu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnu_p : s.nu p = (if p ∣ N * a then (1 : ℝ) else 2) / (p : ℝ) :=
      nu2DArith_apply_prime hp_prime
    have hiff : (p ∣ N * a ∨ p = 2) ↔ p ∣ N * a := by
      constructor
      · rintro (h | rfl)
        · exact h
        · exact dvd_mul_of_dvd_left h2N a
      · exact Or.inl
    rw [hnu_p, if_congr hiff rfl rfl]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    split_ifs with hNa
    · have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        linarith
      field_simp [hp0, hp1]
    · have hp2 : p ≠ 2 := by rintro rfl; exact hNa (dvd_mul_of_dvd_left h2N a)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have := hp_prime.two_le; exact_mod_cast (show 3 ≤ p by omega)
      have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hp0, hp2']
  have hG_ge : (1 / 32 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
      (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      (Real.log (z : ℝ)) ^ 2 ≤
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l := by
    have h2d := selberg_G_lower_2d_coprime hy1 (Nat.mul_pos hN_pos ha_pos) hq₁
    have hlogy : Real.log y = Real.log (z : ℝ) / 2 := Real.log_sqrt (Nat.cast_nonneg z)
    have hmul_comm : N * a * q₁ = N * q₁ * a := by ring
    rw [hlogy, hmul_comm] at h2d
    calc (1 / 32 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
          (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
          (Real.log (z : ℝ)) ^ 2
        = (1 / 8 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
          (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
          (Real.log (z : ℝ) / 2) ^ 2 := by ring
      _ ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ y),
            ∏ p ∈ d.primeFactors,
              if p ∣ N * a ∨ p = 2 then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := h2d
      _ = ∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l :=
          Finset.sum_congr rfl fun d hd => (hsel_terms d hd).symm
  have hmain : s.totalMass /
      (∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l) ≤
      32 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
    have hprod_pos : (0 : ℝ) <
        ∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_pos (by linarith) (by linarith)
    have hden_pos : (0 : ℝ) < (1 / 32 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
        (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
        (Real.log (z : ℝ)) ^ 2 := by positivity
    have hprod_inv : (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1))⁻¹ =
        ∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => inv_div _ _
    have hB'A : ((B' - A : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right hB'_le A
    calc s.totalMass /
          (∑ l ∈ s.prodPrimes.divisors.filter (fun l : ℕ => (l : ℝ) ≤ s.level), s.selbergTerms l)
        ≤ (((B - A : ℕ) : ℝ) / (q₁ : ℝ)) /
          ((1 / 32 : ℝ) * ((Nat.totient q₁ : ℝ) / (q₁ : ℝ)) *
            (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
            (Real.log (z : ℝ)) ^ 2) := by
          have hnum : s.totalMass ≤ ((B - A : ℕ) : ℝ) / (q₁ : ℝ) :=
            div_le_div_of_nonneg_right hB'A (Nat.cast_nonneg q₁)
          exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt (selbergG_pos s)))
            (div_le_div_of_nonneg_left (by positivity) hden_pos hG_ge)
      _ = 32 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
          rw [← hprod_inv]
          have hq0 : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
          field_simp [hq0, hphi_pos.ne', hprod_pos.ne', hlogz_pos.ne']
  -- Step 4: Remainder bound `|s.rem d| ≤ 2 ^ ω(d)` for `d ∣ P`.
  have hrem_le : ∀ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
      |s.rem d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
    intro d hd
    have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hsqd : Squarefree d := hP.squarefree_of_dvd hdP
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hsqd.ne_zero
    have : NeZero d := ⟨hsqd.ne_zero⟩
    have : NeZero q₁ := ⟨hq₁.ne'⟩
    have : NeZero (d * q₁) := ⟨mul_ne_zero hsqd.ne_zero hq₁.ne'⟩
    have hcop_dq : Nat.Coprime d q₁ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      let p := (Nat.gcd d q₁).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpq : p ∣ q₁ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hpmem : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd hdP, hP.ne_zero⟩
      rw [primeFactors_primorialCoprime] at hpmem
      exact (Finset.mem_filter.mp hpmem).2.2 hpq
    -- Identify `s.multSum d = ((S₀.filter (fun ℓ => d ∣ f ℓ)).card : ℝ)`.
    have hmult : s.multSum d = ((S₀.filter (fun ℓ => d ∣ f ℓ)).card : ℝ) := by
      unfold BoundingSieve.multSum
      convert hfiber_sum (fun n => d ∣ n)
    -- Define the admissible residue set modulo `d * q₁`.
    let Res := (Finset.range (d * q₁)).filter (fun r =>
      (a * r) % q₁ = (N - a₀) % q₁ ∧
      (r : ZMod d) * ((N : ZMod d) - (a : ZMod d) * (r : ZMod d)) = 0)
    -- Show `ℓ ∈ S₀ ∧ d ∣ f ℓ ↔ ℓ ∈ Ioc A B' ∧ ℓ % (d * q₁) ∈ Res`.
    have hmem_iff : ∀ ℓ ∈ Finset.Ioc A B',
        (ℓ ∈ S₀ ∧ d ∣ f ℓ) ↔ ℓ % (d * q₁) ∈ Res := by
      intro ℓ hℓ
      have hℓ_lt : a * ℓ < N := hlt_N ℓ hℓ
      have hdvd_zmod : d ∣ f ℓ ↔
          (ℓ : ZMod d) * ((N : ZMod d) - (a : ZMod d) * (ℓ : ZMod d)) = 0 := by
        dsimp only [f]
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast [Nat.cast_sub (le_of_lt hℓ_lt)]
        rfl
      have hmod_lt : ℓ % (d * q₁) < d * q₁ := Nat.mod_lt ℓ (Nat.mul_pos hd_pos hq₁)
      have hmod_q : (a * (ℓ % (d * q₁))) % q₁ = (a * ℓ) % q₁ := by
        have h1 : ℓ % (d * q₁) % q₁ = ℓ % q₁ := Nat.mod_mod_of_dvd ℓ (dvd_mul_left q₁ d)
        rw [Nat.mul_mod, h1, ← Nat.mul_mod]
      have hmod_d : ((ℓ % (d * q₁) : ℕ) : ZMod d) = (ℓ : ZMod d) := by
        rw [ZMod.natCast_eq_natCast_iff']
        exact Nat.mod_mod_of_dvd ℓ (dvd_mul_right d q₁)
      simp only [S₀, Res, Finset.mem_filter, Finset.mem_range, hℓ, true_and, hmod_lt, hmod_q,
        hmod_d, hdvd_zmod]
    have hfilter_eq : S₀.filter (fun ℓ => d ∣ f ℓ) =
        (Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) ∈ Res) := by
      ext ℓ
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hS, hdvd⟩
        have hIoc := (Finset.mem_filter.mp hS).1
        exact ⟨hIoc, (hmem_iff ℓ hIoc).mp ⟨hS, hdvd⟩⟩
      · intro ⟨hIoc, hRes⟩
        exact (hmem_iff ℓ hIoc).mpr hRes
    -- Partition `S₀.filter (d ∣ f ·)` by `ℓ % (d * q₁) ∈ Res`.
    have hcard_sum : ((S₀.filter (fun ℓ => d ∣ f ℓ)).card : ℝ) =
        ∑ r ∈ Res, (((Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) = r)).card : ℝ) := by
      rw [hfilter_eq]
      have h1 : (((Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) ∈ Res)).card : ℝ) =
          ∑ ℓ ∈ (Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) ∈ Res), (1 : ℝ) := by simp
      rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ℓ => ℓ % (d * q₁)) (t := Res)
        (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hfib : ((Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) ∈ Res)).filter
            (fun ℓ => ℓ % (d * q₁) = r) =
          (Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) = r) := by
        ext ℓ; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.symm ▸ hr⟩, h3⟩⟩
      rw [hfib, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Compute `Res.card = quadSolCount N a d = ∏_{p ∣ d} (if p ∣ N * a then 1 else 2)`.
    have hRes_card : Res.card = quadSolCount N a d := by
      let e := ZMod.chineseRemainder hcop_dq
      let u_a := ZMod.unitOfCoprime a haq₁
      let r_q : ZMod q₁ := (u_a⁻¹ : (ZMod q₁)ˣ) * ((N - a₀ : ℕ) : ZMod q₁)
      have hq_iff : ∀ y : ZMod q₁, (a : ZMod q₁) * y = ((N - a₀ : ℕ) : ZMod q₁) ↔ y = r_q := by
        intro y
        have hua : (u_a : ZMod q₁) = (a : ZMod q₁) := ZMod.coe_unitOfCoprime a haq₁
        constructor
        · intro hy
          dsimp only [r_q]
          rw [← hy, ← hua, ← mul_assoc, Units.inv_mul, one_mul]
        · rintro rfl
          dsimp only [r_q]
          rw [← hua, ← mul_assoc, Units.mul_inv, one_mul]
      let Sd := (Finset.univ : Finset (ZMod d)).filter
        (fun x => x * ((N : ZMod d) - (a : ZMod d) * x) = 0)
      let gMap : ℕ → ZMod d := fun r => (r : ZMod d)
      have hbij : Res.image gMap = Sd := by
        ext x
        simp only [Finset.mem_image, Res, Sd, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
          true_and, gMap]
        constructor
        · rintro ⟨r, ⟨_, _, hzd⟩, rfl⟩; exact hzd
        · intro hx
          let z_dq : ZMod (d * q₁) := e.symm (x, r_q)
          have hpair : ((z_dq.val : ZMod d), (z_dq.val : ZMod q₁)) = (x, r_q) := by
            have h1 : e ((z_dq.val : ℕ) : ZMod (d * q₁)) = ((z_dq.val : ZMod d), (z_dq.val : ZMod q₁)) := by
              rw [map_natCast]; rfl
            rw [← h1, ZMod.natCast_zmod_val, e.apply_symm_apply]
          have hmod_d : ((z_dq.val : ℕ) : ZMod d) = x := congrArg Prod.fst hpair
          have hmod_q : ((z_dq.val : ℕ) : ZMod q₁) = r_q := congrArg Prod.snd hpair
          refine ⟨z_dq.val, ⟨ZMod.val_lt z_dq, ?_, ?_⟩, hmod_d⟩
          · have heq_zmod : ((a * z_dq.val : ℕ) : ZMod q₁) = ((N - a₀ : ℕ) : ZMod q₁) := by
              push_cast
              rw [hmod_q, (hq_iff r_q).mpr rfl]
            exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq_zmod
          · rwa [hmod_d]
      have hinj_g : Set.InjOn gMap (Res : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Res, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
        have hq₁_eq : (r₁ : ZMod q₁) = (r₂ : ZMod q₁) := by
          have h1 : (a : ZMod q₁) * (r₁ : ZMod q₁) = ((N - a₀ : ℕ) : ZMod q₁) := by
            have := (ZMod.natCast_eq_natCast_iff' (a * r₁) (N - a₀) q₁).mpr hr₁.2.1
            simpa using this
          have h2 : (a : ZMod q₁) * (r₂ : ZMod q₁) = ((N - a₀ : ℕ) : ZMod q₁) := by
            have := (ZMod.natCast_eq_natCast_iff' (a * r₂) (N - a₀) q₁).mpr hr₂.2.1
            simpa using this
          rw [(hq_iff _).mp h1, (hq_iff _).mp h2]
        have hz_eq : (r₁ : ZMod (d * q₁)) = (r₂ : ZMod (d * q₁)) := by
          apply e.injective
          apply Prod.ext
          · simpa [map_natCast, gMap] using heq
          · simpa [map_natCast] using hq₁_eq
        have hval := congrArg ZMod.val hz_eq
        rwa [ZMod.val_natCast_of_lt hr₁.1, ZMod.val_natCast_of_lt hr₂.1] at hval
      rw [← Finset.card_image_of_injOn hinj_g, hbij]
      rfl
    have hRes_prod : (Res.card : ℝ) =
        ∏ p ∈ d.primeFactors, if p ∣ N * a then (1 : ℝ) else 2 := by
      rw [hRes_card, quadSolCount_of_squarefree hsqd haN]
      push_cast
      refine Finset.prod_congr rfl fun p _ => by split_ifs <;> norm_num
    have hnu_eq : s.nu d * s.totalMass =
        (Res.card : ℝ) * (((B' - A : ℕ) : ℝ) / ((d * q₁ : ℕ) : ℝ)) := by
      have hnu_d : s.nu d = (Res.card : ℝ) / (d : ℝ) := by
        change nu2DArith N a d = _
        rw [nu2DArith_apply hsqd.ne_zero, hRes_prod]
      rw [hnu_d]
      dsimp only [s]
      push_cast
      ring
    unfold BoundingSieve.rem
    rw [hmult, hcard_sum, hnu_eq]
    have hsum_const : (Res.card : ℝ) * (((B' - A : ℕ) : ℝ) / ((d * q₁ : ℕ) : ℝ)) =
        ∑ _r ∈ Res, ((B' - A : ℕ) : ℝ) / ((d * q₁ : ℕ) : ℝ) := by simp
    rw [hsum_const, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Res, ((((Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) = r)).card : ℝ) -
            ((B' - A : ℕ) : ℝ) / ((d * q₁ : ℕ) : ℝ))|
        ≤ ∑ r ∈ Res, |(((Finset.Ioc A B').filter (fun ℓ => ℓ % (d * q₁) = r)).card : ℝ) -
            ((B' - A : ℕ) : ℝ) / ((d * q₁ : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Res, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          exact card_Ioc_mod_eq (le_of_lt hAB') (Nat.mul_pos hd_pos hq₁)
            (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      _ = (Res.card : ℝ) := by simp
      _ ≤ (2 : ℝ) ^ d.primeFactors.card := by
          rw [hRes_prod, ← Finset.prod_const]
          refine Finset.prod_le_prod₀ (fun _ _ => by split_ifs <;> norm_num)
            (fun _ _ => by split_ifs <;> norm_num)
  -- Step 5: Error sum bound `≤ 10112 * ((B - A) / φ(q₁)) * (∏ (p-1)/(p-2)) / (log z)^2`.
  have herr : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
        (3 : ℝ) ^ d.primeFactors.card * |s.rem d| ≤
      10112 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
    have hfilt_z : s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2) =
        P.divisors.filter (· ≤ z) := by
      ext d
      simp only [s, hysq, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by exact_mod_cast h2⟩⟩
    have h1 : ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) ≤ s.level ^ 2),
          (3 : ℝ) ^ d.primeFactors.card * |s.rem d| ≤
        ∑ d ∈ P.divisors.filter (· ≤ z), (6 : ℝ) ^ d.primeFactors.card := by
      rw [← hfilt_z]
      refine Finset.sum_le_sum fun d hd => ?_
      calc (3 : ℝ) ^ d.primeFactors.card * |s.rem d|
          ≤ (3 : ℝ) ^ d.primeFactors.card * (2 : ℝ) ^ d.primeFactors.card :=
            mul_le_mul_of_nonneg_left (hrem_le d hd) (by positivity)
        _ = (6 : ℝ) ^ d.primeFactors.card := by rw [← mul_pow]; norm_num
    have h2 : ∑ d ∈ P.divisors.filter (· ≤ z), (6 : ℝ) ^ d.primeFactors.card ≤
        (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 5 := by
      have := sum_pow_primeFactors_le 5 hP (show 1 ≤ z by omega)
      simpa using this
    have h3 : (z : ℝ) * (1 + Real.log (z : ℝ)) ^ 5 ≤
        10112 * (z : ℝ) ^ 2 / (Real.log (z : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlogz_pos 2)]
      set t := Real.log (z : ℝ)
      have ht_nn : 0 ≤ t := le_of_lt hlogz_pos
      have hexp : Real.exp t = (z : ℝ) := Real.exp_log hz_pos
      have ht2 : t ^ 2 ≤ 2 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 2
      have ht3 : t ^ 3 ≤ 6 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 3
      have ht4 : t ^ 4 ≤ 24 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 4
      have ht5 : t ^ 5 ≤ 120 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 5
      have ht6 : t ^ 6 ≤ 720 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 6
      have ht7 : t ^ 7 ≤ 5040 * (z : ℝ) := by
        simpa [hexp, Nat.factorial] using pow_le_factorial_mul_exp ht_nn 7
      have halg : (1 + t) ^ 5 * t ^ 2 =
          t ^ 2 + 5 * t ^ 3 + 10 * t ^ 4 + 10 * t ^ 5 + 5 * t ^ 6 + t ^ 7 := by ring
      have hpoly : (1 + t) ^ 5 * t ^ 2 ≤ 10112 * (z : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg z)
      linarith
    have hphi_le : (Nat.totient q₁ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.totient_le q₁
    have hdiv_le : ((B - A : ℕ) : ℝ) / (q₁ : ℝ) ≤ ((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hphi_pos hphi_le
    have h4 : 10112 * (z : ℝ) ^ 2 / (Real.log (z : ℝ)) ^ 2 ≤
        10112 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
      have hnum : (z : ℝ) ^ 2 ≤
          (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) := by
        calc (z : ℝ) ^ 2 ≤ ((B - A : ℕ) : ℝ) / (q₁ : ℝ) := hzB
          _ ≤ ((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ) := hdiv_le
          _ = 1 * (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) := (one_mul _).symm
          _ ≤ (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
                (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) := by gcongr
      have hnum' : 10112 * (z : ℝ) ^ 2 ≤
          10112 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
            (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) := by
        linarith [mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 10112)]
      exact div_le_div_of_nonneg_right hnum' (by positivity)
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  dsimp only at hsel
  change (T.card : ℝ) ≤ _
  have hsum : 32 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 +
      10112 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 =
      10144 * (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by ring
  linarith

/-- Corollary of `twin_linear_sieve_upper_2d` expressed directly in terms of `singularSeriesMod N q₁`. -/
theorem twin_linear_sieve_upper_2d_singularSeriesMod {a N q₁ a₀ A B z : ℕ}
    (hN : Even N) (hN_pos : 0 < N) (hq₁ : 0 < q₁) (haN : Nat.Coprime a N) (haq₁ : Nat.Coprime a q₁)
    (hA : 1 ≤ A) (hAB : A < B) (hz : 4 ≤ z)
    (hzB : (z : ℝ) ^ 2 ≤ ((B - A : ℕ) : ℝ) / (q₁ : ℝ)) :
    (((Finset.Ioc A B).filter (fun ℓ =>
        (a * ℓ) % q₁ = (N - a₀) % q₁ ∧ ℓ.Prime ∧ (N - a * ℓ).Prime ∧
        z < ℓ ∧ z < N - a * ℓ)).card : ℝ) ≤
      (5072 / twinPrimeConst) * singularSeriesMod N q₁ *
        (∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
  have hbase := twin_linear_sieve_upper_2d (a₀ := a₀) hN hq₁ haN haq₁ hA hAB hz hzB
  have ha_pos : 0 < a := by
    by_contra ha0
    have haeq : a = 0 := by omega
    subst haeq
    rw [Nat.coprime_zero_left] at haN
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
    have := Nat.le_of_dvd hN_pos h2N
    omega
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
  -- Factor `∏_{p ∣ N * q₁ * a, p > 2}` into `N`, `q₁ \ N`, and `a \ (N * q₁)`.
  have hS1 : (N * q₁).primeFactors.filter (2 < ·) =
      N.primeFactors.filter (2 < ·) ∪ q₁.primeFactors.filter (fun p => ¬ p ∣ N) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors, ne_eq,
      mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, _⟩, hp2⟩
      rcases hp.dvd_mul.mp hdvd with hpN | hpq
      · exact Or.inl ⟨⟨hp, hpN, hN_pos.ne'⟩, hp2⟩
      · by_cases hpN : p ∣ N
        · exact Or.inl ⟨⟨hp, hpN, hN_pos.ne'⟩, hp2⟩
        · exact Or.inr ⟨⟨hp, hpq, hq₁.ne'⟩, hpN⟩
    · rintro (⟨⟨hp, hpN, _⟩, hp2⟩ | ⟨⟨hp, hpq, _⟩, hpN⟩)
      · exact ⟨⟨hp, dvd_mul_of_dvd_left hpN q₁, hN_pos.ne', hq₁.ne'⟩, hp2⟩
      · have hp2 : 2 < p := by
          have := hp.two_le
          have hne2 : p ≠ 2 := fun h => hpN (h ▸ h2N)
          omega
        exact ⟨⟨hp, dvd_mul_of_dvd_right hpq N, hN_pos.ne', hq₁.ne'⟩, hp2⟩
  have hdisj1 : Disjoint (N.primeFactors.filter (2 < ·))
      (q₁.primeFactors.filter (fun p => ¬ p ∣ N)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp1).1)
  have hS2 : (N * q₁ * a).primeFactors.filter (2 < ·) =
      (N * q₁).primeFactors.filter (2 < ·) ∪
      a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors, ne_eq,
      mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, _⟩, hp2⟩
      rcases hp.dvd_mul.mp hdvd with hpNq | hpa
      · exact Or.inl ⟨⟨hp, hpNq, hN_pos.ne', hq₁.ne'⟩, hp2⟩
      · by_cases hpNq : p ∣ N * q₁
        · exact Or.inl ⟨⟨hp, hpNq, hN_pos.ne', hq₁.ne'⟩, hp2⟩
        · exact Or.inr ⟨⟨hp, hpa, ha_pos.ne'⟩, hp2, hpNq⟩
    · rintro (⟨⟨hp, hpNq, _, _⟩, hp2⟩ | ⟨⟨hp, hpa, _⟩, hp2, _⟩)
      · exact ⟨⟨hp, dvd_mul_of_dvd_left hpNq a, ⟨hN_pos.ne', hq₁.ne'⟩, ha_pos.ne'⟩, hp2⟩
      · exact ⟨⟨hp, dvd_mul_of_dvd_right hpa (N * q₁), ⟨hN_pos.ne', hq₁.ne'⟩, ha_pos.ne'⟩, hp2⟩
  have hdisj2 : Disjoint ((N * q₁).primeFactors.filter (2 < ·))
      (a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp1).1)
  have hprod_eq : (∏ p ∈ (N * q₁ * a).primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      (singularSeriesMod N q₁ / (2 * twinPrimeConst)) *
        ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [hS2, Finset.prod_union hdisj2, hS1, Finset.prod_union hdisj1]
    unfold singularSeriesMod singularSeries
    have hC0 : twinPrimeConst ≠ 0 := twinPrimeConst_pos.ne'
    field_simp [hC0]
  rw [hprod_eq] at hbase
  have hC0 : twinPrimeConst ≠ 0 := twinPrimeConst_pos.ne'
  have heq : 10144 * (singularSeriesMod N q₁ / (2 * twinPrimeConst) *
        ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 =
      (5072 / twinPrimeConst) * singularSeriesMod N q₁ *
        (∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N * q₁),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (((B - A : ℕ) : ℝ) / (Nat.totient q₁ : ℝ)) / (Real.log (z : ℝ)) ^ 2 := by
    field_simp [hC0]
    ring
  rwa [heq] at hbase

end ConcreteSieves

end GoldbachE9
