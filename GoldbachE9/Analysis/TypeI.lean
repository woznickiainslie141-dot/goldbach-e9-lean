import GoldbachE9.Analysis.TypeIComparison

open scoped Classical Real Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Filter MeasureTheory Set Finset

namespace GoldbachE9

/-! ## Section 3: Local Sieve Euler Factor, Harmonic Window Sum, 1D Prime Sieve, and Eq. (5.7) -/

section MainAsymptotic

/-- Local sieve density `g(p)` for the 1D prime sieve on `{N - a * ℓ : ℓ prime}`:
`g(p) = 0` if `p ∣ a * N * q₁`, and `g(p) = 1 / (p - 1)` otherwise. -/
noncomputable def g_sieve (a N q₁ p : ℕ) : ℝ :=
  if p ∣ a * N * q₁ then 0 else (1 : ℝ) / ((p : ℝ) - 1)

/-- Infinite tail product `∏_{p > z} (1 - 1 / (p - 1)²)⁻¹` for the twin-prime constant. -/
noncomputable def twinPrimeTail (z : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ z < p then (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ else 1

/-- Tail product bound: for `3 ≤ z`, `1 ≤ twinPrimeTail z ≤ exp (4 / z)`. -/
lemma twinPrimeTail_bound {z : ℕ} (hz : 3 ≤ z) :
    1 ≤ twinPrimeTail z ∧ twinPrimeTail z ≤ Real.exp (4 / (z : ℝ)) := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ z < p then (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ else 1
  have hf_ge1 : ∀ p : ℕ, 1 ≤ f p := by
    intro p
    dsimp only [f]
    split_ifs with hp
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
      have hsq : (9 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp4]
      have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hsq
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith only [h1]
      have hle1 : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith only [this]
      exact (one_le_inv₀ hpos).mpr hle1
    · exact le_rfl
  have hf_pos : ∀ p : ℕ, 0 < f p := fun p => lt_of_lt_of_le zero_lt_one (hf_ge1 p)
  have hlog_nn : ∀ p : ℕ, 0 ≤ Real.log (f p) := fun p => Real.log_nonneg (hf_ge1 p)
  have hlog_le : ∀ p : ℕ, Real.log (f p) ≤
      if z < p then 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) else 0 := by
    intro p
    dsimp only [f]
    split_ifs with hp hzp
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
      have hsq : (9 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp4]
      set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have hx_pos : 0 < x := by positivity
      have hx_le : x ≤ 1 / 2 := by
        calc x ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hsq
          _ ≤ 1 / 2 := by norm_num
      have h1mx_pos : 0 < 1 - x := by linarith only [hx_le]
      have hlog1 : Real.log ((1 - x)⁻¹) ≤ 2 * x := by
        have h1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
        have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx_pos.ne']; ring
        have h3 : x / (1 - x) ≤ 2 * x := by
          rw [div_le_iff₀ h1mx_pos]; nlinarith only [hx_pos, hx_le]
        linarith only [h1, h2, h3]
      have hx_tele : x ≤ 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) := by
        have hp2_pos : 0 < (p : ℝ) - 2 := by linarith only [hp4]
        have hp1_pos : 0 < (p : ℝ) - 1 := by linarith only [hp4]
        have heq : 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) = 1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
          field_simp [hp2_pos.ne', hp1_pos.ne']; ring
        rw [heq]
        exact one_div_le_one_div_of_le (mul_pos hp2_pos hp1_pos) (by nlinarith only [hp4])
      linarith only [hlog1, hx_tele]
    · exact absurd hp.2 hzp
    · rw [Real.log_one]
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
      have h1 : 1 / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 2) :=
        one_div_le_one_div_of_le (by linarith only [hp4]) (by linarith only [hp4])
      linarith only [h1]
    · simp
  have htele : ∀ n : ℕ, z ≤ n →
      ∑ p ∈ Finset.Ioc z n, ((1 : ℝ) / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) =
        1 / ((z : ℝ) - 1) - 1 / ((n : ℝ) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc z (m + 1) = insert (m + 1) (Finset.Ioc z m) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Ioc z m := by simp
      rw [hIoc, Finset.sum_insert hnot, ih]
      push_cast; ring
  have hrange_le : ∀ n : ℕ, ∑ p ∈ Finset.range n, Real.log (f p) ≤ 4 / (z : ℝ) := by
    intro n
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hsub : (Finset.range n).filter (fun p => z < p) ⊆ Finset.Ioc z (max z n) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      exact ⟨hp.2, le_trans hp.1.le (le_max_right z n)⟩
    calc ∑ p ∈ Finset.range n, Real.log (f p)
        ≤ ∑ p ∈ Finset.range n, if z < p then 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) else 0 :=
          Finset.sum_le_sum fun p _ => hlog_le p
      _ = ∑ p ∈ (Finset.range n).filter (fun p => z < p), 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ p ∈ Finset.Ioc z (max z n), 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
            have := (Finset.mem_Ioc.mp hp).1; exact_mod_cast (show 4 ≤ p by omega)
          have h1 : 1 / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) - 2) :=
            one_div_le_one_div_of_le (by linarith only [hp4]) (by linarith only [hp4])
          linarith only [h1]
      _ = 2 * (1 / ((z : ℝ) - 1) - 1 / (((max z n : ℕ) : ℝ) - 1)) := by
          rw [← Finset.mul_sum, htele (max z n) (le_max_left z n)]
      _ ≤ 2 * (1 / ((z : ℝ) - 1)) := by
          have hm : (3 : ℝ) ≤ ((max z n : ℕ) : ℝ) := by exact_mod_cast (hz.trans (le_max_left z n))
          have hnn : 0 ≤ 1 / (((max z n : ℕ) : ℝ) - 1) := one_div_nonneg.mpr (by linarith only [hm])
          linarith only [hnn]
      _ ≤ 4 / (z : ℝ) := by
          have h1 : 1 / ((z : ℝ) - 1) ≤ 2 / (z : ℝ) := by
            rw [div_le_div_iff₀ (by linarith only [hzR]) (by linarith only [hzR])]
            linarith only [hzR]
          have h2 : 2 * (2 / (z : ℝ)) = 4 / (z : ℝ) := by ring
          linarith only [h1, h2]
  have hsum : Summable (fun p : ℕ => Real.log (f p)) := summable_of_sum_range_le hlog_nn hrange_le
  have htsum_nn : 0 ≤ ∑' p : ℕ, Real.log (f p) := tsum_nonneg hlog_nn
  have htsum_le : ∑' p : ℕ, Real.log (f p) ≤ 4 / (z : ℝ) := Real.tsum_le_of_sum_range_le hlog_nn hrange_le
  have hprod_eq : twinPrimeTail z = Real.exp (∑' p : ℕ, Real.log (f p)) :=
    (Real.rexp_tsum_eq_tprod hf_pos hsum).symm
  rw [hprod_eq]
  exact ⟨Real.one_le_exp htsum_nn, Real.exp_le_exp.mpr htsum_le⟩

/-- Splitting the twin-prime constant at cutoff `z ≥ 3`:
`twinPrimeConst = (∏_{3 ≤ p ≤ z} (1 - 1 / (p - 1)²)) * (twinPrimeTail z)⁻¹`. -/
lemma twinPrimeConst_eq_prod_mul_inv_tail {z : ℕ} (hz : 3 ≤ z) :
    twinPrimeConst =
      (∏ p ∈ (Finset.Icc 3 z).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (twinPrimeTail z)⁻¹ := by
  let S : Finset ℕ := (Finset.Icc 3 z).filter Nat.Prime
  let g_tail : ℕ → ℝ := fun p => if p.Prime ∧ z < p then (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ else 1
  have hlog_full : Summable (fun p : ℕ => Real.log (twinPrimeFactor p)) := by
    have h1 := Real.summable_log_one_add_of_summable summable_twinPrimeFactor_sub_one
    simpa [add_sub_cancel] using h1
  have hlog_tail_eq : ∀ p : ℕ, (if p ∈ S then (0 : ℝ) else Real.log (twinPrimeFactor p)) =
      -Real.log (g_tail p) := by
    intro p
    dsimp only [S, g_tail, twinPrimeFactor]
    by_cases hp : p.Prime ∧ 2 < p
    · by_cases hpz : p ≤ z
      · have hmem : p ∈ (Finset.Icc 3 z).filter Nat.Prime :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2, hpz⟩, hp.1⟩
        have hnotgt : ¬ (p.Prime ∧ z < p) := fun h => by omega
        simp [hmem, hnotgt]
      · have hnotmem : p ∉ (Finset.Icc 3 z).filter Nat.Prime := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hgt : p.Prime ∧ z < p := ⟨hp.1, by omega⟩
        simp [hnotmem, hp, hgt]
    · have hnotmem : p ∉ (Finset.Icc 3 z).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc]; intro h; exact hp ⟨h.2, by omega⟩
      have hnotgt : ¬ (p.Prime ∧ z < p) := fun h => hp ⟨h.1, by omega⟩
      simp [hnotmem, hp, hnotgt]
  have hsum_fin : Summable (fun p : ℕ => if p ∈ S then Real.log (twinPrimeFactor p) else 0) :=
    summable_of_ne_finset_zero (s := S) fun p hp => by simp [hp]
  have hsum_rem : Summable (fun p : ℕ => if p ∈ S then 0 else Real.log (twinPrimeFactor p)) := by
    have hsub : (fun p : ℕ => if p ∈ S then 0 else Real.log (twinPrimeFactor p)) =
        fun p => Real.log (twinPrimeFactor p) - (if p ∈ S then Real.log (twinPrimeFactor p) else 0) := by
      ext p; split_ifs <;> ring
    rw [hsub]
    exact hlog_full.sub hsum_fin
  have hsum_tail : Summable (fun p : ℕ => Real.log (g_tail p)) := by
    have heq : (fun p : ℕ => Real.log (g_tail p)) =
        fun p => -(if p ∈ S then (0 : ℝ) else Real.log (twinPrimeFactor p)) := by
      ext p; rw [hlog_tail_eq p, neg_neg]
    rw [heq]
    exact hsum_rem.neg
  have hg_pos : ∀ p : ℕ, 0 < g_tail p := by
    intro p; dsimp only [g_tail]; split_ifs with hp
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 4 ≤ p by omega)
      have hsq : (9 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hp4]
      have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hsq
      exact inv_pos.mpr (by linarith only [h1])
    · norm_num
  have htsum_split : ∑' p : ℕ, Real.log (twinPrimeFactor p) =
      (∑ p ∈ S, Real.log (twinPrimeFactor p)) - ∑' p : ℕ, Real.log (g_tail p) := by
    have hadd : (fun p : ℕ => Real.log (twinPrimeFactor p)) =
        fun p => (if p ∈ S then Real.log (twinPrimeFactor p) else 0) +
          (if p ∈ S then 0 else Real.log (twinPrimeFactor p)) := by
      ext p; split_ifs <;> ring
    have hfin_eq : ∑' p : ℕ, (if p ∈ S then Real.log (twinPrimeFactor p) else 0) =
        ∑ p ∈ S, Real.log (twinPrimeFactor p) := by
      rw [tsum_eq_sum (s := S) (fun p hp => by simp [hp])]
      exact Finset.sum_congr rfl fun p hp => by simp [hp]
    have hrem_eq : ∑' p : ℕ, (if p ∈ S then (0 : ℝ) else Real.log (twinPrimeFactor p)) =
        - ∑' p : ℕ, Real.log (g_tail p) := by
      simp_rw [hlog_tail_eq, tsum_neg]
    conv_lhs => rw [hadd]
    rw [hsum_fin.tsum_add hsum_rem, hfin_eq, hrem_eq]; ring
  have hfin_prod : Real.exp (∑ p ∈ S, Real.log (twinPrimeFactor p)) =
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Real.exp_log (twinPrimeFactor_pos p)]
    have hp_mem := Finset.mem_filter.mp hp
    have hp2 : 2 < p := by have := (Finset.mem_Icc.mp hp_mem.1).1; omega
    unfold twinPrimeFactor
    simp [hp_mem.2, hp2]
  unfold twinPrimeConst twinPrimeTail
  rw [← Real.rexp_tsum_eq_tprod twinPrimeFactor_pos hlog_full,
    ← Real.rexp_tsum_eq_tprod hg_pos hsum_tail, htsum_split, Real.exp_sub, hfin_prod,
    div_eq_mul_inv]

/-- **Exact Local Sieve Factor Identity**:
For even `N > 0`, `q₁ > 0`, `a > 0` with `Nat.Coprime a N`, `Nat.Coprime a q₁`, and `z ≥ 3`
exceeding all prime factors of `q₁`:
`(∏_{p ≤ z} (1 - g_sieve a N q₁ p)) / sieveV z =`
`singularSeriesMod N q₁ * (∏_{p ∣ a, 2 < p ≤ z} (p-1)/(p-2)) * (∏_{p ∣ N, p > z} (p-2)/(p-1)) * twinPrimeTail z`. -/
theorem sieve_local_factor_ratio_eq_singularSeriesMod {a N q₁ z : ℕ}
    (hN_even : Even N) (hN_pos : 0 < N) (hq₁ : 0 < q₁) (ha_pos : 0 < a)
    (haN : Nat.Coprime a N) (haq1 : Nat.Coprime a q₁)
    (hz : 3 ≤ z) (hq1_le : ∀ p ∈ q₁.primeFactors, p ≤ z) :
    (∏ p ∈ (primorial z).primeFactors, (1 - g_sieve a N q₁ p)) / sieveV z =
      singularSeriesMod N q₁ *
      (∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ p ≤ z), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ N.primeFactors.filter (fun p => z < p), ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
      twinPrimeTail z := by
  let S : Finset ℕ := (Finset.Icc 3 z).filter Nat.Prime
  have h2_notmem : 2 ∉ S := by simp [S]
  have hIcc2_eq : (Finset.Icc 2 z).filter Nat.Prime = insert 2 S := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hp2, hpz⟩, hpr⟩
      rcases eq_or_lt_of_le hp2 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, hpz⟩, hpr⟩
    · rintro (rfl | ⟨⟨hp3, hpz⟩, hpr⟩)
      · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpz⟩, hpr⟩
  rw [primeFactors_primorial]
  unfold sieveV
  rw [← Finset.prod_div_distrib, hIcc2_eq, Finset.prod_insert h2_notmem]
  have h2_fac : (1 - g_sieve a N q₁ 2) / (1 - (1 : ℝ) / ((2 : ℕ) : ℝ)) = 2 := by
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hN_even
    have h2prod : 2 ∣ a * N * q₁ := dvd_trans h2N (dvd_mul_of_dvd_left (dvd_mul_left N a) q₁)
    unfold g_sieve
    simp [h2prod]
    norm_num
  rw [h2_fac]
  have hodd_fac : ∏ p ∈ S, (1 - g_sieve a N q₁ p) / (1 - (1 : ℝ) / (p : ℝ)) =
      (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
      (∏ p ∈ S.filter (fun p => p ∣ a * N * q₁), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    conv_rhs =>
      arg 2
      rw [Finset.prod_filter]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast this
    have hp0 : (p : ℝ) ≠ 0 := by linarith only [hp3]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp3]
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith only [hp3]
    unfold g_sieve
    split_ifs with hdvd
    · field_simp [hp0, hp1, hp2]; ring
    · field_simp [hp0, hp1]; ring
  rw [hodd_fac]
  -- Partition `S.filter (· ∣ a * N * q₁)` into `S_a`, `S_N`, `S_q1`.
  let S_a : Finset ℕ := a.primeFactors.filter (fun p => 2 < p ∧ p ≤ z)
  let S_N : Finset ℕ := N.primeFactors.filter (fun p => 2 < p ∧ p ≤ z)
  let S_q1 : Finset ℕ := q₁.primeFactors.filter (fun p => ¬ p ∣ N)
  have hdisj_aN : Disjoint S_a S_N := by
    rw [Finset.disjoint_left]
    intro p hpa hpN
    have hp1 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpa).1
    have hp2 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpN).1
    exact hp1.1.not_dvd_one (haN.gcd_eq_one ▸ Nat.dvd_gcd hp1.2.1 hp2.2.1)
  have hdisj_aq1 : Disjoint S_a S_q1 := by
    rw [Finset.disjoint_left]
    intro p hpa hpq
    have hp1 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpa).1
    have hp2 := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpq).1
    exact hp1.1.not_dvd_one (haq1.gcd_eq_one ▸ Nat.dvd_gcd hp1.2.1 hp2.2.1)
  have hdisj_Nq1 : Disjoint S_N S_q1 := by
    rw [Finset.disjoint_left]
    intro p hpN hpq
    have h1 := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpN).1).2.1
    exact (Finset.mem_filter.mp hpq).2 h1
  have hpart : S.filter (fun p => p ∣ a * N * q₁) = (S_a ∪ S_N) ∪ S_q1 := by
    ext p
    simp only [S, S_a, S_N, S_q1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp3, hpz⟩, hpr⟩, hdvd⟩
      rcases hpr.dvd_mul.mp hdvd with hab | hq
      · rcases hpr.dvd_mul.mp hab with ha | hN
        · exact Or.inl (Or.inl ⟨⟨hpr, ha, ha_pos.ne'⟩, by omega, hpz⟩)
        · exact Or.inl (Or.inr ⟨⟨hpr, hN, hN_pos.ne'⟩, by omega, hpz⟩)
      · by_cases hN : p ∣ N
        · exact Or.inl (Or.inr ⟨⟨hpr, hN, hN_pos.ne'⟩, by omega, hpz⟩)
        · exact Or.inr ⟨⟨hpr, hq, hq₁.ne'⟩, hN⟩
    · rintro ((⟨⟨hpr, ha, _⟩, hp2, hpz⟩ | ⟨⟨hpr, hN, _⟩, hp2, hpz⟩) | ⟨⟨hpr, hq, _⟩, hnotN⟩)
      · exact ⟨⟨⟨hp2, hpz⟩, hpr⟩, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha N) q₁⟩
      · exact ⟨⟨⟨hp2, hpz⟩, hpr⟩, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN a) q₁⟩
      · have hp_mem : p ∈ q₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hq, hq₁.ne'⟩
        have hpz : p ≤ z := hq1_le p hp_mem
        have hp_ne2 : p ≠ 2 := fun h => hnotN (h ▸ even_iff_two_dvd.mp hN_even)
        have hp3 : 3 ≤ p := by have := hpr.two_le; omega
        exact ⟨⟨⟨hp3, hpz⟩, hpr⟩, dvd_mul_of_dvd_right hq (a * N)⟩
  rw [hpart, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_aq1, hdisj_Nq1⟩),
    Finset.prod_union hdisj_aN]
  -- Split `N.primeFactors.filter (2 < ·)` at `z`.
  have hN_split : N.primeFactors.filter (fun p => 2 < p) = S_N ∪ N.primeFactors.filter (fun p => z < p) := by
    ext p
    simp only [S_N, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hp2⟩
      by_cases hpz : p ≤ z
      · exact Or.inl ⟨hp, hp2, hpz⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, hp2, _⟩ | ⟨hp, hpz⟩)
      · exact ⟨hp, hp2⟩
      · exact ⟨hp, by omega⟩
  have hN_disj : Disjoint S_N (N.primeFactors.filter (fun p => z < p)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hSN_eq : ∏ p ∈ S_N, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ N.primeFactors.filter (fun p => z < p), ((p : ℝ) - 2) / ((p : ℝ) - 1)) := by
    rw [hN_split, Finset.prod_union hN_disj, mul_assoc]
    have hcancel : (∏ p ∈ N.primeFactors.filter (fun p => z < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ N.primeFactors.filter (fun p => z < p), ((p : ℝ) - 2) / ((p : ℝ) - 1)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 4 ≤ p by omega)
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [hp4],
        show (p : ℝ) - 2 ≠ 0 by linarith only [hp4]]
    rw [hcancel, mul_one]
  have hC2_eq : ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) = twinPrimeConst * twinPrimeTail z := by
    have ht_pos : 0 < twinPrimeTail z := lt_of_lt_of_le zero_lt_one (twinPrimeTail_bound hz).1
    rw [twinPrimeConst_eq_prod_mul_inv_tail hz, mul_assoc, inv_mul_cancel₀ ht_pos.ne', mul_one]
  rw [hC2_eq, hSN_eq]
  unfold singularSeriesMod singularSeries
  dsimp only [S_a, S_q1]
  ring

/-- Lower bound `2 * twinPrimeConst ≤ singularSeriesMod N q₁` for even `N`. -/
lemma two_mul_twinPrimeConst_le_singularSeriesMod {N q₁ : ℕ} (hN : Even N) :
    2 * twinPrimeConst ≤ singularSeriesMod N q₁ := by
  unfold singularSeriesMod
  have hprod_ge1 : (1 : ℝ) ≤ ∏ p ∈ q₁.primeFactors.filter (fun p => ¬ p ∣ N),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    have hpm := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm.1
    have hp_ne2 : p ≠ 2 := fun h => hpm.2 (h ▸ even_iff_two_dvd.mp hN)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpr.two_le; exact_mod_cast (show 3 ≤ p by omega)
    rw [one_le_div (by linarith only [hp3])]; linarith only [hp3]
  calc 2 * twinPrimeConst ≤ singularSeries N := two_mul_twinPrimeConst_le_singularSeries N
    _ = singularSeries N * 1 := (mul_one _).symm
    _ ≤ singularSeries N * ∏ p ∈ q₁.primeFactors.filter (fun p => ¬ p ∣ N),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hprod_ge1 (singularSeries_pos N).le

/-- Quantitative asymptotic for the local sieve factor ratio `(∏_{p ≤ z} (1 - g_sieve a N q₁ p)) / V(z)`. -/
lemma sieve_local_factor_ratio_asymp {a N q₁ z k : ℕ} {M : ℝ}
    (hN_even : Even N) (hN_pos : 0 < N) (hN2 : 2 ≤ N) (hq₁ : 0 < q₁) (ha_pos : 0 < a)
    (haN : Nat.Coprime a N) (haq1 : Nat.Coprime a q₁)
    (hz : 3 ≤ z) (hq1_le : ∀ p ∈ q₁.primeFactors, p ≤ z)
    (ha_card : a.primeFactors.card ≤ k)
    (hM4 : 4 ≤ M) (ha_min : ∀ p ∈ a.primeFactors, M < (p : ℝ))
    (hkM : 2 * (k : ℝ) / M ≤ 1)
    (hLz : 4 * Real.log (N : ℝ) / (z : ℝ) ≤ 1 / 2) :
    |(∏ p ∈ (primorial z).primeFactors, (1 - g_sieve a N q₁ p)) / sieveV z -
        singularSeriesMod N q₁| ≤
      singularSeriesMod N q₁ * (100 * ((k : ℝ) / M + Real.log (N : ℝ) / (z : ℝ) + 1 / (z : ℝ))) := by
  rw [sieve_local_factor_ratio_eq_singularSeriesMod hN_even hN_pos hq₁ ha_pos haN haq1 hz hq1_le]
  set F1 : ℝ := ∏ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ p ≤ z), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  set F2 : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => z < p), ((p : ℝ) - 2) / ((p : ℝ) - 1)
  set F3 : ℝ := twinPrimeTail z
  have hS_pos : 0 < singularSeriesMod N q₁ := singularSeriesMod_pos_of_even hN_even
  have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  -- `1 ≤ F1 ≤ exp (2 * k / M) ≤ 1 + 4 * k / M`.
  have hF1_ge1 : 1 ≤ F1 := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    rw [one_le_div (by linarith only [hp3])]; linarith only [hp3]
  have hF1_le : F1 ≤ Real.exp (2 * (k : ℝ) / M) := by
    have hpt : ∀ p ∈ a.primeFactors.filter (fun p => 2 < p ∧ p ≤ z),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp (2 / M) := by
      intro p hp
      have hpM : M < (p : ℝ) := ha_min p (Finset.mem_filter.mp hp).1
      have hp2_ge : M / 2 ≤ (p : ℝ) - 2 := by linarith only [hpM, hM4]
      have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
        field_simp [show (p : ℝ) - 2 ≠ 0 by linarith only [hp2_ge, hM4]]; ring
      have h1 : 1 / ((p : ℝ) - 2) ≤ 2 / M := by
        calc 1 / ((p : ℝ) - 2) ≤ 1 / (M / 2) := one_div_le_one_div_of_le (by linarith only [hM4]) hp2_ge
          _ = 2 / M := by field_simp [show M ≠ 0 by linarith only [hM4]]
      calc ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := heq
        _ ≤ 1 + 2 / M := by linarith only [h1]
        _ ≤ Real.exp (2 / M) := by linarith only [Real.add_one_le_exp (2 / M)]
    calc F1 ≤ ∏ _p ∈ a.primeFactors.filter (fun p => 2 < p ∧ p ≤ z), Real.exp (2 / M) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
            exact div_nonneg (by linarith only [hp3]) (by linarith only [hp3])) hpt
      _ = Real.exp (((a.primeFactors.filter (fun p => 2 < p ∧ p ≤ z)).card : ℝ) * (2 / M)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((k : ℝ) * (2 / M)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans ha_card
      _ = Real.exp (2 * (k : ℝ) / M) := by congr 1; ring
  -- `1 - 4 * log N / z ≤ F2 ≤ 1`.
  have hF2_le1 : F2 ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 4 ≤ p by omega)
      exact div_nonneg (by linarith only [hp4]) (by linarith only [hp4])
    · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 4 ≤ p by omega)
      rw [div_le_one (by linarith only [hp4])]; linarith only [hp4]
  have hF2_ge : 1 - 4 * Real.log (N : ℝ) / (z : ℝ) ≤ F2 := by
    have hrewrite : F2 = ∏ p ∈ N.primeFactors.filter (fun p => z < p), (1 - 1 / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
        have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 4 ≤ p by omega)
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith only [hp4]]; ring
    rw [hrewrite]
    have h1 := one_sub_sum_le_prod_one_sub (N.primeFactors.filter (fun p => z < p))
      (fun p => (1 : ℝ) / ((p : ℝ) - 1))
      (fun p hp => by
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 4 ≤ p by omega)
        exact one_div_nonneg.mpr (by linarith only [hp4]))
      (fun p hp => by
        have hp4 : (4 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 4 ≤ p by omega)
        exact (div_le_one (by linarith only [hp4])).mpr (by linarith only [hp4]))
    have hsum_le : ∑ p ∈ N.primeFactors.filter (fun p => z < p), (1 : ℝ) / ((p : ℝ) - 1) ≤
        4 * Real.log (N : ℝ) / (z : ℝ) := by
      calc ∑ p ∈ N.primeFactors.filter (fun p => z < p), (1 : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ _p ∈ N.primeFactors.filter (fun p => z < p), (2 : ℝ) / (z : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpz : (z : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            have hp1_ge : (z : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith only [hpz, hzR]
            calc 1 / ((p : ℝ) - 1) ≤ 1 / ((z : ℝ) / 2) :=
                  one_div_le_one_div_of_le (by linarith only [hzR]) hp1_ge
              _ = 2 / (z : ℝ) := by field_simp [show (z : ℝ) ≠ 0 by linarith only [hzR]]
        _ = ((N.primeFactors.filter (fun p => z < p)).card : ℝ) * (2 / (z : ℝ)) := by simp
        _ ≤ (N.primeFactors.card : ℝ) * (2 / (z : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
              (by positivity)
        _ ≤ (2 * Real.log (N : ℝ)) * (2 / (z : ℝ)) :=
            mul_le_mul_of_nonneg_right (omega_le_two_mul_log hN2) (by positivity)
        _ = 4 * Real.log (N : ℝ) / (z : ℝ) := by ring
    linarith only [h1, hsum_le]
  -- `1 ≤ F3 ≤ exp (4 / z)`.
  have ⟨hF3_ge1, hF3_le⟩ := twinPrimeTail_bound hz
  have hF13_ge1 : 1 ≤ F1 * F3 := one_le_mul_of_one_le_of_one_le hF1_ge1 hF3_ge1
  have hF13_le : F1 * F3 ≤ 1 + 21 * (2 * (k : ℝ) / M + 4 / (z : ℝ)) := by
    set x : ℝ := 2 * (k : ℝ) / M + 4 / (z : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx3 : x ≤ 3 := by
      have h4z : 4 / (z : ℝ) ≤ 4 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hzR
      dsimp [x]; linarith only [hkM, h4z]
    have hexp_le21 : Real.exp x ≤ 21 := by
      have he1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
      calc Real.exp x ≤ Real.exp (3 : ℕ) := Real.exp_le_exp.mpr (by norm_num; exact hx3)
        _ = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; simp
        _ ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
        _ ≤ 21 := by norm_num
    have hMVT : Real.exp x - 1 ≤ x * Real.exp x := by
      have hnegx := Real.add_one_le_exp (-x)
      have hmul := mul_le_mul_of_nonneg_left hnegx (Real.exp_pos x).le
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      nlinarith only [hmul]
    have hF13_exp : F1 * F3 ≤ Real.exp x := by
      calc F1 * F3 ≤ Real.exp (2 * (k : ℝ) / M) * Real.exp (4 / (z : ℝ)) :=
            mul_le_mul hF1_le hF3_le (by linarith only [hF3_ge1]) (Real.exp_pos _).le
        _ = Real.exp x := (Real.exp_add _ _).symm
    nlinarith only [hF13_exp, hMVT, hexp_le21, hx0]
  have hF2_nn : 0 ≤ F2 := by linarith only [hF2_ge, hLz]
  have hprod_upper : F1 * F2 * F3 - 1 ≤ 100 * ((k : ℝ) / M + Real.log (N : ℝ) / (z : ℝ) + 1 / (z : ℝ)) := by
    have hle : F1 * F2 * F3 ≤ F1 * F3 := by
      have h1 : F1 * F2 * F3 = (F1 * F3) * F2 := by ring
      rw [h1]
      exact mul_le_of_le_one_right (by linarith only [hF13_ge1]) hF2_le1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hdiv_nn : 0 ≤ Real.log (N : ℝ) / (z : ℝ) := div_nonneg hlog_nn (by linarith only [hzR])
    have hkM_nn : 0 ≤ (k : ℝ) / M := by positivity
    have hz_nn : 0 ≤ 1 / (z : ℝ) := by positivity
    have h42 : 21 * (2 * (k : ℝ) / M + 4 / (z : ℝ)) = 42 * ((k : ℝ) / M) + 84 * (1 / (z : ℝ)) := by ring
    linarith only [hle, hF13_le, h42, hdiv_nn, hkM_nn, hz_nn]
  have hprod_lower : -(100 * ((k : ℝ) / M + Real.log (N : ℝ) / (z : ℝ) + 1 / (z : ℝ))) ≤ F1 * F2 * F3 - 1 := by
    have hge : F2 ≤ F1 * F2 * F3 := by
      have h1 : F1 * F2 * F3 = F2 * (F1 * F3) := by ring
      rw [h1]
      exact le_mul_of_one_le_right hF2_nn hF13_ge1
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hdiv_nn : 0 ≤ Real.log (N : ℝ) / (z : ℝ) := div_nonneg hlog_nn (by linarith only [hzR])
    have hkM_nn : 0 ≤ (k : ℝ) / M := by positivity
    have hz_nn : 0 ≤ 1 / (z : ℝ) := by positivity
    have h4 : 4 * Real.log (N : ℝ) / (z : ℝ) = 4 * (Real.log (N : ℝ) / (z : ℝ)) := by ring
    linarith only [hge, hF2_ge, h4, hdiv_nn, hkM_nn, hz_nn]
  have hfac : singularSeriesMod N q₁ * F1 * F2 * F3 - singularSeriesMod N q₁ =
      singularSeriesMod N q₁ * (F1 * F2 * F3 - 1) := by ring
  rw [hfac, abs_mul, abs_of_pos hS_pos]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hprod_lower, hprod_upper⟩) hS_pos.le

/-- Exact factorization of the harmonic sum over `cfg.activeProducts N` when windows are separated. -/
lemma sum_activeProducts_inv_eq_prod {k : ℕ} {cfg : WindowConfig k} {N : ℕ}
    (hsep : cfg.WindowsSeparated N) :
    ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) =
      ∏ i : Fin k, ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ) := by
  unfold WindowConfig.activeProducts
  rw [Finset.sum_image]
  · rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [one_div]
  · intro r₁ hr₁ r₂ hr₂ heq
    exact WindowConfig.activeProducts_unique_factorization hsep
      (Fintype.mem_piFinset.mp hr₁) (Fintype.mem_piFinset.mp hr₂) heq

/-- **Harmonic Window Prime Product Asymptotic under `QRH σ₀`**:
Under `QRH σ₀`, for any `WindowConfig k`, there exists `C > 0` such that eventually:
`|(∏ i : Fin k, ∑ q ∈ cfg.primeWindow N i, 1 / q) - cfg.windowConstant| ≤ C * (log N)^(-10)`. -/
theorem harmonic_window_prod_asymp {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (cfg : WindowConfig k) :
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      |(∏ i : Fin k, ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) - cfg.windowConstant| ≤
        C * (Real.log (N : ℝ)) ^ (-10 : ℝ) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have h1mσ₁ : 0 < 1 - σ₁ := by dsimp [σ₁]; linarith [hQRH.2.1]
  have hγ_pos : 0 < (1 - σ₁) / 2 := half_pos h1mσ₁
  obtain ⟨C_h, hC_h_pos, hC_h⟩ := qrh_harmonic_prime_window hQRH
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Single-window bound for each `i : Fin k`.
  have hwin : ∀ i : Fin k, ∀ᶠ N : ℕ in atTop,
      |(∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) - Real.log (cfg.c i)| ≤
        (C_h * (1 + 2 / ((1 - σ₁) / 2)) ^ 2 + C_h + 2) * (Real.log (N : ℝ)) ^ (-10 : ℝ) := by
    intro i
    have hα_pos : 0 < cfg.α i := cfg.hα_pos i
    have hlam_ge : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (cfg.α i) ≤ cfg.lam N i := by
      filter_upwards [hlog_top.eventually (eventually_gt_atTop 1)] with N hL1
      unfold WindowConfig.lam
      split_ifs
      · exact le_rfl
      · have hr1 : 1 ≤ cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
        exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hL1]) _) (one_le_pow₀ hr1)
    have hlam_top : Tendsto (fun N : ℕ => cfg.lam N i) atTop atTop := by
      have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (cfg.α i)) atTop atTop :=
        (tendsto_rpow_atTop hα_pos).comp hlog_top
      exact tendsto_atTop_mono' atTop hlam_ge hpow
    have hdec := eventually_exp_neg_rpow_le_log_rpow hγ_pos hα_pos 12
    filter_upwards [hlam_ge, hlam_top.eventually (eventually_gt_atTop 2), hdec,
        hlog_top.eventually (eventually_gt_atTop 4), eventually_gt_atTop (4 : ℕ)]
      with N hlam_lb hlam2 hdecN hL4 hN4
    set L : ℝ := Real.log (N : ℝ)
    set A_i : ℝ := Real.exp (cfg.lam N i)
    set B_i : ℝ := Real.exp (cfg.c i * cfg.lam N i)
    have hL_pos : 0 < L := by linarith only [hL4]
    have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
    have hAi_ge2 : 2 ≤ A_i := by
      dsimp [A_i]; linarith only [Real.add_one_le_exp (cfg.lam N i), hlam2]
    have hAi_lt_Bi : A_i < B_i :=
      Real.exp_strictMono (lt_mul_of_one_lt_left (by linarith only [hlam2]) (cfg.hc i))
    have hAi_pos : 0 < A_i := Real.exp_pos _
    -- Exact Finset identity `cfg.primeWindow N i = ((Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (¬ · ∣ N)`.
    have hwin_eq : cfg.primeWindow N i =
        ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => ¬ q ∣ N) := by
      ext q
      rw [WindowConfig.mem_primeWindow_iff]
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      have hlo : ⌊A_i⌋₊ < q ↔ A_i < (q : ℝ) := Nat.floor_lt hAi_pos.le
      have hhi : q ≤ ⌊B_i⌋₊ ↔ (q : ℝ) ≤ B_i := Nat.le_floor_iff (Real.exp_pos _).le
      rw [hlo, hhi]; tauto
    -- Strip `q ∣ N`: error `≤ 2 * L / A_i`.
    have hstrip_N : |(∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) -
          (∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))| ≤
        2 * L / A_i := by
      rw [hwin_eq]
      have hsp := Finset.sum_filter_add_sum_filter_not ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime)
        (fun q => ¬ q ∣ N) (fun q => (1 : ℝ) / (q : ℝ))
      have hdiff : (∑ q ∈ ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => ¬ q ∣ N),
            (1 : ℝ) / (q : ℝ)) -
          (∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) =
          - ∑ q ∈ ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => q ∣ N), (1 : ℝ) / (q : ℝ) := by
        have heq : ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => ¬ ¬ q ∣ N) =
            ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => q ∣ N) := by
          ext q; simp
        rw [heq] at hsp; linarith only [hsp]
      rw [hdiff, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      have hsub : ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => q ∣ N) ⊆ N.primeFactors := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
        exact Nat.mem_primeFactors.mpr ⟨hq.1.2, hq.2, by omega⟩
      calc ∑ q ∈ ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => q ∣ N), (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ ((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => q ∣ N), (1 : ℝ) / A_i := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq_gt : A_i < (q : ℝ) := (Nat.floor_lt hAi_pos.le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
            exact one_div_le_one_div_of_le hAi_pos hq_gt.le
        _ = ((((Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime).filter (fun q => q ∣ N)).card : ℝ) * (1 / A_i) := by simp
        _ ≤ (N.primeFactors.card : ℝ) * (1 / A_i) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ (2 * L) * (1 / A_i) := mul_le_mul_of_nonneg_right (omega_le_two_mul_log (show 2 ≤ N by omega)) (by positivity)
        _ = 2 * L / A_i := by ring
    -- Main QRH prime harmonic window bound.
    have hqrh_win := hC_h A_i B_i hAi_ge2 hAi_lt_Bi
    have hlog_ratio : Real.log (Real.log B_i / Real.log A_i) = Real.log (cfg.c i) := by
      dsimp [A_i, B_i]
      rw [Real.log_exp, Real.log_exp, mul_div_cancel_right₀ _ (by linarith only [hlam2])]
    rw [hlog_ratio] at hqrh_win
    -- Bound `A_i^(σ₁ - 1) * (log(2 A_i))^2`, `1 / A_i`, and `2 * L / A_i` via `exp(-γ * L^(α i)) ≤ L^(-12)`.
    set γ : ℝ := (1 - σ₁) / 2
    have hA_pow : A_i ^ (-γ) ≤ L ^ (-12 : ℝ) := by
      have h1 : A_i ^ (-γ) = Real.exp (-γ * cfg.lam N i) := by
        dsimp [A_i]; rw [← Real.exp_mul]; congr 1; ring
      rw [h1]
      calc Real.exp (-γ * cfg.lam N i)
          ≤ Real.exp (-γ * L ^ (cfg.α i)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hγ_pos, hlam_lb])
        _ ≤ L ^ (-12 : ℝ) := by simpa [γ, L] using hdecN
    have hA_inv : 1 / A_i ≤ L ^ (-12 : ℝ) := by
      have hγ_le1 : γ ≤ 1 := by dsimp [γ, σ₁]; linarith [hQRH.1]
      have h1 : 1 / A_i = A_i ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
      rw [h1]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hAi_ge2]) (by linarith only [hγ_le1])).trans hA_pow
    have hlog2A_le : Real.log (2 * A_i) ≤ (1 + 2 / γ) * A_i ^ (γ / 2) := by
      have hlogA := log_le_inv_mul_rpow (by linarith only [hAi_ge2] : (1 : ℝ) ≤ A_i) (half_pos hγ_pos)
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have hA_ge1 : 1 ≤ A_i ^ (γ / 2) := Real.one_le_rpow (by linarith only [hAi_ge2]) (half_pos hγ_pos).le
      rw [Real.log_mul (by norm_num) hAi_pos.ne']
      have hinv2 : 1 / (γ / 2) = 2 / γ := by field_simp [hγ_pos.ne']
      rw [hinv2] at hlogA
      nlinarith only [hlog2, hlogA, hA_ge1]
    have hterm1 : A_i ^ (σ₁ - 1) * (Real.log (2 * A_i)) ^ 2 ≤ (1 + 2 / γ) ^ 2 * L ^ (-12 : ℝ) := by
      have hsq : (Real.log (2 * A_i)) ^ 2 ≤ (1 + 2 / γ) ^ 2 * A_i ^ γ := by
        have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hAi_ge2])) hlog2A_le 2
        have h2 : (A_i ^ (γ / 2)) ^ 2 = A_i ^ γ := by
          rw [← Real.rpow_natCast (A_i ^ (γ / 2)) 2, ← Real.rpow_mul hAi_pos.le]; congr 1; ring
        calc (Real.log (2 * A_i)) ^ 2 ≤ ((1 + 2 / γ) * A_i ^ (γ / 2)) ^ 2 := h1
          _ = (1 + 2 / γ) ^ 2 * (A_i ^ (γ / 2)) ^ 2 := by ring
          _ = (1 + 2 / γ) ^ 2 * A_i ^ γ := by rw [h2]
      have hcomb : A_i ^ (σ₁ - 1) * A_i ^ γ = A_i ^ (-γ) := by
        rw [← Real.rpow_add hAi_pos]; congr 1; dsimp [γ]; ring
      calc A_i ^ (σ₁ - 1) * (Real.log (2 * A_i)) ^ 2
          ≤ A_i ^ (σ₁ - 1) * ((1 + 2 / γ) ^ 2 * A_i ^ γ) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hAi_pos.le _)
        _ = (1 + 2 / γ) ^ 2 * (A_i ^ (σ₁ - 1) * A_i ^ γ) := by ring
        _ = (1 + 2 / γ) ^ 2 * A_i ^ (-γ) := by rw [hcomb]
        _ ≤ (1 + 2 / γ) ^ 2 * L ^ (-12 : ℝ) := mul_le_mul_of_nonneg_left hA_pow (sq_nonneg _)
    have hL_abs1 : L ^ (-12 : ℝ) ≤ L ^ (-10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hL_abs2 : L * L ^ (-12 : ℝ) ≤ L ^ (-10 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have htri := abs_add_le ((∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) -
        (∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)))
      ((∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) - Real.log (cfg.c i))
    have heq_sub : ((∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) -
          (∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) +
        ((∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) - Real.log (cfg.c i)) =
        (∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) - Real.log (cfg.c i) := by ring
    rw [heq_sub] at htri
    have hqrh_le : C_h * (A_i ^ (σ₁ - 1) * (Real.log (2 * A_i)) ^ 2 + 1 / A_i) ≤
        (C_h * (1 + 2 / γ) ^ 2 + C_h) * L ^ (-10 : ℝ) := by
      have h1 : A_i ^ (σ₁ - 1) * (Real.log (2 * A_i)) ^ 2 + 1 / A_i ≤
          ((1 + 2 / γ) ^ 2 + 1) * L ^ (-10 : ℝ) := by
        have ha : (1 + 2 / γ) ^ 2 * L ^ (-12 : ℝ) ≤ (1 + 2 / γ) ^ 2 * L ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_left hL_abs1 (sq_nonneg _)
        linarith only [hterm1, ha, hA_inv, hL_abs1]
      calc C_h * (A_i ^ (σ₁ - 1) * (Real.log (2 * A_i)) ^ 2 + 1 / A_i)
          ≤ C_h * (((1 + 2 / γ) ^ 2 + 1) * L ^ (-10 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hC_h_pos.le
        _ = (C_h * (1 + 2 / γ) ^ 2 + C_h) * L ^ (-10 : ℝ) := by ring
    have hstrip_le : 2 * L / A_i ≤ 2 * L ^ (-10 : ℝ) := by
      calc 2 * L / A_i = 2 * L * (1 / A_i) := by ring
        _ ≤ 2 * L * L ^ (-12 : ℝ) := mul_le_mul_of_nonneg_left hA_inv (by positivity)
        _ = 2 * (L * L ^ (-12 : ℝ)) := by ring
        _ ≤ 2 * L ^ (-10 : ℝ) := mul_le_mul_of_nonneg_left hL_abs2 (by norm_num)
    have hqrh_win' : |(∑ q ∈ (Finset.Ioc ⌊A_i⌋₊ ⌊B_i⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) -
        Real.log (cfg.c i)| ≤ C_h * (A_i ^ (σ₁ - 1) * (Real.log (2 * A_i)) ^ 2 + 1 / A_i) := hqrh_win
    linarith only [htri, hstrip_N, hstrip_le, hqrh_win', hqrh_le]
  -- Combine across `i : Fin k` via `abs_prod_sub_prod_le`.
  set C₁ : ℝ := C_h * (1 + 2 / ((1 - σ₁) / 2)) ^ 2 + C_h + 2
  have hC₁_pos : 0 < C₁ := by positivity
  set M_c : ℝ := 1 + ∑ i : Fin k, Real.log (cfg.c i)
  have hM_c_ge1 : 1 ≤ M_c := by
    have : 0 ≤ ∑ i : Fin k, Real.log (cfg.c i) := Finset.sum_nonneg fun i _ => (Real.log_pos (cfg.hc i)).le
    dsimp [M_c]; linarith only [this]
  set C : ℝ := (k : ℝ) * (M_c + 1) ^ k * C₁ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i : Fin k,
      |(∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) - Real.log (cfg.c i)| ≤
        C₁ * (Real.log (N : ℝ)) ^ (-10 : ℝ) := Filter.eventually_all.mpr hwin
  have hsmall : ∀ᶠ N : ℕ in atTop, C₁ * (Real.log (N : ℝ)) ^ (-10 : ℝ) ≤ 1 := by
    have ht : Tendsto (fun N : ℕ => C₁ * (Real.log (N : ℝ)) ^ (-10 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp hlog_top).const_mul C₁
    exact (ht.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => h.le
  filter_upwards [hall, hsmall, hlog_top.eventually (eventually_gt_atTop 1)] with N hN hsm hL1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith only [hL1]
  have hM_bound : ∀ i : Fin k,
      |∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)| ≤ M_c + 1 ∧ |Real.log (cfg.c i)| ≤ M_c + 1 := by
    intro i
    have hlogi_pos : 0 < Real.log (cfg.c i) := Real.log_pos (cfg.hc i)
    have hlogi_le : Real.log (cfg.c i) ≤ M_c := by
      have h1 : Real.log (cfg.c i) ≤ ∑ j : Fin k, Real.log (cfg.c j) :=
        Finset.single_le_sum (fun j _ => (Real.log_pos (cfg.hc j)).le) (Finset.mem_univ i)
      dsimp [M_c]; linarith only [h1]
    have h2 : |Real.log (cfg.c i)| ≤ M_c + 1 := by
      rw [abs_of_pos hlogi_pos]; linarith only [hlogi_le]
    have h1 : |∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)| ≤ M_c + 1 := by
      have hsub := hN i
      have htri := abs_add_le ((∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ)) - Real.log (cfg.c i))
        (Real.log (cfg.c i))
      rw [sub_add_cancel, abs_of_pos hlogi_pos] at htri
      linarith only [htri, hsub, hsm, hlogi_le]
    exact ⟨h1, h2⟩
  have hprod := abs_prod_sub_prod_le (Finset.univ : Finset (Fin k))
    (fun i => ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ))
    (fun i => Real.log (cfg.c i))
    (M := M_c + 1) (ε := C₁ * (Real.log (N : ℝ)) ^ (-10 : ℝ))
    (by linarith only [hM_c_ge1]) (by positivity)
    (fun i _ => (hM_bound i).1) (fun i _ => (hM_bound i).2) (fun i _ => hN i)
  unfold WindowConfig.windowConstant
  have hpow_le : (M_c + 1) ^ (k - 1) ≤ (M_c + 1) ^ k :=
    pow_le_pow_right₀ (by linarith only [hM_c_ge1]) (Nat.sub_le k 1)
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  calc _ ≤ (k : ℝ) * (M_c + 1) ^ (k - 1) * (C₁ * (Real.log (N : ℝ)) ^ (-10 : ℝ)) := hprod
    _ = ((k : ℝ) * (M_c + 1) ^ (k - 1) * C₁) * (Real.log (N : ℝ)) ^ (-10 : ℝ) := by ring
    _ ≤ C * (Real.log (N : ℝ)) ^ (-10 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
        have h1 : (k : ℝ) * (M_c + 1) ^ (k - 1) * C₁ ≤ (k : ℝ) * (M_c + 1) ^ k * C₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg k)) hC₁_pos.le
        dsimp [C]; linarith only [h1]

/-- Exact rewriting of the `z`-sieved sum as a sum over `a ∈ cfg.activeProducts N` of
`z`-rough shifted primes `ℓ ∈ (A_a, B_a]`. -/
private lemma sieved_sum_eq_sum_activeProducts {k : ℕ} (cfg : WindowConfig k)
    {N q₁ a₀ z : ℕ} {η : ℝ} {w : ℝ → ℝ}
    (hN_pos : 0 < N) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hscale : ∀ a ∈ cfg.activeProducts N, 0 < a ∧ (a : ℝ) < (η / 2) * (N : ℝ))
    (hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t → w (t / (N : ℝ)) = 0) :
    (∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
        w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ)) =
      ∑ a ∈ cfg.activeProducts N,
        ∑ ℓ ∈ (Finset.Ioc ⌊(η / 2) * (N : ℝ) / (a : ℝ)⌋₊ ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊).filter
          (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ Nat.Coprime (N - a * ℓ) (primorial z)),
          w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ)) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let F_n : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ =>
    (η / 2) * (N : ℝ) < (n : ℝ) ∧ (n : ℝ) < (1 - η / 2) * (N : ℝ) ∧ n ≡ a₀ [MOD q₁])
  have hLHS_Fn : (∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
        w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ)) =
      ∑ n ∈ F_n, w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ) := by
    have hsub : F_n ⊆ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]) := by
      intro n hn
      simp only [F_n, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      have hlt : (n : ℝ) < (N : ℝ) := by nlinarith only [hn.2.2.1, hη0, hNR_pos]
      exact ⟨by exact_mod_cast hlt, hn.2.2.2⟩
    symm
    refine Finset.sum_subset hsub fun n hn hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    have hout : (n : ℝ) ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ (n : ℝ) := by
      by_contra h
      push Not at h
      have hn1 : 1 ≤ n := by
        have : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) h.1
        exact_mod_cast (show 0 < n by exact_mod_cast this)
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn.1.le⟩, h.1, h.2, hn.2⟩)
    rw [hwN_van (n : ℝ) hout, zero_mul, zero_mul]
  rw [hLHS_Fn]
  have hswap : (∑ n ∈ F_n, w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ)) =
      ∑ a ∈ cfg.activeProducts N,
        ∑ n ∈ F_n.filter (fun n => Nat.Coprime n (primorial z) ∧ a ∣ (N - n) ∧ ((N - n) / a).Prime),
          w ((n : ℝ) / (N : ℝ)) := by
    have h1 : ∀ n ∈ F_n,
        w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ) =
        ∑ a ∈ cfg.activeProducts N,
          if Nat.Coprime n (primorial z) ∧ a ∣ (N - n) ∧ ((N - n) / a).Prime then
            w ((n : ℝ) / (N : ℝ))
          else 0 := by
      intro n hn
      have hn1 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hrough : roughInd z n = if Nat.Coprime n (primorial z) then (1 : ℝ) else 0 := by
        unfold roughInd; simp [isRough_iff_coprime_primorial hn1]
      rw [hrough]
      unfold G_k
      rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : Nat.Coprime n (primorial z) <;>
        by_cases h1 : a ∣ (N - n) <;>
        by_cases h2 : ((N - n) / a).Prime <;> simp [hc, h1, h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha_pos, ha_lt⟩ := hscale a ha
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  set A_a : ℕ := ⌊(η / 2) * (N : ℝ) / (a : ℝ)⌋₊
  set B_a : ℕ := ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊
  have haB_lt : (a : ℝ) * (B_a : ℝ) < (N : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (by nlinarith only [hη1, hNR_pos]) haR_pos.le :
      0 ≤ (1 - η / 2) * (N : ℝ) / (a : ℝ))
    have h2 := mul_lt_mul_of_pos_left h1 haR_pos
    rw [mul_add, mul_div_cancel₀ _ haR_pos.ne', mul_one] at h2
    linarith only [h2, ha_lt]
  let L_a : Finset ℕ := (Finset.Ioc A_a B_a).filter
    (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ Nat.Coprime (N - a * ℓ) (primorial z))
  let L_strict : Finset ℕ := L_a.filter (fun ℓ : ℕ => (a : ℝ) * (ℓ : ℝ) < (1 - η / 2) * (N : ℝ))
  have hdrop : ∑ ℓ ∈ L_a, w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ)) =
      ∑ ℓ ∈ L_strict, w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ℓ hℓ hnot => ?_
    have hℓ_ge : (1 - η / 2) * (N : ℝ) ≤ (a : ℝ) * (ℓ : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hnot (Finset.mem_filter.mpr ⟨hℓ, hlt⟩)
    have hℓ_leB : ℓ ≤ B_a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).2
    have haℓ_lt : a * ℓ < N := by
      have h1 : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ_leB) haR_pos.le).trans_lt haB_lt
      exact_mod_cast h1
    have hsub_le : ((N - a * ℓ : ℕ) : ℝ) ≤ (η / 2) * (N : ℝ) := by
      rw [Nat.cast_sub haℓ_lt.le, Nat.cast_mul]; linarith only [hℓ_ge]
    exact hwN_van _ (Or.inl hsub_le)
  rw [hdrop]
  refine Finset.sum_bij (fun n _ => (N - n) / a) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [F_n, L_strict, L_a, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨⟨_, _⟩, hlo, hhi, hmod⟩, hcop, hdvd, hpr⟩ := hn
    have hn_lt : n < N := by
      have : (n : ℝ) < (N : ℝ) := by nlinarith only [hhi, hη0, hNR_pos]
      exact_mod_cast this
    have hmul : a * ((N - n) / a) = N - n := Nat.mul_div_cancel' hdvd
    have hsub_eq : N - a * ((N - n) / a) = n := by omega
    have haℓR : (a : ℝ) * (((N - n) / a : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := by
      have h1 : ((a * ((N - n) / a) : ℕ) : ℝ) = ((N - n : ℕ) : ℝ) := by exact_mod_cast hmul
      rwa [Nat.cast_mul, Nat.cast_sub hn_lt.le] at h1
    have hA_lt : A_a < (N - n) / a := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ haR_pos, mul_comm]; linarith only [haℓR, hhi]
    have hB_ge : (N - n) / a ≤ B_a := by
      have h1 : (((N - n) / a : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ haR_pos, mul_comm]; linarith only [haℓR, hlo]
      exact_mod_cast h1.trans (Nat.le_ceil _)
    refine ⟨⟨⟨hA_lt, hB_ge⟩, hpr, by rwa [hsub_eq], by rwa [hsub_eq]⟩, by linarith only [haℓR, hlo]⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [F_n, Finset.mem_filter] at hn₁ hn₂
    have h1 : n₁ < N := by
      have : (n₁ : ℝ) < (N : ℝ) := by nlinarith only [hn₁.1.2.2.1, hη0, hNR_pos]
      exact_mod_cast this
    have h2 : n₂ < N := by
      have : (n₂ : ℝ) < (N : ℝ) := by nlinarith only [hn₂.1.2.2.1, hη0, hNR_pos]
      exact_mod_cast this
    have hsub : N - n₁ = N - n₂ := by
      rw [← Nat.mul_div_cancel' hn₁.2.2.1, ← Nat.mul_div_cancel' hn₂.2.2.1, heq]
    omega
  · intro ℓ hℓ
    simp only [F_n, L_strict, L_a, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hℓ ⊢
    obtain ⟨⟨⟨hA, _⟩, hpr, hmod, hcop⟩, hlt_hi⟩ := hℓ
    have hlt_lo : (η / 2) * (N : ℝ) < (a : ℝ) * (ℓ : ℝ) := by
      have h1 := (Nat.floor_lt (by positivity : 0 ≤ (η / 2) * (N : ℝ) / (a : ℝ))).mp hA
      have h2 := (div_lt_iff₀ haR_pos).mp h1
      linarith only [h2]
    have haℓ_lt : a * ℓ < N := by
      have : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by rw [Nat.cast_mul]; nlinarith only [hlt_hi, hη0, hNR_pos]
      exact_mod_cast this
    have hnR : ((N - a * ℓ : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) * (ℓ : ℝ) := by
      rw [Nat.cast_sub haℓ_lt.le, Nat.cast_mul]
    have hsub_sub : N - (N - a * ℓ) = a * ℓ := by omega
    refine ⟨N - a * ℓ, ?_, by rw [hsub_sub, Nat.mul_div_cancel_left ℓ ha_pos]⟩
    refine ⟨⟨⟨by omega, Nat.sub_le N (a * ℓ)⟩, by linarith only [hnR, hlt_hi],
      by linarith only [hnR, hlt_lo], hmod⟩, hcop, ?_, ?_⟩
    · rw [hsub_sub]; exact dvd_mul_right a ℓ
    · rw [hsub_sub, Nat.mul_div_cancel_left ℓ ha_pos]; exact hpr
  · intro n hn
    simp only [F_n, Finset.mem_filter] at hn
    have hn_lt : n < N := by
      have : (n : ℝ) < (N : ℝ) := by nlinarith only [hn.1.2.2.1, hη0, hNR_pos]
      exact_mod_cast this
    have hmul : a * ((N - n) / a) = N - n := Nat.mul_div_cancel' hn.2.2.1
    have hsub : N - a * ((N - n) / a) = n := by omega
    rw [hsub]

/-- Per-divisor remainder bound `|R_d| ≤ 32 * M_w * C_π * N^{σ₁} * L²` for `d ∣ primorial z`
with `(d : ℝ) ≤ N^{δ₁}`, split out of `sieved_sum_per_a_brun` for modularity. -/
private lemma sieved_sum_per_a_Rd_bound {N q₁ a₀ z a d A_a B_a : ℕ}
    {σ₀ δ₁ M_w C_π u_lo u_hi X_a : ℝ} {w f_w f_w' li : ℝ → ℝ}
    (hN4 : 4 < N) (hq₁ : 0 < q₁) (ha_pos : 0 < a) (hσ₁_pos : 0 < (1 + σ₀) / 2)
    (h2δ_le1 : 2 * δ₁ ≤ 1) (hMw_nn : 0 ≤ M_w) (hC_π_pos : 0 < C_π)
    (hadm : AdmissibleResidue N q₁ a₀) (haN : Nat.Coprime a N) (haq1 : Nat.Coprime a q₁)
    (hq1N : (q₁ : ℝ) ≤ (N : ℝ) ^ δ₁) (hd1 : 1 ≤ d) (hdP : d ∣ primorial z)
    (hd_le : (d : ℝ) ≤ (N : ℝ) ^ δ₁)
    (hA_le_ulo : (A_a : ℝ) ≤ u_lo) (huhi_le_B : u_hi ≤ (B_a : ℝ))
    (hA_gt_z : z < A_a) (hA_ge2 : 2 ≤ A_a) (hAB : A_a ≤ B_a)
    (haB_lt : (a : ℝ) * (B_a : ℝ) < (N : ℝ)) (hB_le_N : (B_a : ℝ) ≤ (N : ℝ))
    (hBA_len : (B_a : ℝ) - (A_a : ℝ) ≤ (N : ℝ) / (a : ℝ))
    (hMw : ∀ x : ℝ, |deriv w x| ≤ M_w)
    (hf_w_eq : ∀ u : ℝ, f_w u = w (1 - (a : ℝ) * u / (N : ℝ)))
    (hf_w'_eq : ∀ u : ℝ, f_w' u = -((a : ℝ) / (N : ℝ)) * deriv w (1 - (a : ℝ) * u / (N : ℝ)))
    (hf_w_deriv : ∀ u : ℝ, HasDerivAt f_w (f_w' u) u)
    (hf_w'_cont : Continuous f_w')
    (hf_w_van_lo : ∀ u : ℝ, u ≤ u_lo → f_w u = 0 ∧ f_w' u = 0)
    (hf_w_van_hi : ∀ u : ℝ, u_hi ≤ u → f_w u = 0 ∧ f_w' u = 0)
    (hli_eq : ∀ u : ℝ, li u = ∫ t in (2 : ℝ)..u, 1 / Real.log t)
    (hli_deriv : ∀ u : ℝ, 2 ≤ u → HasDerivAt li (1 / Real.log u) u)
    (hX_eq : X_a = (1 / (Nat.totient q₁ : ℝ)) * (- ∫ u in (A_a : ℝ)..(B_a : ℝ), li u * f_w' u))
    (hC_π : ∀ (Q : ℕ) [NeZero Q] (b : ℕ), Nat.Coprime b Q → ∀ x : ℝ, 2 ≤ x →
      |(∑ _p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
        (1 / (Nat.totient Q : ℝ)) * (∫ u in (2 : ℝ)..x, 1 / Real.log u)| ≤
        C_π * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2) :
    let L_a : Finset ℕ := (Finset.Ioc A_a B_a).filter (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁])
    |(∑ ℓ ∈ L_a.filter (fun ℓ => d ∣ (N - a * ℓ)), w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ))) -
      (∏ p ∈ d.primeFactors, g_sieve a N q₁ p) * X_a| ≤
      32 * M_w * C_π * (N : ℝ) ^ ((1 + σ₀) / 2) * (Real.log (N : ℝ)) ^ 2 := by
  intro L_a
  set σ₁ : ℝ := (1 + σ₀) / 2
  set L : ℝ := Real.log (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hP_sq : Squarefree (primorial z) := squarefree_primorial z
  by_cases hcop : Nat.Coprime d N ∧ Nat.Coprime d a ∧ Nat.Coprime d q₁
  · -- Coprime case: `∏ g_sieve = 1 / φ(d)` and CRT + Abel summation + `hC_π`.
    have hg_d : (∏ p ∈ d.primeFactors, g_sieve a N q₁ p) = (1 : ℝ) / (Nat.totient d : ℝ) := by
      have hdsq : Squarefree d := hP_sq.squarefree_of_dvd hdP
      rw [totient_of_squarefree hdsq, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnotdvd : ¬ p ∣ a * N * q₁ := by
        intro hdvd
        have hcop_prod : Nat.Coprime d (a * N * q₁) := (hcop.2.1.mul_right hcop.1).mul_right hcop.2.2
        exact hpr.not_dvd_one (hcop_prod.gcd_eq_one ▸ Nat.dvd_gcd hpd hdvd)
      unfold g_sieve
      simp only [hnotdvd, ↓reduceIte, one_div]
      rw [Nat.cast_sub hpr.one_le, Nat.cast_one]
    obtain ⟨b, hb_cop, hb_iff⟩ := exists_coprime_residue_crt hadm Nat.one_pos hd1
      (Nat.coprime_one_left q₁) (Nat.coprime_one_left d) hcop.2.2
      (Nat.coprime_one_left N) hcop.1 (Nat.coprime_one_right a) hcop.2.1.symm haq1
    simp only [one_mul] at hb_cop hb_iff
    set Q : ℕ := d * q₁
    have hQ_pos : 0 < Q := Nat.mul_pos hd1 hq₁
    have : NeZero Q := ⟨hQ_pos.ne'⟩
    let a_seq : ℕ → ℝ := fun ℓ => if ℓ.Prime ∧ ℓ ≡ b [MOD Q] then (1 : ℝ) else 0
    let S_Q : ℕ → ℝ := fun n => ∑ ℓ ∈ Finset.Icc 1 n, a_seq ℓ
    have hsum_eq_abel : (∑ ℓ ∈ L_a.filter (fun ℓ => d ∣ (N - a * ℓ)), w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ))) =
        ∑ ℓ ∈ Finset.Ioc A_a B_a, a_seq ℓ * f_w (ℓ : ℝ) := by
      have hfilt_eq : L_a.filter (fun ℓ => d ∣ (N - a * ℓ)) =
          (Finset.Ioc A_a B_a).filter (fun ℓ => ℓ.Prime ∧ ℓ ≡ b [MOD Q]) := by
        ext ℓ; simp only [L_a, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hIoc, hpr, hmod⟩, hdvd⟩
          have haℓ_le : a * ℓ ≤ N := by
            have hle : ℓ ≤ B_a := (Finset.mem_Ioc.mp hIoc).2
            have : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by
              rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) haR_pos.le).trans_lt haB_lt
            exact_mod_cast this.le
          exact ⟨hIoc, hpr, (hb_iff ℓ haℓ_le).mp ⟨hmod, hdvd⟩⟩
        · rintro ⟨hIoc, hpr, hmod⟩
          have haℓ_le : a * ℓ ≤ N := by
            have hle : ℓ ≤ B_a := (Finset.mem_Ioc.mp hIoc).2
            have : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by
              rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) haR_pos.le).trans_lt haB_lt
            exact_mod_cast this.le
          have ⟨h1, h2⟩ := (hb_iff ℓ haℓ_le).mpr hmod
          exact ⟨⟨hIoc, hpr, h1⟩, h2⟩
      rw [hfilt_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hle : ℓ ≤ B_a := (Finset.mem_Ioc.mp hℓ).2
      have haℓ_le : a * ℓ ≤ N := by
        have : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by
          rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) haR_pos.le).trans_lt haB_lt
        exact_mod_cast this.le
      have hw_eq : w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ)) = f_w (ℓ : ℝ) := by
        rw [hf_w_eq]; congr 1
        rw [Nat.cast_sub haℓ_le, Nat.cast_mul, sub_div, div_self hNR_pos.ne']
      dsimp [a_seq]; split_ifs <;> simp [hw_eq]
    have habel := abel_summation_real hAB a_seq (f := f_w) (f' := f_w')
      (fun u _ => hf_w_deriv u) hf_w'_cont.continuousOn
    dsimp only at habel
    rw [(hf_w_van_hi _ huhi_le_B).1, (hf_w_van_lo _ hA_le_ulo).1, mul_zero, mul_zero, sub_self, zero_sub] at habel
    change ∑ ℓ ∈ Finset.Ioc A_a B_a, a_seq ℓ * f_w (ℓ : ℝ) =
      - ∫ u in (A_a : ℝ)..(B_a : ℝ), S_Q ⌊u⌋₊ * f_w' u at habel
    have hgX_eq : (∏ p ∈ d.primeFactors, g_sieve a N q₁ p) * X_a =
        - ∫ u in (A_a : ℝ)..(B_a : ℝ), ((1 / (Nat.totient Q : ℝ)) * li u) * f_w' u := by
      rw [hg_d, hX_eq, ← mul_assoc, mul_neg, ← intervalIntegral.integral_const_mul]
      congr 1
      have hφQ : (Nat.totient Q : ℝ) = (Nat.totient d : ℝ) * (Nat.totient q₁ : ℝ) := by
        dsimp [Q]; rw [Nat.totient_mul hcop.2.2, Nat.cast_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hφQ]; ring
    rw [hsum_eq_abel, habel, hgX_eq, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, abs_neg]
    have hABR : (A_a : ℝ) ≤ (B_a : ℝ) := by exact_mod_cast hAB
    have hint_S : IntervalIntegrable (fun u => S_Q ⌊u⌋₊ * f_w' u) volume (A_a : ℝ) (B_a : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABR]
      have hmeas : Measurable (fun u : ℝ => S_Q ⌊u⌋₊) :=
        (measurable_from_nat (f := S_Q)).comp Nat.measurable_floor
      have hbd : ∀ u ∈ Set.Icc (A_a : ℝ) (B_a : ℝ), |S_Q ⌊u⌋₊| ≤ ∑ ℓ ∈ Finset.Icc 1 B_a, |a_seq ℓ| := by
        intro u hu
        have hfl : ⌊u⌋₊ ≤ B_a := Nat.floor_le_of_le hu.2
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl) fun _ _ _ => abs_nonneg _)
      refine (hf_w'_cont.continuousOn.integrableOn_Icc.norm.const_mul (∑ ℓ ∈ Finset.Icc 1 B_a, |a_seq ℓ|)).mono'
        (hmeas.aestronglyMeasurable.mul hf_w'_cont.continuousOn.integrableOn_Icc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbd u hu) (abs_nonneg _)
    have hint_li : IntervalIntegrable (fun u => ((1 / (Nat.totient Q : ℝ)) * li u) * f_w' u) volume (A_a : ℝ) (B_a : ℝ) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hABR ?_
      have hli_c : ContinuousOn li (Set.Icc (A_a : ℝ) (B_a : ℝ)) := fun u hu =>
        (hli_deriv u ((by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans hu.1)).continuousAt.continuousWithinAt
      exact (continuousOn_const.mul hli_c).mul hf_w'_cont.continuousOn
    rw [← intervalIntegral.integral_sub hint_S hint_li]
    have hQ_le_N : (Q : ℝ) ≤ (N : ℝ) := by
      calc (Q : ℝ) = (d : ℝ) * (q₁ : ℝ) := by dsimp [Q]; push_cast; rfl
        _ ≤ (N : ℝ) ^ δ₁ * (N : ℝ) ^ δ₁ := mul_le_mul hd_le hq1N (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ (2 * δ₁) := by rw [← Real.rpow_add hNR_pos]; congr 1; ring
        _ ≤ (N : ℝ) := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) h2δ_le1).trans_eq
              (Real.rpow_one _)
    have hpt : ∀ u ∈ Set.uIoc (A_a : ℝ) (B_a : ℝ),
        ‖S_Q ⌊u⌋₊ * f_w' u - ((1 / (Nat.totient Q : ℝ)) * li u) * f_w' u‖ ≤
          (16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) * (M_w * ((a : ℝ) / (N : ℝ))) := by
      intro u hu
      rw [Set.uIoc_of_le hABR] at hu
      have hu2 : (2 : ℝ) ≤ u := (by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans hu.1.le
      have huN : u ≤ (N : ℝ) := hu.2.trans hB_le_N
      have hSQ_eq : S_Q ⌊u⌋₊ = ∑ _p ∈ (Finset.Icc 2 ⌊u⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ) := by
        dsimp [S_Q, a_seq]; rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨_, hp⟩, hpr, hm⟩ => ⟨⟨hpr.two_le, hp⟩, hpr, hm⟩,
          fun ⟨⟨_, hp⟩, hpr, hm⟩ => ⟨⟨hpr.one_le, hp⟩, hpr, hm⟩⟩
      have hQRH_u := hC_π Q b hb_cop u hu2
      rw [← hSQ_eq, ← hli_eq u] at hQRH_u
      have hlog_u : Real.log ((Q : ℝ) * u + 2) ≤ 4 * L := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
        have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN2]
        have h1 : (Q : ℝ) * u ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hQ_le_N huN (by linarith) hNR_pos.le
        have h2 : (N : ℝ) * (N : ℝ) + 2 ≤ (N : ℝ) ^ 4 := by nlinarith only [hN2, hNsq]
        calc Real.log ((Q : ℝ) * u + 2) ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) (by linarith only [h1, h2])
          _ = 4 * L := by rw [Real.log_pow]; push_cast; rfl
      have hu_err : |S_Q ⌊u⌋₊ - (1 / (Nat.totient Q : ℝ)) * li u| ≤ 16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
        have h1 : u ^ σ₁ ≤ (N : ℝ) ^ σ₁ := Real.rpow_le_rpow (by linarith) huN hσ₁_pos.le
        have h2 : (Real.log ((Q : ℝ) * u + 2)) ^ 2 ≤ (4 * L) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) * u by positivity])) hlog_u 2
        calc |S_Q ⌊u⌋₊ - (1 / (Nat.totient Q : ℝ)) * li u|
            ≤ C_π * u ^ σ₁ * (Real.log ((Q : ℝ) * u + 2)) ^ 2 := hQRH_u
          _ ≤ C_π * (N : ℝ) ^ σ₁ * (4 * L) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_π_pos.le) h2 (sq_nonneg _) (by positivity)
          _ = 16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by ring
      have hfw'_bd : |f_w' u| ≤ M_w * ((a : ℝ) / (N : ℝ)) := by
        rw [hf_w'_eq, abs_mul, abs_neg, abs_of_pos (div_pos haR_pos hNR_pos)]
        calc ((a : ℝ) / (N : ℝ)) * |deriv w _| ≤ ((a : ℝ) / (N : ℝ)) * M_w :=
              mul_le_mul_of_nonneg_left (hMw _) (by positivity)
          _ = M_w * ((a : ℝ) / (N : ℝ)) := by ring
      rw [← sub_mul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hu_err hfw'_bd (abs_nonneg _) (by positivity)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hABR)] at hint_bd
    calc _ ≤ ((16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) * (M_w * ((a : ℝ) / (N : ℝ)))) * ((N : ℝ) / (a : ℝ)) :=
          hint_bd.trans (mul_le_mul_of_nonneg_left hBA_len (by positivity))
      _ = 16 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by field_simp [haR_pos.ne', hNR_pos.ne']
      _ ≤ 32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
          have : 0 ≤ M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by positivity
          linarith only [this]
  · -- Non-coprime case: both `L_a.filter (d ∣ N - a * ·)` and `∏ g_sieve` vanish!
    have hg0 : (∏ p ∈ d.primeFactors, g_sieve a N q₁ p) = 0 := by
      have hnotcop : ¬ Nat.Coprime d (a * N * q₁) := fun hc =>
        hcop ⟨hc.coprime_dvd_right (dvd_trans (dvd_mul_left N a) (dvd_mul_right (a * N) q₁)),
          hc.coprime_dvd_right (dvd_trans (dvd_mul_right a N) (dvd_mul_right (a * N) q₁)),
          hc.coprime_dvd_right (dvd_mul_left q₁ (a * N))⟩
      have hgcd_ne1 : Nat.gcd d (a * N * q₁) ≠ 1 := fun h => hnotcop h
      let p := (Nat.gcd d (a * N * q₁)).minFac
      have hpr : p.Prime := Nat.minFac_prime hgcd_ne1
      have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpaNq : p ∣ a * N * q₁ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpd, by omega⟩
      exact Finset.prod_eq_zero hp_mem (by unfold g_sieve; simp [hpaNq])
    have hempty : L_a.filter (fun ℓ => d ∣ (N - a * ℓ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ℓ hℓ hdvd
      simp only [L_a, Finset.mem_filter, Finset.mem_Ioc] at hℓ
      have hℓz : z < ℓ := lt_trans hA_gt_z hℓ.1.1
      have haℓ_lt : a * ℓ < N := by
        have : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by
          rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ.1.2) haR_pos.le).trans_lt haB_lt
        exact_mod_cast this
      exact hcop (coprime_of_prime_sol_dvd hadm haN hdP hℓ.2.1 hℓz haℓ_lt hℓ.2.2 hdvd)
    rw [hempty, Finset.sum_empty, hg0, zero_mul, sub_self, abs_zero]
    positivity

/-- Derivative of the logarithmic integral `li(u) = ∫ t in 2..u, 1 / log t` for `u ≥ 2`. -/
private lemma li_hasDerivAt {u : ℝ} (hu : 2 ≤ u) :
    HasDerivAt (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / Real.log t) (1 / Real.log u) u := by
  have hint : IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume 2 u := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu fun t ht => ?_
    have ht0 : t ≠ 0 := by linarith only [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith only [ht.1])).ne'
    exact (continuousAt_const.div (Real.continuousAt_log ht0) hlog0).continuousWithinAt
  have hcont : ContinuousAt (fun t : ℝ => 1 / Real.log t) u := by
    have hu0 : u ≠ 0 := by linarith only [hu]
    have hlog0 : Real.log u ≠ 0 := (Real.log_pos (by linarith only [hu])).ne'
    exact continuousAt_const.div (Real.continuousAt_log hu0) hlog0
  exact intervalIntegral.integral_hasDerivAt_right hint
    (measurable_const.div Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- Integration by parts for `∫_{u_lo}^{u_hi} f_w(u) / log u du = - ∫_{A_a}^{B_a} li(u) * f_w'(u) du`. -/
private lemma integral_fw_div_log_eq_neg_integral_li {A_a B_a : ℕ} {u_lo u_hi : ℝ}
    {f_w f_w' : ℝ → ℝ}
    (hA_ge2 : 2 ≤ A_a) (hA_le_ulo : (A_a : ℝ) ≤ u_lo) (hu_le : u_lo ≤ u_hi)
    (huhi_le_B : u_hi ≤ (B_a : ℝ)) (hAB : A_a ≤ B_a)
    (hf_w_cont : Continuous f_w) (hf_w'_cont : Continuous f_w')
    (hf_w_deriv : ∀ u : ℝ, HasDerivAt f_w (f_w' u) u)
    (hf_w_van_lo : ∀ u : ℝ, u ≤ u_lo → f_w u = 0 ∧ f_w' u = 0)
    (hf_w_van_hi : ∀ u : ℝ, u_hi ≤ u → f_w u = 0 ∧ f_w' u = 0) :
    (∫ u in u_lo..u_hi, f_w u / Real.log u) =
      - ∫ u in (A_a : ℝ)..(B_a : ℝ), (∫ t in (2 : ℝ)..u, 1 / Real.log t) * f_w' u := by
  have hcont_fwlog : ∀ u v : ℝ, (A_a : ℝ) ≤ u → u ≤ v → v ≤ (B_a : ℝ) →
      IntervalIntegrable (fun t => f_w t / Real.log t) volume u v := by
    intro u v hu huv _
    refine ContinuousOn.intervalIntegrable_of_Icc huv fun t ht => ?_
    have ht2 : (2 : ℝ) ≤ t := (by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans (hu.trans ht.1)
    have ht0 : t ≠ 0 := by linarith only [ht2]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith only [ht2])).ne'
    exact (hf_w_cont.continuousAt.div (Real.continuousAt_log ht0) hlog0).continuousWithinAt
  have hleft0 : (∫ u in (A_a : ℝ)..u_lo, f_w u / Real.log u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hA_le_ulo] at hu
    rw [(hf_w_van_lo u hu.2).1, zero_div]
  have hright0 : (∫ u in u_hi..(B_a : ℝ), f_w u / Real.log u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le huhi_le_B] at hu
    rw [(hf_w_van_hi u hu.1).1, zero_div]
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_fwlog _ _ le_rfl hA_le_ulo (hu_le.trans huhi_le_B))
    (hcont_fwlog _ _ hA_le_ulo (hu_le.trans huhi_le_B) le_rfl)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_fwlog _ _ hA_le_ulo hu_le huhi_le_B)
    (hcont_fwlog _ _ (hA_le_ulo.trans hu_le) huhi_le_B le_rfl)
  have hext : (∫ u in u_lo..u_hi, f_w u / Real.log u) = ∫ u in (A_a : ℝ)..(B_a : ℝ), f_w u / Real.log u := by
    linarith only [hsp1, hsp2, hleft0, hright0]
  rw [hext]
  have hABR : (A_a : ℝ) ≤ (B_a : ℝ) := by exact_mod_cast hAB
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (A_a : ℝ)) (b := (B_a : ℝ))
    (u := fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / Real.log t) (u' := fun t => 1 / Real.log t)
    (v := f_w) (v' := f_w')
    (fun t ht => by
      rw [Set.uIcc_of_le hABR] at ht
      exact li_hasDerivAt ((by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans ht.1))
    (fun t _ => hf_w_deriv t)
    (by
      refine ContinuousOn.intervalIntegrable_of_Icc hABR fun t ht => ?_
      have ht2 : (2 : ℝ) ≤ t := (by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans ht.1
      have ht0 : t ≠ 0 := by linarith only [ht2]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith only [ht2])).ne'
      exact (continuousAt_const.div (Real.continuousAt_log ht0) hlog0).continuousWithinAt)
    (hf_w'_cont.intervalIntegrable _ _)
  rw [(hf_w_van_hi _ huhi_le_B).1, (hf_w_van_lo _ hA_le_ulo).1, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hcomm : (∫ t in (A_a : ℝ)..(B_a : ℝ), (1 / Real.log t) * f_w t) =
      ∫ u in (A_a : ℝ)..(B_a : ℝ), f_w u / Real.log u :=
    intervalIntegral.integral_congr fun t _ => by ring
  linarith only [hibp, hcomm]

/-- **Per-`a` 1D Brun Pure Sieve Evaluation** using `Sieve.brun_pure_sieve`, CRT,
Abel summation, integration by parts on `li`, and `QRHBounds.qrh_prime_ap_sum`. -/
private lemma sieved_sum_per_a_brun {N q₁ a₀ z a m : ℕ} {σ₀ η δ₁ M_w C_π : ℝ} {w : ℝ → ℝ}
    (hN4 : 4 < N) (hq₁ : 0 < q₁) (ha_pos : 0 < a) (hz3 : 3 ≤ z)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (hσ₁_pos : 0 < (1 + σ₀) / 2)
    (h2δ_le1 : 2 * δ₁ ≤ 1) (hMw_nn : 0 ≤ M_w) (hC_π_pos : 0 < C_π)
    (hadm : AdmissibleResidue N q₁ a₀) (haN : Nat.Coprime a N) (haq1 : Nat.Coprime a q₁)
    (ha_lt : (a : ℝ) < (η / 2) * (N : ℝ)) (haz_lt : (a : ℝ) * (z : ℝ) < (η / 16) * (N : ℝ))
    (hq1N : (q₁ : ℝ) ≤ (N : ℝ) ^ δ₁)
    (hzk : ((z : ℝ)) ^ (2 * m + 1) ≤ (N : ℝ) ^ δ₁)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1)
    (hMw : ∀ x : ℝ, |deriv w x| ≤ M_w)
    (hw_van : ∀ x : ℝ, x ≤ η / 2 ∨ 1 - η / 2 ≤ x → w x = 0 ∧ deriv w x = 0)
    (hC_π : ∀ (Q : ℕ) [NeZero Q] (b : ℕ), Nat.Coprime b Q → ∀ x : ℝ, 2 ≤ x →
      |(∑ _p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
        (1 / (Nat.totient Q : ℝ)) * (∫ u in (2 : ℝ)..x, 1 / Real.log u)| ≤
        C_π * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2) :
    let P := primorial z
    let A_a := ⌊(η / 2) * (N : ℝ) / (a : ℝ)⌋₊
    let B_a := ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊
    let X_a := (1 / (Nat.totient q₁ : ℝ)) *
      ∫ u in (((η / 2) * (N : ℝ)) / (a : ℝ))..(((1 - η / 2) * (N : ℝ)) / (a : ℝ)),
        w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u
    let W_a := ∏ p ∈ P.primeFactors, (1 - g_sieve a N q₁ p)
    let S_g := ∑ p ∈ P.primeFactors, g_sieve a N q₁ p
    let K := 2 * m + 1
    |(∑ ℓ ∈ (Finset.Ioc A_a B_a).filter
          (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ Nat.Coprime (N - a * ℓ) P),
          w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ))) - X_a * W_a| ≤
      X_a * (S_g ^ K / (K.factorial : ℝ)) * Real.exp S_g +
        ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
          (32 * M_w * C_π * (N : ℝ) ^ ((1 + σ₀) / 2) * (Real.log (N : ℝ)) ^ 2) := by
  intro P A_a B_a X_a W_a S_g K
  set σ₁ : ℝ := (1 + σ₀) / 2
  set L : ℝ := Real.log (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hzR_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hP_sq : Squarefree P := squarefree_primorial z
  have hdiv_bd := divisors_primorial_card_le_bound (show 1 ≤ z by omega) K
  -- Geometry of `[A_a, B_a]` vs `[u_lo, u_hi]`.
  set u_lo : ℝ := (η / 2) * (N : ℝ) / (a : ℝ)
  set u_hi : ℝ := (1 - η / 2) * (N : ℝ) / (a : ℝ)
  have hu_le : u_lo ≤ u_hi := div_le_div_of_nonneg_right (by nlinarith only [hη1, hNR_pos]) haR_pos.le
  have hu_hi_nn : 0 ≤ u_hi := div_nonneg (by nlinarith only [hη1, hNR_pos]) haR_pos.le
  have hA_le_ulo : (A_a : ℝ) ≤ u_lo := Nat.floor_le (by positivity)
  have huhi_le_B : u_hi ≤ (B_a : ℝ) := Nat.le_ceil u_hi
  have hA_gt_z : z < A_a := by
    have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
    have hgt : (z : ℝ) + 1 < u_lo := by
      dsimp [u_lo]; rw [lt_div_iff₀ haR_pos]; nlinarith only [haz_lt, hzR, haR_pos]
    have h1 : z + 1 ≤ A_a := Nat.le_floor (by push_cast; exact hgt.le)
    omega
  have hA_ge2 : 2 ≤ A_a := by omega
  have hAB : A_a ≤ B_a := by
    exact_mod_cast (show (A_a : ℝ) ≤ (B_a : ℝ) from hA_le_ulo.trans (hu_le.trans huhi_le_B))
  have haB_lt : (a : ℝ) * (B_a : ℝ) < (N : ℝ) := by
    have h1 := Nat.ceil_lt_add_one hu_hi_nn
    have h2 := mul_lt_mul_of_pos_left h1 haR_pos
    dsimp [u_hi] at h2
    rw [mul_add, mul_div_cancel₀ _ haR_pos.ne', mul_one] at h2
    linarith only [h2, ha_lt]
  have hB_le_N : (B_a : ℝ) ≤ (N : ℝ) := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
    nlinarith only [haB_lt, ha1, Nat.cast_nonneg (α := ℝ) B_a]
  have hBA_len : (B_a : ℝ) - (A_a : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    have h1 := Nat.lt_floor_add_one u_lo
    have h2 := Nat.ceil_lt_add_one hu_hi_nn
    have h2a : 2 < η * (N : ℝ) / (a : ℝ) := by rw [lt_div_iff₀ haR_pos]; linarith only [ha_lt]
    have hdiff : u_hi - u_lo = (1 - η) * (N : ℝ) / (a : ℝ) := by dsimp [u_lo, u_hi]; ring
    have htot : (1 - η) * (N : ℝ) / (a : ℝ) + η * (N : ℝ) / (a : ℝ) = (N : ℝ) / (a : ℝ) := by ring
    linarith only [h1, h2, h2a, hdiff, htot]
  have hX_nn : 0 ≤ X_a := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hu_le fun u hu => ?_)
    have hu2 : (2 : ℝ) ≤ u := (by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans (hA_le_ulo.trans hu.1)
    exact div_nonneg (hw_range _).1 (Real.log_nonneg (by linarith only [hu2]))
  -- Set up `Set_a`, `g_mul`, and apply `brun_pure_sieve`.
  let L_a : Finset ℕ := (Finset.Ioc A_a B_a).filter (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁])
  let Set_a : Finset ℕ := L_a.image (fun ℓ => N - a * ℓ)
  let g_mul : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, g_sieve a N q₁ p
  have hg_prime : ∀ p : ℕ, p.Prime → g_mul p = g_sieve a N q₁ p := by
    intro p hp; dsimp [g_mul]; rw [hp.primeFactors, Finset.prod_singleton]
  have hg_prod : ∀ d, d ∣ P → g_mul d = ∏ p ∈ d.primeFactors, g_mul p := by
    intro d _
    refine Finset.prod_congr rfl fun p hp => (hg_prime p (Nat.prime_of_mem_primeFactors hp)).symm
  have hg_nonneg : ∀ p ∈ P.primeFactors, 0 ≤ g_mul p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [hg_prime p hpr]; unfold g_sieve; split_ifs
    · exact le_rfl
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      exact one_div_nonneg.mpr (by linarith only [hp2])
  have hinj : Set.InjOn (fun ℓ : ℕ => N - a * ℓ) (L_a : Set ℕ) := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    dsimp only at heq
    have h1 : a * ℓ₁ < N := by
      have hle : ℓ₁ ≤ B_a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ₁).1).2
      have : ((a * ℓ₁ : ℕ) : ℝ) < (N : ℝ) := by
        rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) haR_pos.le).trans_lt haB_lt
      exact_mod_cast this
    have h2 : a * ℓ₂ < N := by
      have hle : ℓ₂ ≤ B_a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ₂).1).2
      have : ((a * ℓ₂ : ℕ) : ℝ) < (N : ℝ) := by
        rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) haR_pos.le).trans_lt haB_lt
      exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_left ha_pos (by omega)
  have hbrun := brun_pure_sieve (A := Set_a) (w := fun n => w ((n : ℝ) / (N : ℝ)))
    (fun n => (hw_range _).1) hP_sq hX_nn hg_prod hg_nonneg m
  dsimp only at hbrun
  have hW_eq : (∏ p ∈ P.primeFactors, (1 - g_mul p)) = W_a :=
    Finset.prod_congr rfl fun p hp => by rw [hg_prime p (Nat.prime_of_mem_primeFactors hp)]
  have hSg_eq : (∑ p ∈ P.primeFactors, g_mul p) = S_g :=
    Finset.sum_congr rfl fun p hp => hg_prime p (Nat.prime_of_mem_primeFactors hp)
  have hLHS_eq : (∑ n ∈ Set_a.filter (fun n => Nat.Coprime n P), w ((n : ℝ) / (N : ℝ))) =
      ∑ ℓ ∈ (Finset.Ioc A_a B_a).filter
        (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ Nat.Coprime (N - a * ℓ) P),
        w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ)) := by
    have hfilt : Set_a.filter (fun n => Nat.Coprime n P) =
        (L_a.filter (fun ℓ => Nat.Coprime (N - a * ℓ) P)).image (fun ℓ => N - a * ℓ) := by
      ext n; simp only [Set_a, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨ℓ, hℓ, rfl⟩, hcop⟩; exact ⟨ℓ, ⟨hℓ, hcop⟩, rfl⟩
      · rintro ⟨ℓ, ⟨hℓ, hcop⟩, rfl⟩; exact ⟨⟨ℓ, hℓ, rfl⟩, hcop⟩
    rw [hfilt, Finset.sum_image (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ℓ; simp only [L_a, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
  rw [hW_eq, hSg_eq, hLHS_eq] at hbrun
  -- Set up `f_w`, `f_w'`, `li`, and integrate `X_a` by parts.
  let f_w : ℝ → ℝ := fun u => w (1 - (a : ℝ) * u / (N : ℝ))
  let f_w' : ℝ → ℝ := fun u => -((a : ℝ) / (N : ℝ)) * deriv w (1 - (a : ℝ) * u / (N : ℝ))
  have hf_w_cont : Continuous f_w :=
    hw_diff.continuous.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const (N : ℝ)))
  have hf_w_deriv : ∀ u : ℝ, HasDerivAt f_w (f_w' u) u := by
    intro u
    have hd1 : HasDerivAt w (deriv w (1 - (a : ℝ) * u / (N : ℝ))) (1 - (a : ℝ) * u / (N : ℝ)) :=
      (hw_diff.differentiable (by simp) _).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ => 1 - (a : ℝ) * x / (N : ℝ)) (-((a : ℝ) / (N : ℝ))) u := by
      have hlin := ((hasDerivAt_id' u).const_mul (a : ℝ)).div_const (N : ℝ)
      have hsub := (hasDerivAt_const u (1 : ℝ)).sub hlin
      exact hsub.congr_deriv (by ring)
    have hd : HasDerivAt f_w (deriv w (1 - (a : ℝ) * u / (N : ℝ)) * (-((a : ℝ) / (N : ℝ)))) u :=
      hd1.comp u hd2
    exact hd.congr_deriv (by dsimp [f_w']; ring)
  have hf_w'_cont : Continuous f_w' :=
    continuous_const.mul ((hw_diff.continuous_deriv (by simp)).comp
      (continuous_const.sub ((continuous_const.mul continuous_id).div_const (N : ℝ))))
  have hf_w_van_lo : ∀ u : ℝ, u ≤ u_lo → f_w u = 0 ∧ f_w' u = 0 := by
    intro u hu
    have hge : 1 - η / 2 ≤ 1 - (a : ℝ) * u / (N : ℝ) := by
      have h1 : (a : ℝ) * u ≤ (η / 2) * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hu haR_pos.le
        dsimp [u_lo] at this; rwa [mul_div_cancel₀ _ haR_pos.ne'] at this
      have h2 : (a : ℝ) * u / (N : ℝ) ≤ η / 2 := (div_le_iff₀ hNR_pos).mpr h1
      linarith only [h2]
    have hv := hw_van _ (Or.inr hge)
    exact ⟨hv.1, by dsimp [f_w']; rw [hv.2, mul_zero]⟩
  have hf_w_van_hi : ∀ u : ℝ, u_hi ≤ u → f_w u = 0 ∧ f_w' u = 0 := by
    intro u hu
    have hle : 1 - (a : ℝ) * u / (N : ℝ) ≤ η / 2 := by
      have h1 : (1 - η / 2) * (N : ℝ) ≤ (a : ℝ) * u := by
        have := mul_le_mul_of_nonneg_left hu haR_pos.le
        dsimp [u_hi] at this; rwa [mul_div_cancel₀ _ haR_pos.ne'] at this
      have h2 : 1 - η / 2 ≤ (a : ℝ) * u / (N : ℝ) := (le_div_iff₀ hNR_pos).mpr h1
      linarith only [h2]
    have hv := hw_van _ (Or.inl hle)
    exact ⟨hv.1, by dsimp [f_w']; rw [hv.2, mul_zero]⟩
  let li : ℝ → ℝ := fun u => ∫ t in (2 : ℝ)..u, 1 / Real.log t
  have hX_ibp : (∫ u in u_lo..u_hi, f_w u / Real.log u) =
      - ∫ u in (A_a : ℝ)..(B_a : ℝ), li u * f_w' u :=
    integral_fw_div_log_eq_neg_integral_li hA_ge2 hA_le_ulo hu_le huhi_le_B hAB
      hf_w_cont hf_w'_cont hf_w_deriv hf_w_van_lo hf_w_van_hi
  have hX_eq : X_a = (1 / (Nat.totient q₁ : ℝ)) * (- ∫ u in (A_a : ℝ)..(B_a : ℝ), li u * f_w' u) := by
    dsimp only [X_a]; rw [hX_ibp]
  have hRd_bound : ∀ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ K),
      |(∑ n ∈ Set_a.filter (d ∣ ·), w ((n : ℝ) / (N : ℝ))) - g_mul d * X_a| ≤
        32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
    intro d hd
    have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have ⟨hd1, hd_le⟩ := hdiv_bd.1 d hd
    have hsum_d : (∑ n ∈ Set_a.filter (d ∣ ·), w ((n : ℝ) / (N : ℝ))) =
        ∑ ℓ ∈ L_a.filter (fun ℓ => d ∣ (N - a * ℓ)), w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ)) := by
      have hfilt : Set_a.filter (d ∣ ·) = (L_a.filter (fun ℓ => d ∣ (N - a * ℓ))).image (fun ℓ => N - a * ℓ) := by
        ext n; simp only [Set_a, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨ℓ, hℓ, rfl⟩, hdvd⟩; exact ⟨ℓ, ⟨hℓ, hdvd⟩, rfl⟩
        · rintro ⟨ℓ, ⟨hℓ, hdvd⟩, rfl⟩; exact ⟨⟨ℓ, hℓ, rfl⟩, hdvd⟩
      rw [hfilt, Finset.sum_image (hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))]
    rw [hsum_d]
    have hdR : (d : ℝ) ≤ (N : ℝ) ^ δ₁ := (by exact_mod_cast hd_le : (d : ℝ) ≤ (z : ℝ) ^ K).trans hzk
    exact sieved_sum_per_a_Rd_bound hN4 hq₁ ha_pos hσ₁_pos h2δ_le1 hMw_nn hC_π_pos
      hadm haN haq1 hq1N hd1 hdP hdR hA_le_ulo huhi_le_B hA_gt_z hA_ge2 hAB haB_lt hB_le_N hBA_len
      hMw (fun _ => rfl) (fun _ => rfl) hf_w_deriv hf_w'_cont hf_w_van_lo hf_w_van_hi
      (fun _ => rfl) (fun _ hu => li_hasDerivAt hu) hX_eq hC_π
  calc _ ≤ X_a * (S_g ^ K / (K.factorial : ℝ)) * Real.exp S_g +
            ∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ K),
              |(∑ n ∈ Set_a.filter (d ∣ ·), w ((n : ℝ) / (N : ℝ))) - g_mul d * X_a| := hbrun
    _ ≤ X_a * (S_g ^ K / (K.factorial : ℝ)) * Real.exp S_g +
          ∑ _d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ K),
            (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2) :=
        add_le_add le_rfl (Finset.sum_le_sum hRd_bound)
    _ = X_a * (S_g ^ K / (K.factorial : ℝ)) * Real.exp S_g +
          ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
            (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Asymptotic evaluation of the per-`a` smooth logarithmic integral `X_a`. -/
private lemma X_a_asymp {N q₁ a : ℕ} {η β C_cfg : ℝ} {w : ℝ → ℝ}
    (hN4 : 4 < N) (hq₁ : 0 < q₁) (ha_pos : 0 < a)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (hL4 : 4 < Real.log (N : ℝ))
    (hβ0 : 0 < β) (hC_cfg_pos : 0 < C_cfg)
    (ha_le_exp : (a : ℝ) ≤ Real.exp (C_cfg * (Real.log (N : ℝ)) ^ β))
    (hlow : C_cfg * (Real.log (N : ℝ)) ^ β + Real.log (2 / η) ≤ Real.log (N : ℝ) / 2)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) :
    let L := Real.log (N : ℝ)
    let X_a := (1 / (Nat.totient q₁ : ℝ)) *
      ∫ u in (((η / 2) * (N : ℝ)) / (a : ℝ))..(((1 - η / 2) * (N : ℝ)) / (a : ℝ)),
        w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u
    0 ≤ X_a ∧
    X_a ≤ (1 / (Nat.totient q₁ : ℝ)) * (2 * (N : ℝ) / ((a : ℝ) * L)) ∧
    |X_a - (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * (∫ t in (0 : ℝ)..1, w t)| ≤
      (2 * C_cfg + 2 * |Real.log (2 / η)|) *
        (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * L ^ (β - 1) := by
  intro L X_a
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hφ_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  set u_lo : ℝ := (η / 2) * (N : ℝ) / (a : ℝ)
  set u_hi : ℝ := (1 - η / 2) * (N : ℝ) / (a : ℝ)
  have hu_le : u_lo ≤ u_hi := div_le_div_of_nonneg_right (by nlinarith only [hη1, hNR_pos]) haR_pos.le
  have hlog_bounds : ∀ u ∈ Set.Icc u_lo u_hi,
      L / 2 ≤ Real.log u ∧ Real.log u ≤ L ∧ L - Real.log u ≤ C_cfg * L ^ β + Real.log (2 / η) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have hlog_a : Real.log (a : ℝ) ≤ C_cfg * L ^ β := by
      calc Real.log (a : ℝ) ≤ Real.log (Real.exp (C_cfg * L ^ β)) := Real.log_le_log haR_pos ha_le_exp
        _ = C_cfg * L ^ β := Real.log_exp _
    have hlog_ulo : Real.log u_lo = L - Real.log (a : ℝ) - Real.log (2 / η) := by
      have hEq : u_lo = (N : ℝ) / ((a : ℝ) * (2 / η)) := by dsimp [u_lo]; field_simp [hη0.ne', haR_pos.ne']
      rw [hEq, Real.log_div hNR_pos.ne' (by positivity), Real.log_mul haR_pos.ne' (by positivity)]
      dsimp [L]; ring
    have hlog_u_ge : L - Real.log (a : ℝ) - Real.log (2 / η) ≤ Real.log u := by
      rw [← hlog_ulo]; exact Real.log_le_log (by positivity) hu.1
    have hu_le_N : u ≤ (N : ℝ) := by
      calc u ≤ u_hi := hu.2
        _ ≤ (N : ℝ) / (a : ℝ) := div_le_div_of_nonneg_right (by nlinarith only [hη0, hNR_pos]) haR_pos.le
        _ ≤ (N : ℝ) := div_le_self hNR_pos.le (by exact_mod_cast ha_pos)
    have hlog_u_le : Real.log u ≤ L := Real.log_le_log hu_pos hu_le_N
    exact ⟨by linarith only [hlog_u_ge, hlog_a, hlow], hlog_u_le, by linarith only [hlog_u_ge, hlog_a]⟩
  -- Change of variables: `∫ u in u_lo..u_hi, w(1 - a*u/N) = (N / a) * ∫ t in 0..1, w t`.
  have hsubst : (∫ u in u_lo..u_hi, w (1 - (a : ℝ) * u / (N : ℝ))) =
      ((N : ℝ) / (a : ℝ)) * ∫ t in (0 : ℝ)..1, w t := by
    have hrew : (∫ u in u_lo..u_hi, w (1 - (a : ℝ) * u / (N : ℝ))) =
        ∫ u in u_lo..u_hi, w (1 - ((a : ℝ) / (N : ℝ)) * u) :=
      intervalIntegral.integral_congr fun u _ => by congr 1; ring
    rw [hrew, intervalIntegral.integral_comp_sub_mul (f := w) (div_pos haR_pos hNR_pos).ne' 1,
      smul_eq_mul, inv_div]
    have h1 : 1 - (a : ℝ) / (N : ℝ) * u_hi = η / 2 := by
      dsimp [u_hi]; field_simp [haR_pos.ne', hNR_pos.ne']; ring
    have h2 : 1 - (a : ℝ) / (N : ℝ) * u_lo = 1 - η / 2 := by
      dsimp [u_lo]; field_simp [haR_pos.ne', hNR_pos.ne']
    rw [h1, h2]
    congr 1
    have hη_lt : η / 2 < 1 - η / 2 := by linarith only [hη1]
    have h0_le : (0 : ℝ) ≤ η / 2 := by linarith only [hη0]
    have h1_ge : 1 - η / 2 ≤ 1 := by linarith only [hη0]
    have hleft0 : (∫ t in (0 : ℝ)..(η / 2), w t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le h0_le] at ht
      exact (smooth_weight_vanish_outside hη_lt hw_diff hw_supp t (Or.inl ht.2)).1
    have hright0 : (∫ t in (1 - η / 2)..(1 : ℝ), w t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le h1_ge] at ht
      exact (smooth_weight_vanish_outside hη_lt hw_diff hw_supp t (Or.inr ht.1)).1
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_diff.continuous.intervalIntegrable (0 : ℝ) (η / 2) : IntervalIntegrable w volume 0 (η / 2))
      (hw_diff.continuous.intervalIntegrable (η / 2) (1 : ℝ) : IntervalIntegrable w volume (η / 2) 1)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_diff.continuous.intervalIntegrable (η / 2) (1 - η / 2) : IntervalIntegrable w volume (η / 2) (1 - η / 2))
      (hw_diff.continuous.intervalIntegrable (1 - η / 2) (1 : ℝ) : IntervalIntegrable w volume (1 - η / 2) 1)
    linarith only [hsp1, hsp2, hleft0, hright0]
  have hint_w : IntervalIntegrable (fun u => w (1 - (a : ℝ) * u / (N : ℝ))) volume u_lo u_hi :=
    (hw_diff.continuous.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const (N : ℝ)))).intervalIntegrable _ _
  have hint_wlog : IntervalIntegrable (fun u => w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u) volume u_lo u_hi := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu_le fun u hu => ?_
    have hlu := (hlog_bounds u hu).1
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have hc : ContinuousAt (fun x => w (1 - (a : ℝ) * x / (N : ℝ))) u :=
      (hw_diff.continuous.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const (N : ℝ)))).continuousAt
    exact (hc.div (Real.continuousAt_log hu_pos.ne') (by linarith only [hlu, hL_pos])).continuousWithinAt
  have hX_nn : 0 ≤ X_a := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hu_le fun u hu => ?_)
    exact div_nonneg (hw_range _).1 (by linarith only [(hlog_bounds u hu).1, hL_pos])
  have hX_le : X_a ≤ (1 / (Nat.totient q₁ : ℝ)) * (2 * (N : ℝ) / ((a : ℝ) * L)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpt : ∀ u ∈ Set.uIoc u_lo u_hi, ‖w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u‖ ≤ 2 / L := by
      intro u hu
      rw [Set.uIoc_of_le hu_le] at hu
      have hlu := (hlog_bounds u ⟨hu.1.le, hu.2⟩).1
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hw_range _).1, abs_of_pos (by linarith only [hlu, hL_pos])]
      calc w _ / Real.log u ≤ 1 / (L / 2) := div_le_div₀ zero_le_one (hw_range _).2 (by linarith only [hL_pos]) hlu
        _ = 2 / L := by field_simp [hL_pos.ne']
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hu_le fun u hu =>
      div_nonneg (hw_range _).1 (by linarith only [(hlog_bounds u hu).1, hL_pos])),
      abs_of_nonneg (sub_nonneg.mpr hu_le)] at hbd
    have hlen : u_hi - u_lo ≤ (N : ℝ) / (a : ℝ) := by
      have : u_hi - u_lo = (1 - η) * (N : ℝ) / (a : ℝ) := by dsimp [u_lo, u_hi]; ring
      rw [this]; exact div_le_div_of_nonneg_right (by nlinarith only [hη0, hNR_pos]) haR_pos.le
    calc _ ≤ (2 / L) * ((N : ℝ) / (a : ℝ)) := hbd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
      _ = 2 * (N : ℝ) / ((a : ℝ) * L) := by ring
  refine ⟨hX_nn, hX_le, ?_⟩
  have hmain_eq : (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * (∫ t in (0 : ℝ)..1, w t) =
      (1 / (Nat.totient q₁ : ℝ)) * ∫ u in u_lo..u_hi, w (1 - (a : ℝ) * u / (N : ℝ)) / L := by
    rw [intervalIntegral.integral_div, hsubst]; ring
  rw [hmain_eq]
  dsimp only [X_a]
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hφ_pos),
    ← intervalIntegral.integral_sub hint_wlog (hint_w.div_const L)]
  have hpt : ∀ u ∈ Set.uIoc u_lo u_hi,
      ‖w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u - w (1 - (a : ℝ) * u / (N : ℝ)) / L‖ ≤
        (2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * L ^ (β - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hu_le] at hu
    obtain ⟨hlu_ge, hlu_le, hlu_diff⟩ := hlog_bounds u ⟨hu.1.le, hu.2⟩
    have hlu_pos : 0 < Real.log u := by linarith only [hlu_ge, hL_pos]
    have hsub_eq : w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u - w (1 - (a : ℝ) * u / (N : ℝ)) / L =
        w (1 - (a : ℝ) * u / (N : ℝ)) * ((L - Real.log u) / (L * Real.log u)) := by
      field_simp [hlu_pos.ne', hL_pos.ne']
    rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_range _).1,
      abs_of_nonneg (div_nonneg (by linarith only [hlu_le]) (mul_pos hL_pos hlu_pos).le)]
    have h1 : (L - Real.log u) / (L * Real.log u) ≤
        (C_cfg * L ^ β + |Real.log (2 / η)|) / (L * (L / 2)) := by
      have hnum : L - Real.log u ≤ C_cfg * L ^ β + |Real.log (2 / η)| :=
        hlu_diff.trans (add_le_add le_rfl (le_abs_self _))
      exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_left hlu_ge hL_pos.le)
    have h1_le_Lβ : (1 : ℝ) ≤ L ^ β := Real.one_le_rpow hL1 hβ0.le
    have h2 : (C_cfg * L ^ β + |Real.log (2 / η)|) / (L * (L / 2)) ≤
        (2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * L ^ (β - 1) := by
      have hnum : C_cfg * L ^ β + |Real.log (2 / η)| ≤ (C_cfg + |Real.log (2 / η)|) * L ^ β := by
        nlinarith only [h1_le_Lβ, abs_nonneg (Real.log (2 / η))]
      have hLβ : L ^ β / L = L ^ (β - 1) := by rw [Real.rpow_sub hL_pos, Real.rpow_one]
      calc (C_cfg * L ^ β + |Real.log (2 / η)|) / (L * (L / 2))
          ≤ ((C_cfg + |Real.log (2 / η)|) * L ^ β) / (L * (L / 2)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * (L ^ β / L) := by field_simp [hL_pos.ne']
        _ = (2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * L ^ (β - 1) := by rw [hLβ]
    calc w _ * ((L - Real.log u) / (L * Real.log u))
        ≤ 1 * ((2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * L ^ (β - 1)) :=
          mul_le_mul (hw_range _).2 (h1.trans h2)
            (div_nonneg (by linarith only [hlu_le]) (mul_pos hL_pos hlu_pos).le) zero_le_one
      _ = (2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * L ^ (β - 1) := one_mul _
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu_le)] at hbd
  have hlen : u_hi - u_lo ≤ (N : ℝ) / (a : ℝ) := by
    have : u_hi - u_lo = (1 - η) * (N : ℝ) / (a : ℝ) := by dsimp [u_lo, u_hi]; ring
    rw [this]; exact div_le_div_of_nonneg_right (by nlinarith only [hη0, hNR_pos]) haR_pos.le
  calc (1 / (Nat.totient q₁ : ℝ)) * |∫ u in u_lo..u_hi, _|
      ≤ (1 / (Nat.totient q₁ : ℝ)) *
          (((2 * C_cfg + 2 * |Real.log (2 / η)|) * (1 / L) * L ^ (β - 1)) * ((N : ℝ) / (a : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))) (by positivity)
    _ = (2 * C_cfg + 2 * |Real.log (2 / η)|) *
          (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * L ^ (β - 1) := by ring

/-- **Equation (5.7): Main Asymptotic for the Vaughan Type I Contribution (`T₁ - T₂`)**:
Under `QRH σ₀`, for any certified `ParamSet` `p`, any admissible `WindowConfig p.k` with
`∀ i, cfg.α i ≤ p.β`, any fixed `q₁ ≥ 1`, `η ∈ (0, 1/10]`, and any smooth weight `w`
supported on `[η/2, 1 - η/2]` with `0 ≤ w ≤ 1`:
letting `δ₁ = (1 - (1 + σ₀)/2) / 20`, `U_V N = ⌊N^δ₁⌋₊`, `z_N N = ⌊exp((log N)^ζ)⌋₊`,
there exists `C > 0` such that eventually for all even `N` and all admissible residues `a₀ [MOD q₁]`:
`|(T1_sum - T2_sum) - cfg.windowConstant * (∫ t in 0..1, w t) * (singularSeriesMod N q₁ / φ(q₁)) * N / log N|`
`≤ C * (singularSeriesMod N q₁ / φ(q₁)) * N / log N * (log N)^(β - 1)`. -/
theorem typeI_main_asymptotic {σ₀ η : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k) (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ))
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {w : ℝ → ℝ} (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) :
    let δ₁ : ℝ := (1 - (1 + σ₀) / 2) / 20
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, Even N → ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w - T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) -
        cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ) / Real.log (N : ℝ)| ≤
        C * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (N : ℝ) / Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ ((p.β : ℝ) - 1) := by
  intro δ₁ U_V z_N
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [hQRH.2.1]
  have h2δ_le1 : 2 * δ₁ ≤ 1 := by dsimp [δ₁]; linarith [hQRH.1]
  have hβ_pos : (0 : ℝ) < (p.β : ℝ) := by exact_mod_cast p.β_pos
  have hβ_lt_half : (p.β : ℝ) < (1 / 2 : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr p.hβ_lt_half
  have hβ_lt1 : (p.β : ℝ) < 1 := by linarith only [hβ_lt_half]
  have hζ_pos : (0 : ℝ) < (p.ζ : ℝ) := lt_trans hβ_pos (by exact_mod_cast p.hβ_lt_ζ : (p.β : ℝ) < (p.ζ : ℝ))
  have hζ_lt1 : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  have hη_lt : η / 2 < 1 - η / 2 := by linarith
  obtain ⟨M_w, hMw_nn, hMw⟩ := smooth_weight_deriv_bounded hη_lt hw_diff hw_supp
  obtain ⟨C_56, hC_56_pos, h56⟩ := typeI_to_sieved_sum hQRH p cfg hcfg_α hq₁ hη0 hη1 hw_diff hw_supp hw_range 10
  obtain ⟨C_π, hC_π_pos, hC_π⟩ := qrh_prime_ap_sum hQRH
  obtain ⟨C_cfg, hC_cfg_pos, hscales⟩ := eventually_window_scales_TypeI p cfg hcfg_α hq₁ hη0 hδ₁_pos
  obtain ⟨C_h, hC_h_pos, hharm⟩ := harmonic_window_prod_asymp hQRH cfg
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Minimum window exponent `α_min > 0` (since `8 ≤ p.k`).
  have hne : (Finset.univ : Finset (Fin p.k)).Nonempty :=
    ⟨⟨0, by have := p.hk; omega⟩, Finset.mem_univ _⟩
  set α_min : ℝ := Finset.univ.inf' hne cfg.α
  have hα_min_pos : 0 < α_min := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne cfg.α
    dsimp [α_min]; rw [hi]; exact cfg.hα_pos i
  have hα_min_le : ∀ i : Fin p.k, α_min ≤ cfg.α i := fun i => Finset.inf'_le cfg.α (Finset.mem_univ i)
  -- Auxiliary eventual bounds.
  set A_b : ℝ := 10 * Real.exp 1
  have hAb_pos : 0 < A_b := by positivity
  have hpow_zK := eventually_zN_pow_K_le_rpow hζ_lt1 hδ₁_pos A_b hAb_pos
  have hdec_z : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(Real.log (N : ℝ)) ^ (p.ζ : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-12 : ℝ) := by
    simpa using eventually_exp_neg_rpow_le_log_rpow zero_lt_one hζ_pos 12
  have hdec_M : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(Real.log (N : ℝ)) ^ α_min) ≤ (Real.log (N : ℝ)) ^ (-12 : ℝ) := by
    simpa using eventually_exp_neg_rpow_le_log_rpow zero_lt_one hα_min_pos 12
  have hdec_pow : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(12 * δ₁)) ≤ (Real.log (N : ℝ)) ^ (-14 : ℝ) :=
    eventually_rpow_neg_le_log_rpow (by positivity) 14
  have hq1_big : ∀ᶠ N : ℕ in atTop, (q₁ : ℝ) ≤ (N : ℝ) ^ δ₁ :=
    ((tendsto_rpow_atTop hδ₁_pos).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (q₁ : ℝ))
  have hM_big : ∀ᶠ N : ℕ in atTop,
      max 4 (2 * (p.k : ℝ)) ≤ Real.exp ((Real.log (N : ℝ)) ^ α_min) :=
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hα_min_pos).comp hlog_top)).eventually (eventually_ge_atTop _)
  have hlow_ev : ∀ᶠ N : ℕ in atTop,
      C_cfg * (Real.log (N : ℝ)) ^ (p.β : ℝ) + Real.log (2 / η) ≤ Real.log (N : ℝ) / 2 := by
    have hdiff : 0 < 1 - (p.β : ℝ) := sub_pos.mpr hβ_lt1
    have htop := (tendsto_rpow_atTop hdiff).comp hlog_top
    filter_upwards [hlog_top.eventually (eventually_gt_atTop (4 * |Real.log (2 / η)| + 4)),
        htop.eventually (eventually_gt_atTop (4 * C_cfg))] with N hL_big hgt
    dsimp only [Function.comp_def] at hgt
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith only [hL_big, abs_nonneg (Real.log (2 / η))]
    have hsp : Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 - (p.β : ℝ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
      rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
    have h1 : C_cfg * (Real.log (N : ℝ)) ^ (p.β : ℝ) ≤ Real.log (N : ℝ) / 4 := by
      have hp : 0 < (Real.log (N : ℝ)) ^ (p.β : ℝ) := Real.rpow_pos_of_pos hL_pos _
      conv_rhs => rw [hsp]
      nlinarith only [hgt, hp]
    have h2 : Real.log (2 / η) ≤ Real.log (N : ℝ) / 4 := by
      linarith only [le_abs_self (Real.log (2 / η)), hL_big]
    linarith only [h1, h2]
  have hharm_sm : ∀ᶠ N : ℕ in atTop, C_h * (Real.log (N : ℝ)) ^ (-10 : ℝ) ≤ 1 := by
    have ht : Tendsto (fun N : ℕ => C_h * (Real.log (N : ℝ)) ^ (-10 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp hlog_top).const_mul C_h
    exact (ht.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h => h.le
  -- Choose final constant `C > 0`.
  have hφq1_pos : (0 : ℝ) < (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
  have h2C2_pos : 0 < 2 * twinPrimeConst := by linarith [twinPrimeConst_pos]
  set K_abs : ℝ := (Nat.totient q₁ : ℝ) / (2 * twinPrimeConst)
  have hK_abs_pos : 0 < K_abs := div_pos hφq1_pos h2C2_pos
  set C_X : ℝ := 2 * C_cfg + 2 * |Real.log (2 / η)|
  have hC_X_pos : 0 < C_X := by dsimp [C_X]; linarith [hC_cfg_pos, abs_nonneg (Real.log (2 / η))]
  set C : ℝ :=
    K_abs * (C_56 + 32 + 256 * M_w * C_π) +
    200 * ((p.k : ℝ) + 4) * (cfg.windowConstant + 1) +
    C_X * (cfg.windowConstant + 1) + C_h + 1
  have hC_pos : 0 < C := by
    have := cfg.windowConstant_pos
    positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [h56, hscales, hharm, hharm_sm, hpow_zK, hdec_z, hdec_M, hdec_pow, hq1_big,
      hM_big, hlow_ev, hlog_top.eventually (eventually_gt_atTop 4), eventually_gt_atTop (4 : ℕ)]
    with N h56N hsc hhN hhsm hzk hdz hdM hdp hq1N hMbig hlowN hL4 hN4
  obtain ⟨hsep, hsum_lam, hscale_lt_z, hscale_δ, hlam_q1, _, hsz_lt, _, hq1_lt_z, hz_ge3⟩ := hsc
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := z_N N
  have hz3 : 3 ≤ z := hz_ge3
  have hq1_z : q₁ < z := hq1_lt_z
  set P : ℕ := primorial z
  set m : ℕ := ⌈A_b * (Real.log L + 3)⌉₊
  set K : ℕ := 2 * m + 1
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hz_le_N : z ≤ N := by
    have h1 : (z : ℝ) ≤ Real.exp (L ^ (p.ζ : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have h2 : L ^ (p.ζ : ℝ) ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 hζ_lt1.le).trans_eq (Real.rpow_one L)
    exact_mod_cast h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hNR_pos))
  have hinv_z : (1 : ℝ) / (z : ℝ) ≤ 2 * L ^ (-12 : ℝ) := by
    have hz_ge_half : Real.exp (L ^ (p.ζ : ℝ)) / 2 ≤ (z : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Real.exp (L ^ (p.ζ : ℝ)))
      have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      linarith only [h1, hzR]
    calc (1 : ℝ) / (z : ℝ) ≤ (1 : ℝ) / (Real.exp (L ^ (p.ζ : ℝ)) / 2) :=
          one_div_le_one_div_of_le (by positivity) hz_ge_half
      _ = 2 * Real.exp (-(L ^ (p.ζ : ℝ))) := by rw [Real.exp_neg]; field_simp
      _ ≤ 2 * L ^ (-12 : ℝ) := mul_le_mul_of_nonneg_left hdz (by norm_num)
  have hVz_inv_le : (sieveV z)⁻¹ ≤ 8 * L := by
    have h1 := V_z_inv_le (show 1 ≤ z by omega)
    have hlog2z : Real.log (2 * (z : ℝ)) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hz_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [hlog2, Real.log_le_log hz_pos (by exact_mod_cast hz_le_N : (z : ℝ) ≤ (N : ℝ)), hL4]
    linarith only [h1, hlog2z]
  have hsum_inv_eq : ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) =
      ∏ i : Fin p.k, ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ) := sum_activeProducts_inv_eq_prod hsep
  have hsum_inv_le : ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) ≤ cfg.windowConstant + 1 := by
    rw [hsum_inv_eq]
    have h1 := (abs_sub_le_iff.mp hhN).1
    linarith only [h1, hhsm]
  have hsum_inv_le_2L : ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) ≤ 2 * L := by
    have hsub : cfg.activeProducts N ⊆ Finset.Icc 1 z := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨(activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1).1,
        by exact_mod_cast (WindowConfig.activeProduct_le_scaleUpper ha).trans hscale_lt_z.le⟩
    calc ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log (z : ℝ) := harmonic_sum_le_one_add_log (by omega)
      _ ≤ 1 + L := by linarith only [Real.log_le_log hz_pos (by exact_mod_cast hz_le_N : (z : ℝ) ≤ (N : ℝ))]
      _ ≤ 2 * L := by linarith only [hL4]
  have hcard_A : ((cfg.activeProducts N).card : ℝ) ≤ (N : ℝ) ^ (δ₁ / 4) := by
    have hsub : cfg.activeProducts N ⊆ Finset.Icc 1 ⌊cfg.activeScaleUpper N⌋₊ := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨(activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1).1,
        Nat.le_floor (WindowConfig.activeProduct_le_scaleUpper ha)⟩
    calc ((cfg.activeProducts N).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊cfg.activeScaleUpper N⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊cfg.activeScaleUpper N⌋₊ : ℝ) := by simp
      _ ≤ cfg.activeScaleUpper N := Nat.floor_le (by
          unfold WindowConfig.activeScaleUpper; exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ ≤ (N : ℝ) ^ (δ₁ / 4) := hscale_δ.le
  have hcard_D : ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) ≤ (N : ℝ) ^ δ₁ :=
    (divisors_primorial_card_le_bound (show 1 ≤ z by omega) K).2.trans hzk
  have hscale_a : ∀ a ∈ cfg.activeProducts N, 0 < a ∧ (a : ℝ) < (η / 2) * (N : ℝ) := by
    intro a ha
    refine ⟨(activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1).1, ?_⟩
    have ha_le : (a : ℝ) ≤ cfg.activeScaleUpper N := WindowConfig.activeProduct_le_scaleUpper ha
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have h1 : cfg.activeScaleUpper N ≤ cfg.activeScaleUpper N * (z : ℝ) :=
      le_mul_of_one_le_right (by linarith only [ha_le, Nat.cast_nonneg (α := ℝ) a]) hz1
    linarith only [ha_le, h1, hsz_lt, hη0, hNR_pos]
  have hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t → w (t / (N : ℝ)) = 0 := by
    intro t ht
    have ht' : t / (N : ℝ) ≤ η / 2 ∨ 1 - η / 2 ≤ t / (N : ℝ) := by
      rcases ht with h | h
      · exact Or.inl ((div_le_iff₀ hNR_pos).mpr h)
      · exact Or.inr ((le_div_iff₀ hNR_pos).mpr h)
    exact (smooth_weight_vanish_outside hη_lt hw_diff hw_supp (t / (N : ℝ)) ht').1
  have hw_int_nn : 0 ≤ ∫ t in (0 : ℝ)..1, w t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => (hw_range t).1
  have hw_int_le1 : (∫ t in (0 : ℝ)..1, w t) ≤ 1 := by
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w t‖ ≤ 1 := fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_range t).1]; exact (hw_range t).2
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg hw_int_nn] at hbd
    norm_num at hbd; exact hbd
  -- Brun truncation tail bound `S_g^K / K! * exp S_g ≤ L^(-12)` for any `a`.
  have hbrun_tail : ∀ a : ℕ,
      let S_g := ∑ p ∈ P.primeFactors, g_sieve a N q₁ p
      (S_g ^ K / (K.factorial : ℝ)) * Real.exp S_g ≤ L ^ (-12 : ℝ) := by
    intro a S_g
    have hSg_nn : 0 ≤ S_g := Finset.sum_nonneg fun p hp => by
      unfold g_sieve; split_ifs
      · exact le_rfl
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact one_div_nonneg.mpr (by linarith only [hp2])
    have hSg_le : S_g ≤ 2 * (Real.log L + 2) := by
      have h1 : S_g ≤ 2 * ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        dsimp [S_g]; rw [primeFactors_primorial, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        unfold g_sieve; split_ifs
        · positivity
        · rw [show 2 * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring, div_le_div_iff₀ (by linarith only [hp2]) (by linarith only [hp2])]
          linarith only [hp2]
      have h2 := sum_prime_inv_le (show 2 ≤ z by omega)
      have hlog_z_le : Real.log (z : ℝ) ≤ L := Real.log_le_log hz_pos (by exact_mod_cast hz_le_N)
      have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
      have hloglog : Real.log (Real.log (z : ℝ)) ≤ Real.log L := Real.log_le_log hlogz_pos hlog_z_le
      linarith only [h1, h2, hloglog]
    have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL4])
    have hK_ge : 20 * Real.exp 1 * (Real.log L + 3) ≤ (K : ℝ) := by
      have hm_ge : A_b * (Real.log L + 3) ≤ (m : ℝ) := Nat.le_ceil _
      dsimp [K, A_b] at hm_ge ⊢; push_cast; linarith only [hm_ge]
    have hK_pos : 0 < K := by dsimp [K]; omega
    have hrat_le : Real.exp 1 * S_g / (K : ℝ) ≤ Real.exp (-2) := by
      have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have h1 : Real.exp 1 * S_g / (K : ℝ) ≤ (1 : ℝ) / 10 := by
        rw [div_le_div_iff₀ hKR_pos (by norm_num)]
        nlinarith only [hSg_le, hK_ge, he1_pos, hlogL_pos]
      have h2 : (1 : ℝ) / 10 ≤ Real.exp (-2) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 10) (Real.exp_pos 2)]
        have he1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
          _ ≤ 10 := by norm_num
      linarith only [h1, h2]
    have hfac_bd : S_g ^ K / (K.factorial : ℝ) ≤ Real.exp (-2 * (K : ℝ)) := by
      have hK_fac : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) := pow_div_factorial_le_exp K
      have h1 : S_g ^ K / (K.factorial : ℝ) ≤ (Real.exp 1 * S_g / (K : ℝ)) ^ K := by
        have hKK : (K : ℝ) ^ K ≠ 0 := pow_ne_zero K (by positivity)
        have hrew : S_g ^ K / (K.factorial : ℝ) = ((K : ℝ) ^ K / (K.factorial : ℝ)) * (S_g / (K : ℝ)) ^ K := by
          rw [div_pow]; field_simp [hKK]
        have hexpK : Real.exp (K : ℝ) * (S_g / (K : ℝ)) ^ K = (Real.exp 1 * S_g / (K : ℝ)) ^ K := by
          rw [show Real.exp (K : ℝ) = (Real.exp 1) ^ K by rw [← Real.exp_nat_mul]; simp,
            ← mul_pow, mul_div_assoc]
        rw [hrew, ← hexpK]
        exact mul_le_mul_of_nonneg_right hK_fac (by positivity)
      calc S_g ^ K / (K.factorial : ℝ)
          ≤ (Real.exp 1 * S_g / (K : ℝ)) ^ K := h1
        _ ≤ (Real.exp (-2)) ^ K := pow_le_pow_left₀ (by positivity) hrat_le K
        _ = Real.exp (-2 * (K : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have he1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hK_ge40 : 40 * (Real.log L + 3) ≤ (K : ℝ) := by nlinarith only [hK_ge, he1_gt2, hlogL_pos]
    calc (S_g ^ K / (K.factorial : ℝ)) * Real.exp S_g
        ≤ Real.exp (-2 * (K : ℝ)) * Real.exp (2 * (Real.log L + 2)) :=
          mul_le_mul hfac_bd (Real.exp_le_exp.mpr hSg_le) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-2 * (K : ℝ) + 2 * (Real.log L + 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-12 * Real.log L) := Real.exp_le_exp.mpr (by linarith only [hK_ge40, hlogL_pos])
      _ = L ^ (-12 : ℝ) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  -- Now introduce `Even N`, `a₀`, `AdmissibleResidue N q₁ a₀`.
  intro hN_even a₀ hadm
  have hS_pos : 0 < singularSeriesMod N q₁ := singularSeriesMod_pos_of_even hN_even
  have hS_ge : 2 * twinPrimeConst ≤ singularSeriesMod N q₁ := two_mul_twinPrimeConst_le_singularSeriesMod hN_even
  set M_N : ℝ := (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ) / L
  have hMN_pos : 0 < M_N := by positivity
  have hN_L10_to_MN : (N : ℝ) * L ^ (-10 : ℝ) ≤ K_abs * M_N * L ^ ((p.β : ℝ) - 1) := by
    have hL_cmp : L ^ (-9 : ℝ) ≤ L ^ ((p.β : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hβ_pos])
    have h1 : (N : ℝ) / L ≤ K_abs * M_N := by
      have hrat : (1 : ℝ) ≤ K_abs * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) := by
        dsimp [K_abs]
        have : (Nat.totient q₁ : ℝ) / (2 * twinPrimeConst) * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) =
            singularSeriesMod N q₁ / (2 * twinPrimeConst) := by field_simp [hφq1_pos.ne', h2C2_pos.ne']
        rw [this, one_le_div h2C2_pos]; exact hS_ge
      calc (N : ℝ) / L = 1 * ((N : ℝ) / L) := (one_mul _).symm
        _ ≤ (K_abs * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ))) * ((N : ℝ) / L) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = K_abs * M_N := by dsimp [M_N]; ring
    have hpow : L ^ (-10 : ℝ) = (1 / L) * L ^ (-9 : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hL_pos]; congr 1; norm_num
    calc (N : ℝ) * L ^ (-10 : ℝ) = ((N : ℝ) / L) * L ^ (-9 : ℝ) := by rw [hpow]; ring
      _ ≤ (K_abs * M_N) * L ^ ((p.β : ℝ) - 1) :=
          mul_le_mul h1 hL_cmp (Real.rpow_nonneg hL_pos.le _) (by positivity)
      _ = K_abs * M_N * L ^ ((p.β : ℝ) - 1) := by ring
  -- Define per-`a` quantities.
  let X_a : ℕ → ℝ := fun a => (1 / (Nat.totient q₁ : ℝ)) *
    ∫ u in (((η / 2) * (N : ℝ)) / (a : ℝ))..(((1 - η / 2) * (N : ℝ)) / (a : ℝ)),
      w (1 - (a : ℝ) * u / (N : ℝ)) / Real.log u
  let W_a : ℕ → ℝ := fun a => ∏ p ∈ P.primeFactors, (1 - g_sieve a N q₁ p)
  let Sieved_a : ℕ → ℝ := fun a =>
    ∑ ℓ ∈ (Finset.Ioc ⌊(η / 2) * (N : ℝ) / (a : ℝ)⌋₊ ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊).filter
      (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ Nat.Coprime (N - a * ℓ) P),
      w (((N - a * ℓ : ℕ) : ℝ) / (N : ℝ))
  -- Step 1: Eq. (5.6) bound.
  have hstep1 : |(T1_sum cfg N q₁ a₀ z (U_V N) w - T2_sum cfg N q₁ a₀ z (U_V N) (U_V N) w) -
        (sieveV z)⁻¹ * ∑ a ∈ cfg.activeProducts N, Sieved_a a| ≤
      C_56 * ((N : ℝ) * L ^ (-10 : ℝ)) := by
    have h1 := h56N a₀ hadm
    rw [sieved_sum_eq_sum_activeProducts cfg hN_pos hη0 hη1 hscale_a hwN_van] at h1
    simpa [mul_assoc] using h1
  -- Per-`a` X_a bounds.
  have hXa_props : ∀ a ∈ cfg.activeProducts N,
      0 ≤ X_a a ∧ X_a a ≤ (1 / (Nat.totient q₁ : ℝ)) * (2 * (N : ℝ) / ((a : ℝ) * L)) ∧
      |X_a a - (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * (∫ t in (0 : ℝ)..1, w t)| ≤
        C_X * (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * L ^ ((p.β : ℝ) - 1) := by
    intro a ha
    have ha_pos := (hscale_a a ha).1
    have ha_le_exp : (a : ℝ) ≤ Real.exp (C_cfg * L ^ (p.β : ℝ)) := by
      calc (a : ℝ) ≤ cfg.activeScaleUpper N := WindowConfig.activeProduct_le_scaleUpper ha
        _ = Real.exp (∑ i : Fin p.k, cfg.c i * cfg.lam N i) := by
            unfold WindowConfig.activeScaleUpper; rw [Real.exp_sum]
        _ ≤ Real.exp (C_cfg * L ^ (p.β : ℝ)) := Real.exp_le_exp.mpr hsum_lam
    exact X_a_asymp hN4 hq₁ ha_pos hη0 hη1 hL4 hβ_pos hC_cfg_pos ha_le_exp hlowN hw_diff hw_supp hw_range
  -- Step 2: Brun pure sieve error summed over `a ∈ cfg.activeProducts N`.
  have hstep2 : |(sieveV z)⁻¹ * (∑ a ∈ cfg.activeProducts N, Sieved_a a) -
        ∑ a ∈ cfg.activeProducts N, X_a a * (W_a a / sieveV z)| ≤
      (32 + 256 * M_w * C_π) * ((N : ℝ) * L ^ (-10 : ℝ)) := by
    have hrearr : (sieveV z)⁻¹ * (∑ a ∈ cfg.activeProducts N, Sieved_a a) -
          ∑ a ∈ cfg.activeProducts N, X_a a * (W_a a / sieveV z) =
        (sieveV z)⁻¹ * ∑ a ∈ cfg.activeProducts N, (Sieved_a a - X_a a * W_a a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hrearr, abs_mul, abs_of_pos (inv_pos.mpr (V_z_pos z))]
    have hpt_a : ∀ a ∈ cfg.activeProducts N,
        |Sieved_a a - X_a a * W_a a| ≤
          (2 * (N : ℝ) * L ^ (-12 : ℝ)) * ((1 : ℝ) / (a : ℝ)) +
            ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
              (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
      intro a ha
      have ⟨ha_pos, ha_q1⟩ := activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1
      have ha_lt := (hscale_a a ha).2
      have haN : Nat.Coprime a N := WindowConfig.activeProduct_coprime_N ha
      have haz_lt : (a : ℝ) * (z : ℝ) < (η / 16) * (N : ℝ) :=
        (mul_le_mul_of_nonneg_right (WindowConfig.activeProduct_le_scaleUpper ha) hz_pos.le).trans_lt hsz_lt
      have hba := sieved_sum_per_a_brun hN4 hq₁ ha_pos hz3 hη0 hη1 hσ₁_pos h2δ_le1 hMw_nn hC_π_pos
        hadm haN ha_q1 ha_lt haz_lt hq1N hzk hw_diff hw_range hMw
        (smooth_weight_vanish_outside hη_lt hw_diff hw_supp) hC_π
      dsimp only at hba
      have hX_crude : X_a a ≤ 2 * (N : ℝ) / (a : ℝ) := by
        have h1 := (hXa_props a ha).2.1
        have hinv_φ : 1 / (Nat.totient q₁ : ℝ) ≤ 1 :=
          (div_le_one hφq1_pos).mpr (by exact_mod_cast Nat.totient_pos.mpr hq₁)
        calc X_a a ≤ 1 * (2 * (N : ℝ) / ((a : ℝ) * L)) :=
              h1.trans (mul_le_mul_of_nonneg_right hinv_φ (by positivity))
          _ = (2 * (N : ℝ) / (a : ℝ)) / L := by ring
          _ ≤ 2 * (N : ℝ) / (a : ℝ) := div_le_self (by positivity) hL1
      have htail := hbrun_tail a
      dsimp only at htail
      have hterm1 : X_a a * (((∑ p ∈ P.primeFactors, g_sieve a N q₁ p) ^ K / (K.factorial : ℝ)) *
            Real.exp (∑ p ∈ P.primeFactors, g_sieve a N q₁ p)) ≤
          (2 * (N : ℝ) * L ^ (-12 : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
        have hSg_nn : 0 ≤ ∑ p ∈ P.primeFactors, g_sieve a N q₁ p := Finset.sum_nonneg fun p hp => by
          unfold g_sieve; split_ifs
          · exact le_rfl
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            exact one_div_nonneg.mpr (by linarith only [hp2])
        calc _ ≤ (2 * (N : ℝ) / (a : ℝ)) * L ^ (-12 : ℝ) :=
              mul_le_mul hX_crude htail (by positivity) (by positivity)
          _ = (2 * (N : ℝ) * L ^ (-12 : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by ring
      have hba' : |Sieved_a a - X_a a * W_a a| ≤
          X_a a * (((∑ p ∈ P.primeFactors, g_sieve a N q₁ p) ^ K / (K.factorial : ℝ)) *
            Real.exp (∑ p ∈ P.primeFactors, g_sieve a N q₁ p)) +
          ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
            (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
        rw [← mul_assoc (X_a a)]
        exact hba
      linarith only [hba', hterm1]
    have hsum_le : |∑ a ∈ cfg.activeProducts N, (Sieved_a a - X_a a * W_a a)| ≤
        4 * (N : ℝ) * L ^ (-11 : ℝ) + 32 * M_w * C_π * (N : ℝ) * L ^ (-11 : ℝ) := by
      have h1 : (2 * (N : ℝ) * L ^ (-12 : ℝ)) * (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) ≤
          4 * (N : ℝ) * L ^ (-11 : ℝ) := by
        have hLpow : L ^ (-12 : ℝ) * L = L ^ (-11 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; congr 1; norm_num
        calc _ ≤ (2 * (N : ℝ) * L ^ (-12 : ℝ)) * (2 * L) :=
              mul_le_mul_of_nonneg_left hsum_inv_le_2L (by positivity)
          _ = 4 * (N : ℝ) * (L ^ (-12 : ℝ) * L) := by ring
          _ = 4 * (N : ℝ) * L ^ (-11 : ℝ) := by rw [hLpow]
      have h2 : ((cfg.activeProducts N).card : ℝ) *
            (((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
              (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) ≤
          32 * M_w * C_π * (N : ℝ) * L ^ (-11 : ℝ) := by
        have hpow_comb : (N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (N : ℝ) ^ σ₁ ≤ (N : ℝ) * (N : ℝ) ^ (-(12 * δ₁)) := by
          calc (N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (N : ℝ) ^ σ₁
              = (N : ℝ) ^ (δ₁ / 4 + δ₁ + σ₁) := by rw [← Real.rpow_add hNR_pos, ← Real.rpow_add hNR_pos]
            _ ≤ (N : ℝ) ^ (1 - 12 * δ₁) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
                  (by dsimp [δ₁, σ₁]; linarith [hQRH.2.1])
            _ = (N : ℝ) * (N : ℝ) ^ (-(12 * δ₁)) := by
                conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
                rw [← Real.rpow_add hNR_pos, ← sub_eq_add_neg]
        have hL_comb : L ^ (-14 : ℝ) * L ^ 2 ≤ L ^ (-11 : ℝ) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc _ = (((cfg.activeProducts N).card : ℝ) *
                ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ)) *
                (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by ring
          _ ≤ ((N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁) * (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hcard_A hcard_D (Nat.cast_nonneg _) (by positivity))
                (by positivity)
          _ = 32 * M_w * C_π * ((N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (N : ℝ) ^ σ₁) * L ^ 2 := by ring
          _ ≤ 32 * M_w * C_π * ((N : ℝ) * (N : ℝ) ^ (-(12 * δ₁))) * L ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_comb (by positivity)) (sq_nonneg _)
          _ ≤ 32 * M_w * C_π * ((N : ℝ) * L ^ (-14 : ℝ)) * L ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdp hNR_pos.le) (by positivity))
                (sq_nonneg _)
          _ = 32 * M_w * C_π * (N : ℝ) * (L ^ (-14 : ℝ) * L ^ 2) := by ring
          _ ≤ 32 * M_w * C_π * (N : ℝ) * L ^ (-11 : ℝ) :=
              mul_le_mul_of_nonneg_left hL_comb (by positivity)
      calc _ ≤ ∑ a ∈ cfg.activeProducts N,
              ((2 * (N : ℝ) * L ^ (-12 : ℝ)) * ((1 : ℝ) / (a : ℝ)) +
                ((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
                  (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_a)
        _ = (2 * (N : ℝ) * L ^ (-12 : ℝ)) * (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
              ((cfg.activeProducts N).card : ℝ) *
                (((P.divisors.filter (fun d => d.primeFactors.card ≤ K)).card : ℝ) *
                  (32 * M_w * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (N : ℝ) * L ^ (-11 : ℝ) + 32 * M_w * C_π * (N : ℝ) * L ^ (-11 : ℝ) := add_le_add h1 h2
    have hL11 : L * L ^ (-11 : ℝ) = L ^ (-10 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    calc (sieveV z)⁻¹ * |∑ a ∈ cfg.activeProducts N, (Sieved_a a - X_a a * W_a a)|
        ≤ (8 * L) * (4 * (N : ℝ) * L ^ (-11 : ℝ) + 32 * M_w * C_π * (N : ℝ) * L ^ (-11 : ℝ)) :=
          mul_le_mul hVz_inv_le hsum_le (abs_nonneg _) (by positivity)
      _ = (32 + 256 * M_w * C_π) * ((N : ℝ) * (L * L ^ (-11 : ℝ))) := by ring
      _ = (32 + 256 * M_w * C_π) * ((N : ℝ) * L ^ (-10 : ℝ)) := by rw [hL11]
  -- Step 3: Local Euler factor ratio `W_a / V(z) = 𝔖(N; q₁) * (1 + O(L^(-10)))`.
  have hstep3 : |(∑ a ∈ cfg.activeProducts N, X_a a * (W_a a / sieveV z)) -
        singularSeriesMod N q₁ * (∑ a ∈ cfg.activeProducts N, X_a a)| ≤
      200 * ((p.k : ℝ) + 4) * (cfg.windowConstant + 1) * M_N * L ^ ((p.β : ℝ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    set M_lo : ℝ := Real.exp (L ^ α_min)
    have hM4 : 4 ≤ M_lo := (le_max_left 4 _).trans hMbig
    have hkM : 2 * (p.k : ℝ) / M_lo ≤ 1 := by
      rw [div_le_one (by linarith only [hM4])]; exact (le_max_right 4 _).trans hMbig
    have hLz : 4 * L / (z : ℝ) ≤ 1 / 2 := by
      have h1 : L * L ^ (-12 : ℝ) ≤ L ^ (-11 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h2 : L ^ (-11 : ℝ) ≤ 1 / 16 := by
        calc L ^ (-11 : ℝ) ≤ (4 : ℝ) ^ (-11 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hL4.le (by norm_num)
          _ = ((4 : ℝ) ^ (11 : ℕ))⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_cast
          _ ≤ 1 / 16 := by norm_num
      calc 4 * L / (z : ℝ) = 4 * L * (1 / (z : ℝ)) := by ring
        _ ≤ 4 * L * (2 * L ^ (-12 : ℝ)) := mul_le_mul_of_nonneg_left hinv_z (by positivity)
        _ = 8 * (L * L ^ (-12 : ℝ)) := by ring
        _ ≤ 8 * (1 / 16) := by linarith only [h1, h2]
        _ = 1 / 2 := by norm_num
    have hfac_err : 100 * ((p.k : ℝ) / M_lo + L / (z : ℝ) + 1 / (z : ℝ)) ≤
        100 * ((p.k : ℝ) + 4) * L ^ ((p.β : ℝ) - 1) := by
      have h1 : (p.k : ℝ) / M_lo ≤ (p.k : ℝ) * L ^ (-12 : ℝ) := by
        calc (p.k : ℝ) / M_lo = (p.k : ℝ) * Real.exp (-(L ^ α_min)) := by
              dsimp [M_lo]; rw [Real.exp_neg]; ring
          _ ≤ (p.k : ℝ) * L ^ (-12 : ℝ) := mul_le_mul_of_nonneg_left hdM (Nat.cast_nonneg _)
      have h2 : L / (z : ℝ) ≤ 2 * L ^ (-11 : ℝ) := by
        have hL12 : L * L ^ (-12 : ℝ) = L ^ (-11 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; congr 1; norm_num
        calc L / (z : ℝ) = L * (1 / (z : ℝ)) := by ring
          _ ≤ L * (2 * L ^ (-12 : ℝ)) := mul_le_mul_of_nonneg_left hinv_z hL_pos.le
          _ = 2 * (L * L ^ (-12 : ℝ)) := by ring
          _ = 2 * L ^ (-11 : ℝ) := by rw [hL12]
      have hL12_le : L ^ (-12 : ℝ) ≤ L ^ ((p.β : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hβ_pos])
      have hL11_le : L ^ (-11 : ℝ) ≤ L ^ ((p.β : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hβ_pos])
      have hpk_le : (p.k : ℝ) * L ^ (-12 : ℝ) ≤ (p.k : ℝ) * L ^ ((p.β : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hL12_le (Nat.cast_nonneg _)
      linarith only [h1, h2, hinv_z, hL12_le, hL11_le, hpk_le]
    have hq1_pf : ∀ q ∈ q₁.primeFactors, q ≤ z := fun q hq =>
      (Nat.le_of_dvd hq₁ (Nat.dvd_of_mem_primeFactors hq)).trans hq1_z.le
    calc _ ≤ ∑ a ∈ cfg.activeProducts N,
            (200 * ((p.k : ℝ) + 4) * M_N * L ^ ((p.β : ℝ) - 1)) * ((1 : ℝ) / (a : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
          have ⟨ha_pos, ha_q1⟩ := activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1
          have haN : Nat.Coprime a N := WindowConfig.activeProduct_coprime_N ha
          obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
          have hpr : ∀ i : Fin p.k, (r i).Prime := fun i => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1
          have hinj := WindowConfig.primeWindow_inj_of_separated hsep hr
          have hprops := WindowConfig.prod_distinct_primes_props hpr hinj
          have ha_min : ∀ q ∈ (∏ i : Fin p.k, r i).primeFactors, M_lo < (q : ℝ) := by
            intro q hq
            rw [hprops.2.2.1, Finset.mem_image] at hq
            obtain ⟨i, _, rfl⟩ := hq
            have hri := ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).2.1
            have hlam_ge : L ^ α_min ≤ cfg.lam N i := by
              have h1 : L ^ α_min ≤ L ^ (cfg.α i) := Real.rpow_le_rpow_of_exponent_le hL1 (hα_min_le i)
              have h2 : L ^ (cfg.α i) ≤ cfg.lam N i := by
                unfold WindowConfig.lam; split_ifs
                · exact le_rfl
                · have hr1 : 1 ≤ cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
                  exact le_mul_of_one_le_left (Real.rpow_nonneg hL_pos.le _) (one_le_pow₀ hr1)
              exact h1.trans h2
            exact lt_of_le_of_lt (Real.exp_le_exp.mpr hlam_ge) hri
          have hrat := sieve_local_factor_ratio_asymp hN_even hN_pos (show 2 ≤ N by omega) hq₁
            ha_pos haN ha_q1 hz3 hq1_pf hprops.2.2.2.1.le hM4 ha_min hkM hLz
          have hsub_eq : X_a (∏ i, r i) * (W_a (∏ i, r i) / sieveV z) -
                singularSeriesMod N q₁ * X_a (∏ i, r i) =
              X_a (∏ i, r i) * (W_a (∏ i, r i) / sieveV z - singularSeriesMod N q₁) := by ring
          rw [hsub_eq, abs_mul, abs_of_nonneg (hXa_props _ ha).1]
          calc X_a (∏ i, r i) * |W_a (∏ i, r i) / sieveV z - singularSeriesMod N q₁|
              ≤ ((1 / (Nat.totient q₁ : ℝ)) * (2 * (N : ℝ) / (((∏ i, r i : ℕ) : ℝ) * L))) *
                  (singularSeriesMod N q₁ * (100 * ((p.k : ℝ) + 4) * L ^ ((p.β : ℝ) - 1))) :=
                mul_le_mul (hXa_props _ ha).2.1
                  (hrat.trans (mul_le_mul_of_nonneg_left hfac_err hS_pos.le))
                  (abs_nonneg _) (by positivity)
            _ = (200 * ((p.k : ℝ) + 4) * M_N * L ^ ((p.β : ℝ) - 1)) *
                  ((1 : ℝ) / ((∏ i, r i : ℕ) : ℝ)) := by dsimp [M_N]; ring
      _ = (200 * ((p.k : ℝ) + 4) * M_N * L ^ ((p.β : ℝ) - 1)) *
            ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (200 * ((p.k : ℝ) + 4) * M_N * L ^ ((p.β : ℝ) - 1)) * (cfg.windowConstant + 1) :=
          mul_le_mul_of_nonneg_left hsum_inv_le (by positivity)
      _ = 200 * ((p.k : ℝ) + 4) * (cfg.windowConstant + 1) * M_N * L ^ ((p.β : ℝ) - 1) := by ring
  -- Step 4: Replace `X_a` by `(1 / φ(q₁)) * (N / (a * L)) * ∫ w`.
  have hstep4 : |singularSeriesMod N q₁ * (∑ a ∈ cfg.activeProducts N, X_a a) -
        (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) * (∫ t in (0 : ℝ)..1, w t) * M_N| ≤
      C_X * (cfg.windowConstant + 1) * M_N * L ^ ((p.β : ℝ) - 1) := by
    have hrearr : singularSeriesMod N q₁ * (∑ a ∈ cfg.activeProducts N, X_a a) -
          (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) * (∫ t in (0 : ℝ)..1, w t) * M_N =
        singularSeriesMod N q₁ * ∑ a ∈ cfg.activeProducts N,
          (X_a a - (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * (∫ t in (0 : ℝ)..1, w t)) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by dsimp [M_N]; ring
    rw [hrearr, abs_mul, abs_of_pos hS_pos]
    calc singularSeriesMod N q₁ * |∑ a ∈ cfg.activeProducts N, _|
        ≤ singularSeriesMod N q₁ * ∑ a ∈ cfg.activeProducts N,
            (C_X * (1 / (Nat.totient q₁ : ℝ)) * ((N : ℝ) / ((a : ℝ) * L)) * L ^ ((p.β : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => (hXa_props a ha).2.2))
            hS_pos.le
      _ = (C_X * M_N * L ^ ((p.β : ℝ) - 1)) * ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by dsimp [M_N]; ring
      _ ≤ (C_X * M_N * L ^ ((p.β : ℝ) - 1)) * (cfg.windowConstant + 1) :=
          mul_le_mul_of_nonneg_left hsum_inv_le (by positivity)
      _ = C_X * (cfg.windowConstant + 1) * M_N * L ^ ((p.β : ℝ) - 1) := by ring
  -- Step 5: Replace `∑_{a ∈ A(N)} 1 / a` by `cfg.windowConstant`.
  have hstep5 : |(∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) * (∫ t in (0 : ℝ)..1, w t) * M_N -
        cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) * M_N| ≤
      C_h * M_N * L ^ ((p.β : ℝ) - 1) := by
    have hfac : (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) * (∫ t in (0 : ℝ)..1, w t) * M_N -
          cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) * M_N =
        ((∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) - cfg.windowConstant) *
          ((∫ t in (0 : ℝ)..1, w t) * M_N) := by ring
    rw [hfac, abs_mul, hsum_inv_eq, abs_of_nonneg (mul_nonneg hw_int_nn hMN_pos.le)]
    have hL10_le : L ^ (-10 : ℝ) ≤ L ^ ((p.β : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hβ_pos])
    calc _ ≤ (C_h * L ^ (-10 : ℝ)) * (1 * M_N) :=
          mul_le_mul hhN (mul_le_mul_of_nonneg_right hw_int_le1 hMN_pos.le)
            (mul_nonneg hw_int_nn hMN_pos.le) (by positivity)
      _ = C_h * M_N * L ^ (-10 : ℝ) := by ring
      _ ≤ C_h * M_N * L ^ ((p.β : ℝ) - 1) := mul_le_mul_of_nonneg_left hL10_le (by positivity)
  -- Combine all 5 steps via triangle inequality.
  set T_lhs : ℝ := T1_sum cfg N q₁ a₀ z (U_V N) w - T2_sum cfg N q₁ a₀ z (U_V N) (U_V N) w
  set P1 : ℝ := (sieveV z)⁻¹ * ∑ a ∈ cfg.activeProducts N, Sieved_a a
  set P2 : ℝ := ∑ a ∈ cfg.activeProducts N, X_a a * (W_a a / sieveV z)
  set P3 : ℝ := singularSeriesMod N q₁ * ∑ a ∈ cfg.activeProducts N, X_a a
  set P4 : ℝ := (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) * (∫ t in (0 : ℝ)..1, w t) * M_N
  set P5 : ℝ := cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) * M_N
  have hgoal_eq : cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) *
      (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ) / L = P5 := by dsimp [P5, M_N]; ring
  have hrhs_eq : C * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
      (N : ℝ) / L * L ^ ((p.β : ℝ) - 1) = C * M_N * L ^ ((p.β : ℝ) - 1) := by dsimp [M_N]; ring
  change |T_lhs - _| ≤ _
  rw [hgoal_eq, hrhs_eq]
  have htri : |T_lhs - P5| ≤ |T_lhs - P1| + |P1 - P2| + |P2 - P3| + |P3 - P4| + |P4 - P5| := by
    have h1 := abs_sub_le T_lhs P1 P5
    have h2 := abs_sub_le P1 P2 P5
    have h3 := abs_sub_le P2 P3 P5
    have h4 := abs_sub_le P3 P4 P5
    linarith only [h1, h2, h3, h4]
  have h12 : |T_lhs - P1| + |P1 - P2| ≤
      K_abs * (C_56 + 32 + 256 * M_w * C_π) * M_N * L ^ ((p.β : ℝ) - 1) := by
    calc |T_lhs - P1| + |P1 - P2|
        ≤ (C_56 + 32 + 256 * M_w * C_π) * ((N : ℝ) * L ^ (-10 : ℝ)) := by
          linarith only [hstep1, hstep2]
      _ ≤ (C_56 + 32 + 256 * M_w * C_π) * (K_abs * M_N * L ^ ((p.β : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hN_L10_to_MN (by positivity)
      _ = K_abs * (C_56 + 32 + 256 * M_w * C_π) * M_N * L ^ ((p.β : ℝ) - 1) := by ring
  have hpos_M : 0 ≤ M_N * L ^ ((p.β : ℝ) - 1) := by positivity
  calc |T_lhs - P5|
      ≤ (K_abs * (C_56 + 32 + 256 * M_w * C_π) +
          200 * ((p.k : ℝ) + 4) * (cfg.windowConstant + 1) +
          C_X * (cfg.windowConstant + 1) + C_h) * (M_N * L ^ ((p.β : ℝ) - 1)) := by
        linarith only [htri, h12, hstep3, hstep4, hstep5]
    _ ≤ C * (M_N * L ^ ((p.β : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos_M
        dsimp [C]; linarith
    _ = C * M_N * L ^ ((p.β : ℝ) - 1) := by ring

end MainAsymptotic

end GoldbachE9
