import GoldbachE9.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Window Disjointness, Unique Factorization, and Exact Indicator `G_k`

This module proves:
1. Eventual window separation and pairwise disjointness of `cfg.primeWindow N i`
   for both Configuration (A) and Configuration (B).
2. Unique factorization inside `cfg.activeProducts N`, squarefreeness, coprimality to `N`,
   exact prime factor counts (`ω = Ω = k`), and `μ(a) = (-1)^k`.
3. Subexponential scale bound `cfg.activeScaleUpper N < N^δ` for every fixed `δ > 0`.
4. Exact interior unique factorization and indicator identity `G_k(v) ∈ {0, 1}` for
   `v > (η / 4) N`.
5. Exact `1 + E_{k+1}` arithmetic properties (`μ(N-p) = (-1)^{k+1}`, `ω = Ω = k+1`)
   and the sharp multiplicity/distinctness cleanup bound
   `bandCount - bandDistinctCount ≤ ⌊S_A(N)^2⌋₊ + ω(N)`.
-/

open scoped Classical ArithmeticFunction.Moebius
open Filter Topology Finset

namespace GoldbachE9

namespace WindowConfig

/-- Window separation: `c_i * λ_i(N) < λ_j(N)` for all `i < j`, and `0 < λ_i(N)` for all `i`. -/
def WindowsSeparated {k : ℕ} (cfg : WindowConfig k) (N : ℕ) : Prop :=
  (∀ i : Fin k, 0 < cfg.lam N i) ∧
  (∀ i j : Fin k, i < j → cfg.c i * cfg.lam N i < cfg.lam N j)

lemma windows_disjoint_of_separated {k : ℕ} {cfg : WindowConfig k} {N : ℕ}
    (hsep : cfg.WindowsSeparated N) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (cfg.primeWindow N i) (cfg.primeWindow N j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rw [mem_primeWindow_iff] at hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h1 := hsep.2 i j hlt
    have hexp : Real.exp (cfg.c i * cfg.lam N i) < Real.exp (cfg.lam N j) :=
      Real.exp_strictMono h1
    linarith [hpi.2.2.1, hpj.2.1]
  · have h1 := hsep.2 j i hgt
    have hexp : Real.exp (cfg.c j * cfg.lam N j) < Real.exp (cfg.lam N i) :=
      Real.exp_strictMono h1
    linarith [hpj.2.2.1, hpi.2.1]

/-- For every `WindowConfig k`, windows are eventually separated as `N → ∞`. -/
lemma eventually_windowsSeparated {k : ℕ} (cfg : WindowConfig k) :
    ∀ᶠ N : ℕ in atTop, cfg.WindowsSeparated N := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_gt1 : ∀ᶠ N : ℕ in atTop, 1 < Real.log (N : ℝ) :=
    hlog_top.eventually (Filter.eventually_gt_atTop 1)
  cases hcfg : cfg.isConfigA
  · -- Configuration (B): `lam N i = r_sep^i * (log N)^(α i)` with constant `α`
    filter_upwards [hlog_gt1] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    constructor
    · intro i
      unfold lam
      rw [hcfg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hri : 1 < cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
      exact mul_pos (pow_pos (by linarith) _) (Real.rpow_pos_of_pos hlog_pos _)
    · intro i j hij
      unfold lam
      rw [hcfg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hαeq : cfg.α i = cfg.α j := cfg.hB_const hcfg i j
      rw [hαeq]
      have hrpow_pos : 0 < (Real.log (N : ℝ)) ^ cfg.α j := Real.rpow_pos_of_pos hlog_pos _
      have hri : 1 < cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
      have hc_lt_r : cfg.c i < cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
      have hpow_le : cfg.r_sep ^ ((i : ℕ) + 1) ≤ cfg.r_sep ^ (j : ℕ) :=
        pow_le_pow_right₀ (le_of_lt hri) (Nat.succ_le_of_lt hij)
      have hpow_pos : 0 < cfg.r_sep ^ (i : ℕ) := pow_pos (by linarith) _
      calc cfg.c i * (cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ cfg.α j)
          = (cfg.c i * cfg.r_sep ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ cfg.α j := by ring
        _ < (cfg.r_sep * cfg.r_sep ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ cfg.α j := by
            gcongr
        _ = cfg.r_sep ^ ((i : ℕ) + 1) * (Real.log (N : ℝ)) ^ cfg.α j := by
            rw [pow_succ']
        _ ≤ cfg.r_sep ^ (j : ℕ) * (Real.log (N : ℝ)) ^ cfg.α j := by
            gcongr
  · -- Configuration (A): `lam N i = (log N)^(α i)` with `StrictMono α`
    have hmono : StrictMono cfg.α := cfg.hA_mono hcfg
    have hpair : ∀ i j : Fin k, i < j →
        ∀ᶠ N : ℕ in atTop, cfg.c i * cfg.lam N i < cfg.lam N j := by
      intro i j hij
      have hdiff : 0 < cfg.α j - cfg.α i := sub_pos.mpr (hmono hij)
      have hrpow_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (cfg.α j - cfg.α i)) atTop atTop :=
        (tendsto_rpow_atTop hdiff).comp hlog_top
      filter_upwards [hlog_gt1, hrpow_top.eventually (Filter.eventually_gt_atTop (cfg.c i))] with N hN hgt
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
      unfold lam
      rw [hcfg]
      simp only [↓reduceIte]
      have h1 : (Real.log (N : ℝ)) ^ cfg.α j =
          (Real.log (N : ℝ)) ^ (cfg.α j - cfg.α i) * (Real.log (N : ℝ)) ^ cfg.α i := by
        rw [← Real.rpow_add hlog_pos]
        ring_nf
      rw [h1]
      exact mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hlog_pos _)
    have hall : ∀ᶠ N : ℕ in atTop, ∀ i j : Fin k, i < j → cfg.c i * cfg.lam N i < cfg.lam N j := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i < j
      · filter_upwards [hpair i j hij] with N hN _
        exact hN
      · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    filter_upwards [hlog_gt1, hall] with N hN hsep
    refine ⟨fun i => ?_, hsep⟩
    unfold lam
    rw [hcfg]
    simp only [↓reduceIte]
    exact Real.rpow_pos_of_pos (by linarith) _

/-- Unique factorization of elements of `activeProducts N` when windows are separated. -/
lemma activeProducts_unique_factorization {k : ℕ} {cfg : WindowConfig k} {N : ℕ}
    (hsep : cfg.WindowsSeparated N) {r r' : Fin k → ℕ}
    (hr : ∀ i, r i ∈ cfg.primeWindow N i) (hr' : ∀ i, r' i ∈ cfg.primeWindow N i)
    (heq : (∏ i, r i) = ∏ i, r' i) : r = r' := by
  funext i
  have hpi : (r i).Prime := ((mem_primeWindow_iff cfg N i).mp (hr i)).1
  have hdvd : r i ∣ ∏ j : Fin k, r' j := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := (hpi.prime.dvd_finsetProd_iff r').mp hdvd
  have hpj : (r' j).Prime := ((mem_primeWindow_iff cfg N j).mp (hr' j)).1
  have hri_eq : r i = r' j := (Nat.prime_dvd_prime_iff_eq hpi hpj).mp hj
  have hij : i = j := by
    by_contra hne
    have hdisj := windows_disjoint_of_separated hsep hne
    exact Finset.disjoint_left.mp hdisj (hr i) (hri_eq ▸ hr' j)
  subst hij
  exact hri_eq

lemma primeWindow_inj_of_separated {k : ℕ} {cfg : WindowConfig k} {N : ℕ}
    (hsep : cfg.WindowsSeparated N) {r : Fin k → ℕ}
    (hr : ∀ i, r i ∈ cfg.primeWindow N i) : Function.Injective r := by
  intro i j hij
  by_contra hne
  exact Finset.disjoint_left.mp (windows_disjoint_of_separated hsep hne) (hr i) (hij ▸ hr j)

/-- Arithmetic properties of a product of `k` pairwise-distinct primes (in particular `a ∈ A(N)`). -/
lemma prod_distinct_primes_props {k : ℕ} {r : Fin k → ℕ}
    (hprime : ∀ i, (r i).Prime) (hinj : Function.Injective r) :
    let a := ∏ i : Fin k, r i
    0 < a ∧ Squarefree a ∧
    a.primeFactors = Finset.univ.image r ∧
    a.primeFactors.card = k ∧
    a.primeFactorsList.length = k ∧
    ArithmeticFunction.moebius a = (-1 : ℤ) ^ k := by
  intro a
  have ha_pos : 0 < a := Finset.prod_pos fun i _ => (hprime i).pos
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hsq : Squarefree a := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpsq
    -- Show `p` divides at most one factor `r i`, and `p^2` cannot divide `r i`.
    have hp_dvd : p ∣ ∏ i : Fin k, r i := dvd_trans (dvd_mul_left p p) hpsq
    obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff r).mp hp_dvd
    have hp_eq : p = r i := (Nat.prime_dvd_prime_iff_eq hp (hprime i)).mp hi
    subst hp_eq
    have hsplit : a = r i * ∏ j ∈ Finset.univ.erase i, r j := by
      dsimp only [a]
      rw [Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)]
    rw [hsplit] at hpsq
    have hdiv_rest : r i ∣ ∏ j ∈ Finset.univ.erase i, r j :=
      (Nat.mul_dvd_mul_iff_left (hprime i).pos).mp hpsq
    obtain ⟨j, hjmem, hjdvd⟩ := ((hprime i).prime.dvd_finsetProd_iff r).mp hdiv_rest
    have heq_ij : r i = r j := (Nat.prime_dvd_prime_iff_eq (hprime i) (hprime j)).mp hjdvd
    exact (Finset.mem_erase.mp hjmem).1 (hinj heq_ij).symm
  have hpf : a.primeFactors = Finset.univ.image r := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hp, hdvd, _⟩
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff r).mp hdvd
      exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hp (hprime i)).mp hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hprime i, Finset.dvd_prod_of_mem r (Finset.mem_univ i), ha_ne⟩
  have hcard : a.primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hlen : a.primeFactorsList.length = k := by
    have hnd : a.primeFactorsList.Nodup :=
      (Nat.squarefree_iff_nodup_primeFactorsList ha_ne).mp hsq
    have htf : a.primeFactorsList.toFinset = a.primeFactors := rfl
    rw [← List.toFinset_card_of_nodup hnd, htf, hcard]
  have hmob : ArithmeticFunction.moebius a = (-1 : ℤ) ^ k := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    have hcf : ArithmeticFunction.cardFactors a = a.primeFactorsList.length := by
      simp [ArithmeticFunction.cardFactors]
    rw [hcf, hlen]
  exact ⟨ha_pos, hsq, hpf, hcard, hlen, hmob⟩

lemma activeProduct_coprime_N {k : ℕ} {cfg : WindowConfig k} {N a : ℕ}
    (ha : a ∈ cfg.activeProducts N) : Nat.Coprime a N := by
  obtain ⟨r, hr, rfl⟩ := (mem_activeProducts_iff cfg N).mp ha
  refine Nat.coprime_prod_left_iff.mpr fun i _ => ?_
  have hpi := (mem_primeWindow_iff cfg N i).mp (hr i)
  exact hpi.1.coprime_iff_not_dvd.mpr hpi.2.2.2

lemma activeProduct_le_scaleUpper {k : ℕ} {cfg : WindowConfig k} {N a : ℕ}
    (ha : a ∈ cfg.activeProducts N) : (a : ℝ) ≤ cfg.activeScaleUpper N := by
  obtain ⟨r, hr, rfl⟩ := (mem_activeProducts_iff cfg N).mp ha
  unfold activeScaleUpper
  push_cast
  gcongr with i _
  exact ((mem_primeWindow_iff cfg N i).mp (hr i)).2.2.1

/-- Subexponential scale bound: for any fixed `δ > 0`, eventually `S_A(N) < N^δ`. -/
lemma eventually_activeScaleUpper_lt_rpow {k : ℕ} (cfg : WindowConfig k) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, cfg.activeScaleUpper N < (N : ℝ) ^ δ := by
  -- Show `(∑ i, c_i * lam N i) / log N → 0 < δ`.
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm : ∀ i : Fin k,
      Tendsto (fun N : ℕ => cfg.c i * cfg.lam N i / Real.log (N : ℝ)) atTop (𝓝 0) := by
    intro i
    have hα_lt1 : cfg.α i < 1 := by
      have hk_bound : ((k : ℝ) - 7) / (2 * (k : ℝ) + 3) < 1 := by
        have hden : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
        rw [div_lt_one hden]
        linarith
      exact lt_trans (cfg.hα_lt i) hk_bound
    have hdiff : 0 < 1 - cfg.α i := sub_pos.mpr hα_lt1
    have hpow_zero : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-(1 - cfg.α i))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hdiff).comp hlog_top
    let hconst : ℝ := if cfg.isConfigA then cfg.c i else cfg.c i * cfg.r_sep ^ (i : ℕ)
    have hmul : Tendsto (fun N : ℕ => hconst * (Real.log (N : ℝ)) ^ (-(1 - cfg.α i))) atTop (𝓝 0) := by
      simpa using hpow_zero.const_mul hconst
    refine hmul.congr' ?_
    filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop 1)] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    unfold lam
    have hrpow : (Real.log (N : ℝ)) ^ (-(1 - cfg.α i)) =
        (Real.log (N : ℝ)) ^ cfg.α i / Real.log (N : ℝ) := by
      rw [show -(1 - cfg.α i) = cfg.α i - 1 by ring, Real.rpow_sub hlog_pos, Real.rpow_one]
    rw [hrpow]
    dsimp only [hconst]
    split_ifs <;> ring
  have hsum_zero : Tendsto (fun N : ℕ => (∑ i : Fin k, cfg.c i * cfg.lam N i) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ => hterm i
    simpa [Finset.sum_div] using h
  filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop 1),
      hsum_zero.eventually (Iio_mem_nhds hδ),
      Filter.eventually_gt_atTop (1 : ℕ)] with N hlog hratio hN1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hsum_lt : ∑ i : Fin k, cfg.c i * cfg.lam N i < δ * Real.log (N : ℝ) :=
    (div_lt_iff₀ hlog_pos).mp hratio
  unfold activeScaleUpper
  rw [← Real.exp_sum, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) δ]
  exact Real.exp_strictMono hsum_lt

end WindowConfig

/-- Direct indicator `G_k(v) = ∑_{a ∣ v, a ∈ A(N)} 1_P(v / a)` from Equation (5.3). -/
noncomputable def G_k {k : ℕ} (cfg : WindowConfig k) (N v : ℕ) : ℕ :=
  ∑ a ∈ (cfg.activeProducts N).filter (· ∣ v), if (v / a).Prime then 1 else 0

/-- For `v` in the interior (`(η / 4) N < v`) and `N` large enough that
`(cfg.activeScaleUpper N)^2 < (η / 4) N`, the free prime `ℓ = v / a` strictly exceeds
all window endpoints, so the representation `v = ℓ * a` is unique and `G_k(v) ∈ {0, 1}`. -/
lemma interior_unique_factorization {k : ℕ} {cfg : WindowConfig k} {N v : ℕ}
    (hsep : cfg.WindowsSeparated N)
    (hscale : ∀ i : Fin k, Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N < (v : ℝ))
    {ℓ ℓ' : ℕ} {r r' : Fin k → ℕ}
    (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime)
    (hr : ∀ i, r i ∈ cfg.primeWindow N i) (hr' : ∀ i, r' i ∈ cfg.primeWindow N i)
    (hv : v = ℓ * ∏ i, r i) (hv' : v = ℓ' * ∏ i, r' i) :
    ℓ = ℓ' ∧ r = r' := by
  have ha_mem : (∏ i, r i) ∈ cfg.activeProducts N :=
    (WindowConfig.mem_activeProducts_iff cfg N).mpr ⟨r, hr, rfl⟩
  have ha_le : ((∏ i, r i : ℕ) : ℝ) ≤ cfg.activeScaleUpper N :=
    WindowConfig.activeProduct_le_scaleUpper ha_mem
  have ha_pos : (0 : ℝ) < ((∏ i, r i : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.pos
  have hℓ_gt : ∀ i : Fin k, r' i < ℓ := by
    intro i
    have hri_le : (r' i : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i) :=
      ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr' i)).2.2.1
    have h1 : (r' i : ℝ) * ((∏ j, r j : ℕ) : ℝ) < (v : ℝ) := by
      calc (r' i : ℝ) * ((∏ j, r j : ℕ) : ℝ)
          ≤ Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N :=
            mul_le_mul hri_le ha_le (le_of_lt ha_pos) (le_of_lt (Real.exp_pos _))
        _ < (v : ℝ) := hscale i
    have h2 : (v : ℝ) = (ℓ : ℝ) * ((∏ j, r j : ℕ) : ℝ) := by
      rw [hv]; push_cast; rfl
    rw [h2] at h1
    have h3 : (r' i : ℝ) < (ℓ : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt ha_pos)
    exact_mod_cast h3
  have hdvd : ℓ ∣ ℓ' * ∏ i, r' i := by
    rw [← hv', hv]
    exact dvd_mul_right ℓ _
  rcases hℓ.prime.dvd_mul.mp hdvd with hℓℓ' | hℓprod
  · have hℓeq : ℓ = ℓ' := (Nat.prime_dvd_prime_iff_eq hℓ hℓ').mp hℓℓ'
    have hprodeq : (∏ i, r i) = ∏ i, r' i := by
      have heq : ℓ * ∏ i, r i = ℓ * ∏ i, r' i := by rw [← hv, hv', hℓeq]
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos heq
    exact ⟨hℓeq, WindowConfig.activeProducts_unique_factorization hsep hr hr' hprodeq⟩
  · obtain ⟨i, _, hi⟩ := (hℓ.prime.dvd_finsetProd_iff r').mp hℓprod
    have hp_eq : ℓ = r' i := (Nat.prime_dvd_prime_iff_eq hℓ
      ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr' i)).1).mp hi
    exact absurd hp_eq (ne_of_gt (hℓ_gt i))

/-- Exact `G_k(v) ∈ {0, 1}` indicator identity in the interior region. -/
lemma G_k_eq_indicator {k : ℕ} {cfg : WindowConfig k} {N v : ℕ}
    (hsep : cfg.WindowsSeparated N)
    (hscale : ∀ i : Fin k, Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N < (v : ℝ)) :
    G_k cfg N v =
      if (∃ (ℓ : ℕ) (r : Fin k → ℕ), ℓ.Prime ∧ (∀ i, r i ∈ cfg.primeWindow N i) ∧
          v = ℓ * ∏ i, r i)
      then 1 else 0 := by
  unfold G_k
  split_ifs with hex
  · obtain ⟨ℓ, r, hℓ, hr, hv⟩ := hex
    have ha_mem : (∏ i, r i) ∈ (cfg.activeProducts N).filter (· ∣ v) := by
      rw [Finset.mem_filter, WindowConfig.mem_activeProducts_iff]
      exact ⟨⟨r, hr, rfl⟩, ⟨ℓ, by rw [hv, mul_comm]⟩⟩
    have ha_pos : 0 < ∏ i, r i :=
      Finset.prod_pos fun i _ => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.pos
    have hdiv : v / (∏ i, r i) = ℓ := by
      rw [hv, Nat.mul_div_cancel ℓ ha_pos]
    rw [Finset.sum_eq_single (∏ i, r i)]
    · simp [hdiv, hℓ]
    · intro a' ha' hne
      rw [Finset.mem_filter, WindowConfig.mem_activeProducts_iff] at ha'
      obtain ⟨⟨r', hr', rfl⟩, hdvd⟩ := ha'
      split_ifs with hp'
      · have hv' : v = (v / ∏ i, r' i) * ∏ i, r' i := (Nat.div_mul_cancel hdvd).symm
        have ⟨_, hreq⟩ := interior_unique_factorization hsep hscale hℓ hp' hr hr' hv hv'
        exact absurd (congrArg (fun f => ∏ i, f i) hreq.symm) hne
      · rfl
    · intro hnot; exact absurd ha_mem hnot
  · refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_filter, WindowConfig.mem_activeProducts_iff] at ha
    obtain ⟨⟨r, hr, rfl⟩, hdvd⟩ := ha
    split_ifs with hp'
    · exfalso
      exact hex ⟨v / ∏ i, r i, r, hp', hr, (Nat.div_mul_cancel hdvd).symm⟩
    · rfl

/-- Exact `1 + E_{k+1}` arithmetic properties for any pairwise-distinct representation. -/
lemma bandDistinct_arithmetic {k : ℕ} {cfg : WindowConfig k} {N q₁ a₀ p : ℕ}
    (hp : bandDistinctPred cfg N q₁ a₀ p) :
    Squarefree (N - p) ∧
    (N - p).primeFactors.card = k + 1 ∧
    (N - p).primeFactorsList.length = k + 1 ∧
    ArithmeticFunction.moebius (N - p) = (-1 : ℤ) ^ (k + 1) := by
  obtain ⟨_, _, _, ℓ, r, hℓ, hr, hNp, hinj, hℓne, _, _⟩ := hp
  let f : Fin (k + 1) → ℕ := Fin.cons ℓ r
  have hf_prime : ∀ i : Fin (k + 1), (f i).Prime := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa [f] using hℓ
    · intro j
      simpa [f] using ((WindowConfig.mem_primeWindow_iff cfg N j).mp (hr j)).1
  have hf_inj : Function.Injective f := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro _; rfl
    · intro hij
      simp only [f, Fin.cons_zero, Fin.cons_succ] at hij
      exact absurd hij (hℓne j')
    · intro hij
      simp only [f, Fin.cons_zero, Fin.cons_succ] at hij
      exact absurd hij.symm (hℓne i')
    · intro hij
      simp only [f, Fin.cons_succ] at hij
      exact congrArg Fin.succ (hinj hij)
  have hprod : ∏ i : Fin (k + 1), f i = N - p := by
    rw [Fin.prod_univ_succ]
    simpa [f] using hNp.symm
  have hprops := WindowConfig.prod_distinct_primes_props hf_prime hf_inj
  rw [hprod] at hprops
  exact ⟨hprops.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, hprops.2.2.2.2.2⟩

/-- Sharp deterministic bound on the gap between `bandCount` and `bandDistinctCount`:
when windows are separated, any non-distinct representation has either `p ∣ N`
or `N - p ≤ (activeScaleUpper N)^2`. -/
lemma bandCount_sub_bandDistinctCount_le {k : ℕ} {cfg : WindowConfig k} {N q₁ a₀ : ℕ}
    (hsep : cfg.WindowsSeparated N) (hN : 0 < N) :
    bandDistinctCount cfg N q₁ a₀ ≤ bandCount cfg N q₁ a₀ ∧
    bandCount cfg N q₁ a₀ - bandDistinctCount cfg N q₁ a₀ ≤
      ⌊(cfg.activeScaleUpper N) ^ 2⌋₊ + N.primeFactors.card := by
  let S := (Finset.range N).filter (fun p => bandPred cfg N q₁ a₀ p)
  let D := (Finset.range N).filter (fun p => bandDistinctPred cfg N q₁ a₀ p)
  have hsub : D ⊆ S := by
    intro p hp
    simp only [D, S, Finset.mem_filter] at hp ⊢
    obtain ⟨h1, h2, h3, h4, ℓ, r, h5, h6, h7, _⟩ := hp
    exact ⟨h1, h2, h3, h4, ℓ, r, h5, h6, h7⟩
  have hle : D.card ≤ S.card := Finset.card_le_card hsub
  refine ⟨hle, ?_⟩
  change S.card - D.card ≤ _
  rw [← Finset.card_sdiff_of_subset hsub]
  -- Map `S \ D` into two pieces: `{p ∈ S \ D | p ∣ N}` and `{p ∈ S \ D | ¬ p ∣ N}`.
  let E₁ := (S \ D).filter (fun p => p ∣ N)
  let E₂ := (S \ D).filter (fun p => ¬ p ∣ N)
  have hpart : (S \ D).card = E₁.card + E₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S \ D) (p := fun p => p ∣ N)).symm
  rw [hpart, add_comm]
  refine Nat.add_le_add ?_ ?_
  · -- `E₂`: every `p ∈ E₂` has `N - p ∈ Finset.Icc 1 ⌊(activeScaleUpper N)^2⌋₊`,
    -- and `p ↦ N - p` is injective on `p < N`.
    have hinj : Set.InjOn (fun p => N - p) (E₂ : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 : p₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₁).1).1).1
      have h2 : p₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).1).1).1
      omega
    have hmap : E₂.image (fun p => N - p) ⊆ Finset.Icc 1 ⌊(cfg.activeScaleUpper N) ^ 2⌋₊ := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      simp only [E₂, Finset.mem_filter, Finset.mem_sdiff, S, D] at hp
      obtain ⟨⟨⟨_, hp_prime, hp_lt, hp_mod, ℓ, r, hℓ, hr, hNp⟩, hnotD⟩, hp_ndvd⟩ := hp
      have hinj_r : Function.Injective r := WindowConfig.primeWindow_inj_of_separated hsep hr
      have hp_ne_r : ∀ i, p ≠ r i := by
        intro i hpr
        have hri_ndvd : ¬ r i ∣ N := ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).2.2.2
        have hdvd_Np : r i ∣ N - p := by
          rw [hNp]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) ℓ
        rw [← hpr] at hdvd_Np
        have hdvd_N : p ∣ N := by
          have := (Nat.dvd_add_right (dvd_refl p)).mpr hdvd_Np
          rwa [Nat.add_sub_cancel' (le_of_lt hp_lt)] at this
        exact hp_ndvd hdvd_N
      have hp_ne_ℓ : p ≠ ℓ := by
        rintro rfl
        have hdvd_Np : p ∣ N - p := by rw [hNp]; exact dvd_mul_right p _
        have hdvd_N : p ∣ N := by
          have := (Nat.dvd_add_right (dvd_refl p)).mpr hdvd_Np
          rwa [Nat.add_sub_cancel' (le_of_lt hp_lt)] at this
        exact hp_ndvd hdvd_N
      -- Hence `ℓ` MUST equal `r i` for some `i`, otherwise `p ∈ D`!
      have hℓ_eq_some : ∃ i, ℓ = r i := by
        by_contra hno
        push Not at hno
        exact hnotD ⟨Finset.mem_range.mpr hp_lt, hp_prime, hp_lt, hp_mod,
          ℓ, r, hℓ, hr, hNp, hinj_r, hno, hp_ne_ℓ, hp_ne_r⟩
      obtain ⟨i, rfl⟩ := hℓ_eq_some
      have ha_mem : (∏ j, r j) ∈ cfg.activeProducts N :=
        (WindowConfig.mem_activeProducts_iff cfg N).mpr ⟨r, hr, rfl⟩
      have ha_le : ((∏ j, r j : ℕ) : ℝ) ≤ cfg.activeScaleUpper N :=
        WindowConfig.activeProduct_le_scaleUpper ha_mem
      have hri_le : (r i : ℝ) ≤ cfg.activeScaleUpper N := by
        have h1 : (r i : ℝ) ≤ ((∏ j, r j : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_of_dvd
            (Finset.prod_pos fun j _ => ((WindowConfig.mem_primeWindow_iff cfg N j).mp (hr j)).1.pos)
            (Finset.dvd_prod_of_mem r (Finset.mem_univ i))
        exact le_trans h1 ha_le
      have hNp_le : ((N - p : ℕ) : ℝ) ≤ (cfg.activeScaleUpper N) ^ 2 := by
        rw [hNp, sq, Nat.cast_mul]
        exact mul_le_mul hri_le ha_le (Nat.cast_nonneg _)
          (le_trans (Nat.cast_nonneg _) hri_le)
      rw [Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hNp_le⟩
    calc E₂.card = (E₂.image (fun p => N - p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ⌊(cfg.activeScaleUpper N) ^ 2⌋₊).card := Finset.card_le_card hmap
      _ = ⌊(cfg.activeScaleUpper N) ^ 2⌋₊ := by simp
  · -- `E₁`: every `p ∈ E₁` is a prime dividing `N`, hence `p ∈ N.primeFactors`.
    have hsub1 : E₁ ⊆ N.primeFactors := by
      intro p hp
      simp only [E₁, Finset.mem_filter, Finset.mem_sdiff, S] at hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1.1.2.1, hp.2, hN.ne'⟩
    exact Finset.card_le_card hsub1

end GoldbachE9
