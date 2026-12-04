import GoldbachE9.Parameters
import GoldbachE9.Statement
import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Reduction.BilinearSplit
import GoldbachE9.Analysis.ComplexAnalysis
import GoldbachE9.Analysis.SmoothMollifier
import GoldbachE9.Analysis.MajorArc
import GoldbachE9.MinorArc.MinorArcEngine
import GoldbachE9.MainReduction

/-!
# Main Theorems: Type II Bilinear Bound, Theorem 1 (Eqs. (1.2)–(1.3)), and Corollary 1'

This top-level module assembles the complete proof of exact band-restricted `1 + E_r` (`r ≥ 9`,
in particular `1 + E_9`) Goldbach asymptotics under `QRH σ₀` (and hence `GRH`):

1. **Section 1 — Parameter Matching (`exists_paramSet_for_windowConfig`)**:
   Constructs a certified rational `ParamSet` matching any admissible `WindowConfig k` (`k ≥ 8`,
   both Configuration (A) and Configuration (B)), plus the canonical `k = 8` match.
2. **Section 2 — Smooth Dyadic Partition of Unity & Even Cutoff (`dyadicBump`, `evenCutoffPsi`)**:
   Explicit `C^∞` dyadic partition of unity supported in `[1, 4]` and `C^∞` even cutoff equal
   to `1` on `[-4, 4]` and supported in `[-6, 6]`.
3. **Section 3 — Type II Bilinear Bound (`typeII_T3_bound`, Eq. `(5.8)`)**:
   Combines coprimality stripping `(d * r, N) = 1`, Dirichlet character expansion modulo `q₁`,
   fine-box covering of ratio `1 + η / 10` with interior containment, smooth Mellin inversion,
   dyadic scale decomposition, prime Cauchy–Schwarz + Chebyshev, shared-prime error, reflected
   determinant identity, Major Arc Proposition 4.1, and Minor Arc Per-Box Engine.
4. **Section 4 — Published Main Theorems (`theorem_1_smooth`, `theorem_1_uniform`,
   `theorem_1_general`, `theorem_1_canonical_k8`, and Corollary 1'(1)–(3))**.
-/

set_option Elab.async false

open scoped Classical Real Topology BigOperators ContDiff FourierTransform
  ArithmeticFunction ArithmeticFunction.Moebius
open Filter Set Finset MeasureTheory

namespace GoldbachE9

/-! ## Section 1: Parameter Matching for Any `WindowConfig k` (`k ≥ 8`, Config A & Config B) -/

section ParameterMatching

/-- For any `k ≥ 8` and any admissible `WindowConfig k` (Configuration (A) or (B)), there exists
a certified rational `ParamSet` with `p.k = k`, `p.α ≤ cfg.α i < p.β`, `cfg.c i ≤ p.c_max`,
and `p.r_sep ≤ cfg.r_sep`. -/
theorem exists_paramSet_for_windowConfig {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k) :
    ∃ p : ParamSet,
      p.k = k ∧
      (∀ i : Fin k, (p.α : ℝ) ≤ cfg.α i) ∧
      (∀ i : Fin k, cfg.α i < (p.β : ℝ)) ∧
      (∀ i : Fin k, cfg.c i ≤ (p.c_max : ℝ)) ∧
      (p.r_sep : ℝ) ≤ cfg.r_sep := by
  have hk0 : 0 < k := by omega
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk0⟩, Finset.mem_univ _⟩
  let α_min_R : ℝ := Finset.univ.inf' hne cfg.α
  let α_max_R : ℝ := Finset.univ.sup' hne cfg.α
  let c_max_R : ℝ := Finset.univ.sup' hne cfg.c
  have hα_min_pos : 0 < α_min_R :=
    (Finset.lt_inf'_iff hne).mpr fun i _ => cfg.hα_pos i
  have hα_min_le : ∀ i : Fin k, α_min_R ≤ cfg.α i := fun i =>
    Finset.inf'_le cfg.α (Finset.mem_univ i)
  have hα_le_max : ∀ i : Fin k, cfg.α i ≤ α_max_R := fun i =>
    Finset.le_sup' cfg.α (Finset.mem_univ i)
  have hα_min_le_max : α_min_R ≤ α_max_R :=
    le_trans (hα_min_le ⟨0, hk0⟩) (hα_le_max ⟨0, hk0⟩)
  have hcrit_cast : (criticalAlpha k : ℝ) = ((k : ℝ) - 7) / (2 * (k : ℝ) + 3) := by
    unfold criticalAlpha
    push_cast
    rfl
  have hα_max_lt : α_max_R < (criticalAlpha k : ℝ) := by
    rw [hcrit_cast]
    exact (Finset.sup'_lt_iff hne).mpr fun i _ => cfg.hα_lt i
  have hc_le_max : ∀ i : Fin k, cfg.c i ≤ c_max_R := fun i =>
    Finset.le_sup' cfg.c (Finset.mem_univ i)
  have hc_max_gt1 : 1 < c_max_R :=
    lt_of_lt_of_le (cfg.hc ⟨0, hk0⟩) (hc_le_max ⟨0, hk0⟩)
  have hr_sep_gt : 1 + (8 / 3 : ℝ) * c_max_R < cfg.r_sep := by
    obtain ⟨i_c, _, hi_c⟩ := Finset.exists_mem_eq_sup' hne cfg.c
    rw [show c_max_R = cfg.c i_c from hi_c]
    exact cfg.hr_sep i_c
  obtain ⟨α_min_q, hα_min_q_pos, hα_min_q_lt⟩ := exists_rat_btwn hα_min_pos
  obtain ⟨α_max_q, hα_max_q_gt, hα_max_q_lt⟩ := exists_rat_btwn hα_max_lt
  have hα_min_q_posQ : 0 < α_min_q := by exact_mod_cast hα_min_q_pos
  have hα_leQ : α_min_q ≤ α_max_q := by
    have hltR : (α_min_q : ℝ) < (α_max_q : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hltR)
  have hα_ltQ : α_max_q < criticalAlpha k := by exact_mod_cast hα_max_q_lt
  have hc_upper : c_max_R < (3 / 8 : ℝ) * (cfg.r_sep - 1) := by linarith
  obtain ⟨c_max_q, hc_max_q_gt, hc_max_q_lt⟩ := exists_rat_btwn hc_upper
  have hc_max_q_gt1Q : 1 < c_max_q := by
    have h1 : (1 : ℝ) < (c_max_q : ℝ) := lt_trans hc_max_gt1 hc_max_q_gt
    exact_mod_cast h1
  have hr_lower : 1 + (8 / 3 : ℝ) * (c_max_q : ℝ) < cfg.r_sep := by linarith
  obtain ⟨r_sep_q, hr_sep_q_gt, hr_sep_q_lt⟩ := exists_rat_btwn hr_lower
  have hr_sep_q_gtQ : 1 + (8 / 3 : ℚ) * c_max_q < r_sep_q := by
    have h1 : ((1 + (8 / 3 : ℚ) * c_max_q : ℚ) : ℝ) < (r_sep_q : ℝ) := by
      push_cast; exact hr_sep_q_gt
    exact_mod_cast h1
  let p : ParamSet :=
    mkGeneralParamSet k hk α_min_q α_max_q c_max_q r_sep_q
      hα_min_q_posQ hα_leQ hα_ltQ hc_max_q_gt1Q hr_sep_q_gtQ
  have hp_k : p.k = k := rfl
  have hp_α : p.α = α_min_q := rfl
  have hp_β_gt : (α_max_q : ℝ) < (p.β : ℝ) := by
    have hβ_eq : p.β = α_max_q + (criticalAlpha k - α_max_q) / 20 := rfl
    have hq : α_max_q < p.β := by rw [hβ_eq]; linarith
    exact_mod_cast hq
  have hp_cmax : p.c_max = c_max_q := rfl
  have hp_rsep : p.r_sep = r_sep_q := rfl
  refine ⟨p, hp_k, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hp_α]
    exact le_trans hα_min_q_lt.le (hα_min_le i)
  · intro i
    exact lt_of_le_of_lt (hα_le_max i) (lt_trans hα_max_q_gt hp_β_gt)
  · intro i
    rw [hp_cmax]
    exact le_trans (hc_le_max i) hc_max_q_gt.le
  · rw [hp_rsep]
    exact hr_sep_q_lt.le

/-- Direct verification that the canonical `k = 8` parameter bundle matches `canonicalK8Config`. -/
lemma canonicalK8_matches_canonicalK8Config :
    (∀ i : Fin canonicalK8.k, (canonicalK8.α : ℝ) ≤ canonicalK8Config.α i) ∧
    (∀ i : Fin canonicalK8.k, canonicalK8Config.α i < (canonicalK8.β : ℝ)) ∧
    (∀ i : Fin canonicalK8.k, canonicalK8Config.c i ≤ (canonicalK8.c_max : ℝ)) ∧
    (canonicalK8.r_sep : ℝ) ≤ canonicalK8Config.r_sep := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · simp [canonicalK8, canonicalK8Config]
  · simp [canonicalK8, canonicalK8Config]; norm_num
  · simp [canonicalK8, canonicalK8Config]
  · simp [canonicalK8, canonicalK8Config]

end ParameterMatching

/-! ## Section 2: Smooth Dyadic Partition of Unity `dyadicBump` and Even Cutoff `evenCutoffPsi` -/

section SmoothCutoffs

/-- Base `ContDiffBump` centered at `9 / 4` with `rIn = 3 / 4` (`[3/2, 3]`) and
`rOut = 1` (`(5/4, 13/4)`). -/
noncomputable def dyadicBaseBump : ContDiffBump (9 / 4 : ℝ) where
  rIn := 3 / 4
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Base smooth dyadic bump `φ₀ : ℝ → ℝ`. -/
noncomputable def dyadicBasePhi (t : ℝ) : ℝ :=
  dyadicBaseBump t

lemma dyadicBasePhi_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadicBasePhi :=
  dyadicBaseBump.contDiff (n := (⊤ : ℕ∞))

lemma dyadicBasePhi_nonneg (t : ℝ) : 0 ≤ dyadicBasePhi t :=
  dyadicBaseBump.nonneg

lemma dyadicBasePhi_le_one (t : ℝ) : dyadicBasePhi t ≤ 1 :=
  dyadicBaseBump.le_one

lemma dyadicBasePhi_support_eq :
    Function.support dyadicBasePhi = Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ) := by
  ext t
  change t ∈ Function.support dyadicBaseBump ↔ t ∈ Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ)
  rw [dyadicBaseBump.support_eq, Metric.mem_ball, Real.dist_eq]
  dsimp only [dyadicBaseBump]
  rw [abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma dyadicBasePhi_eq_one_of_mem {t : ℝ} (ht : t ∈ Set.Icc (3 / 2 : ℝ) 3) :
    dyadicBasePhi t = 1 := by
  apply dyadicBaseBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  dsimp only [dyadicBaseBump]
  rw [abs_le]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma dyadicBasePhi_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ)) :
    dyadicBasePhi t = 0 := by
  by_contra hne
  exact ht (dyadicBasePhi_support_eq ▸ Function.mem_support.mpr hne)

/-- Local dyadic denominator `S(t) = ∑_{m=-2}^2 φ₀(t / 2^m)`. -/
noncomputable def dyadicDenom (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (-2 : ℤ) 2, dyadicBasePhi (t / (2 : ℝ) ^ m)

lemma dyadicDenom_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadicDenom := by
  unfold dyadicDenom
  refine ContDiff.sum fun m _ => ?_
  exact dyadicBasePhi_contDiff.comp (contDiff_id.div_const _)

lemma dyadicDenom_nonneg (t : ℝ) : 0 ≤ dyadicDenom t :=
  Finset.sum_nonneg fun _ _ => dyadicBasePhi_nonneg _

/-- Every positive real `x > 0` admits an integer `k : ℤ` with `x / 2^k ∈ [3/2, 3]`. -/
lemma exists_zpow_mem_Icc_three_halves_three {x : ℝ} (hx : 0 < x) :
    ∃ k : ℤ, x / (2 : ℝ) ^ k ∈ Set.Icc (3 / 2 : ℝ) 3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k : ℤ := ⌊Real.log (2 * x / 3) / Real.log 2⌋
  have hk_le : (k : ℝ) ≤ Real.log (2 * x / 3) / Real.log 2 := Int.floor_le _
  have hk_lt : Real.log (2 * x / 3) / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h2k_eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have h2k_le : (2 : ℝ) ^ k ≤ 2 * x / 3 := by
    rw [h2k_eq, ← Real.exp_log (by positivity : 0 < 2 * x / 3)]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hk_le)
  have h2k_gt : 2 * x / 3 < 2 * (2 : ℝ) ^ k := by
    have h2k1 : 2 * (2 : ℝ) ^ k = Real.exp (((k : ℝ) + 1) * Real.log 2) := by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← h2k_eq, mul_comm]
    rw [h2k1, ← Real.exp_log (by positivity : 0 < 2 * x / 3)]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hk_lt)
  refine ⟨k, ?_, ?_⟩
  · rw [le_div_iff₀ h2k_pos]; linarith
  · rw [div_le_iff₀ h2k_pos]; linarith

lemma dyadicDenom_ge_one {t : ℝ} (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 4) : 1 ≤ dyadicDenom t := by
  have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
  obtain ⟨m, hm⟩ := exists_zpow_mem_Icc_three_halves_three ht_pos
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos (by norm_num) m
  have hm_lo_real : (1 / 8 : ℝ) < (2 : ℝ) ^ m := by
    have h1 : t ≤ 3 * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hm.2
    linarith [ht.1]
  have hm_hi_real : (2 : ℝ) ^ m < 4 := by
    have h1 : (3 / 2 : ℝ) * (2 : ℝ) ^ m ≤ t := (le_div_iff₀ h2m_pos).mp hm.1
    linarith [ht.2]
  have hm_ge : (-2 : ℤ) ≤ m := by
    by_contra hlt
    have hm_le : m ≤ (-3 : ℤ) := by omega
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hm_le
    norm_num at hpow
    linarith
  have hm_le : m ≤ 2 := by
    by_contra hgt
    have hm_ge2 : (2 : ℤ) ≤ m := by omega
    have hpow : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) hm_ge2
    norm_num at hpow
    linarith
  have hm_mem : m ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩
  unfold dyadicDenom
  calc (1 : ℝ) = dyadicBasePhi (t / (2 : ℝ) ^ m) := (dyadicBasePhi_eq_one_of_mem hm).symm
    _ ≤ ∑ n ∈ Finset.Icc (-2 : ℤ) 2, dyadicBasePhi (t / (2 : ℝ) ^ n) :=
        Finset.single_le_sum (f := fun n : ℤ => dyadicBasePhi (t / (2 : ℝ) ^ n))
          (fun _ _ => dyadicBasePhi_nonneg _) hm_mem

/-- Smooth dyadic partition-of-unity bump `η_bump : ℝ → ℝ` supported in `(5/4, 13/4) ⊆ [1, 4]`. -/
noncomputable def dyadicBump (t : ℝ) : ℝ :=
  dyadicBasePhi t / dyadicDenom t

lemma dyadicBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadicBump := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ Set.Ioo (1 / 2 : ℝ) 4
  · have hne : dyadicDenom t ≠ 0 := by linarith [dyadicDenom_ge_one ht]
    exact dyadicBasePhi_contDiff.contDiffAt.div dyadicDenom_contDiff.contDiffAt hne
  · have hopen : IsOpen (Set.Iio (1 : ℝ) ∪ Set.Ioi (7 / 2 : ℝ)) := isOpen_Iio.union isOpen_Ioi
    have ht_mem : t ∈ Set.Iio (1 : ℝ) ∪ Set.Ioi (7 / 2 : ℝ) := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      rcases ht with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hev : dyadicBump =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ht_mem] with x hx
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi] at hx
      have hx_not : x ∉ Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ) := by
        rintro ⟨h1, h2⟩
        rcases hx with h | h <;> linarith
      simp [dyadicBump, dyadicBasePhi_eq_zero_of_not_mem hx_not]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma dyadicBump_support_subset : Function.support dyadicBump ⊆ Set.Icc (1 : ℝ) 4 := by
  intro t ht
  have hphi : dyadicBasePhi t ≠ 0 := by
    intro h0
    exact ht (by simp [dyadicBump, h0])
  have hmem : t ∈ Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ) :=
    dyadicBasePhi_support_eq ▸ Function.mem_support.mpr hphi
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

lemma dyadicBump_range (t : ℝ) : 0 ≤ dyadicBump t ∧ dyadicBump t ≤ 1 := by
  refine ⟨div_nonneg (dyadicBasePhi_nonneg t) (dyadicDenom_nonneg t), ?_⟩
  by_cases hphi : dyadicBasePhi t = 0
  · simp [dyadicBump, hphi]
  · have hmem : t ∈ Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ) :=
      dyadicBasePhi_support_eq ▸ Function.mem_support.mpr hphi
    have hden_pos : 0 < dyadicDenom t := by
      have ht_mem : t ∈ Set.Ioo (1 / 2 : ℝ) 4 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [dyadicDenom_ge_one ht_mem]
    rw [dyadicBump, div_le_one hden_pos]
    unfold dyadicDenom
    have h0 : (0 : ℤ) ∈ Finset.Icc (-2 : ℤ) 2 := by decide
    have hsingle := Finset.single_le_sum (f := fun m : ℤ => dyadicBasePhi (t / (2 : ℝ) ^ m))
      (fun _ _ => dyadicBasePhi_nonneg _) h0
    simpa using hsingle

/-- Exact dyadic partition of unity: for every `x > 0` and every `J_Y : Finset ℤ` covering
`{j : ℤ | 1 ≤ x / 2^j ≤ 4}`, `∑ j ∈ J_Y, dyadicBump (x / 2^j) = 1`. -/
theorem dyadicBump_partition_of_unity {x : ℝ} (hx : 0 < x) {J_Y : Finset ℤ}
    (hcov : ∀ j : ℤ, (1 : ℝ) ≤ x / (2 : ℝ) ^ j → x / (2 : ℝ) ^ j ≤ 4 → j ∈ J_Y) :
    ∑ j ∈ J_Y, dyadicBump (x / (2 : ℝ) ^ j) = 1 := by
  set S_tot : ℝ := ∑ k ∈ J_Y, dyadicBasePhi (x / (2 : ℝ) ^ k)
  have hS_pos : 0 < S_tot := by
    obtain ⟨k₀, hk₀⟩ := exists_zpow_mem_Icc_three_halves_three hx
    have hk₀_mem : k₀ ∈ J_Y := hcov k₀ (by linarith [hk₀.1]) (by linarith [hk₀.2])
    have h1 : (1 : ℝ) ≤ S_tot := by
      calc (1 : ℝ) = dyadicBasePhi (x / (2 : ℝ) ^ k₀) := (dyadicBasePhi_eq_one_of_mem hk₀).symm
        _ ≤ ∑ k ∈ J_Y, dyadicBasePhi (x / (2 : ℝ) ^ k) :=
            Finset.single_le_sum (f := fun k : ℤ => dyadicBasePhi (x / (2 : ℝ) ^ k))
              (fun _ _ => dyadicBasePhi_nonneg _) hk₀_mem
    linarith
  have hterm : ∀ j ∈ J_Y, dyadicBump (x / (2 : ℝ) ^ j) = dyadicBasePhi (x / (2 : ℝ) ^ j) / S_tot := by
    intro j _
    by_cases hphi : dyadicBasePhi (x / (2 : ℝ) ^ j) = 0
    · simp [dyadicBump, hphi]
    · have hj_mem : x / (2 : ℝ) ^ j ∈ Set.Ioo (5 / 4 : ℝ) (13 / 4 : ℝ) :=
        dyadicBasePhi_support_eq ▸ Function.mem_support.mpr hphi
      have hden_eq : dyadicDenom (x / (2 : ℝ) ^ j) = S_tot := by
        unfold dyadicDenom
        have hshift :
            ∑ m ∈ Finset.Icc (-2 : ℤ) 2, dyadicBasePhi (x / (2 : ℝ) ^ j / (2 : ℝ) ^ m) =
            ∑ k ∈ Finset.Icc (j - 2) (j + 2), dyadicBasePhi (x / (2 : ℝ) ^ k) := by
          refine Finset.sum_bij (fun m _ => j + m) ?_ ?_ ?_ ?_
          · intro m hm
            rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro m₁ _ m₂ _ h; omega
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
            exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m _
            rw [div_div, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [hshift]
        refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
        · intro k _ hk_not
          apply dyadicBasePhi_eq_zero_of_not_mem
          intro hk_Ioo
          exact hk_not (hcov k (by linarith [hk_Ioo.1]) (by linarith [hk_Ioo.2]))
        · intro k _ hk_not
          apply dyadicBasePhi_eq_zero_of_not_mem
          intro hk_Ioo
          apply hk_not
          rw [Finset.mem_Icc]
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
          have hratio : (2 : ℝ) ^ (k - j) = (x / (2 : ℝ) ^ j) / (x / (2 : ℝ) ^ k) := by
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
            field_simp [hx.ne', h2j_pos.ne', h2k_pos.ne']
          have hlo : (1 / 4 : ℝ) < (2 : ℝ) ^ (k - j) := by
            rw [hratio, lt_div_iff₀ (lt_trans (by norm_num) hk_Ioo.1)]
            linarith [hj_mem.1, hk_Ioo.2]
          have hhi : (2 : ℝ) ^ (k - j) < 4 := by
            rw [hratio, div_lt_iff₀ (lt_trans (by norm_num) hk_Ioo.1)]
            linarith [hj_mem.2, hk_Ioo.1]
          have hge : (-2 : ℤ) ≤ k - j := by
            by_contra hlt
            have hle : k - j ≤ (-2 : ℤ) := by omega
            have hpow : (2 : ℝ) ^ (k - j) ≤ (2 : ℝ) ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
            norm_num at hpow
            linarith
          have hle : k - j ≤ 2 := by
            by_contra hgt
            have hge2 : (2 : ℤ) ≤ k - j := by omega
            have hpow : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ (k - j) := zpow_le_zpow_right₀ (by norm_num) hge2
            norm_num at hpow
            linarith
          omega
      unfold dyadicBump
      rw [hden_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hS_pos.ne']

/-- Base `ContDiffBump` centered at `0` with `rIn = 4` and `rOut = 6`. -/
noncomputable def cutoffBaseBump : ContDiffBump (0 : ℝ) where
  rIn := 4
  rOut := 6
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth even cutoff `ψ₁ : ℝ → ℝ` equal to `1` on `[-4, 4]` and supported in `[-6, 6]`. -/
noncomputable def evenCutoffPsi (x : ℝ) : ℝ :=
  (cutoffBaseBump x + cutoffBaseBump (-x)) / 2

lemma evenCutoffPsi_contDiff : ContDiff ℝ (⊤ : ℕ∞) evenCutoffPsi :=
  ((cutoffBaseBump.contDiff (n := (⊤ : ℕ∞))).add
    ((cutoffBaseBump.contDiff (n := (⊤ : ℕ∞))).comp contDiff_neg)).div_const 2

lemma evenCutoffPsi_even (x : ℝ) : evenCutoffPsi (-x) = evenCutoffPsi x := by
  unfold evenCutoffPsi
  rw [neg_neg, add_comm]

lemma evenCutoffPsi_range (x : ℝ) : 0 ≤ evenCutoffPsi x ∧ evenCutoffPsi x ≤ 1 := by
  unfold evenCutoffPsi
  have h1 := cutoffBaseBump.nonneg (x := x)
  have h2 := cutoffBaseBump.nonneg (x := -x)
  have h3 := cutoffBaseBump.le_one (x := x)
  have h4 := cutoffBaseBump.le_one (x := -x)
  exact ⟨by linarith, by linarith⟩

lemma evenCutoffPsi_eq_one_on {x : ℝ} (hx : x ∈ Set.Icc (-4 : ℝ) 4) :
    evenCutoffPsi x = 1 := by
  have hpos : cutoffBaseBump x = 1 := by
    apply cutoffBaseBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact hx
  have hneg : cutoffBaseBump (-x) = 1 := by
    apply cutoffBaseBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_le]
    exact hx
  unfold evenCutoffPsi
  rw [hpos, hneg]
  norm_num

lemma evenCutoffPsi_support_subset : Function.support evenCutoffPsi ⊆ Set.Icc (-6 : ℝ) 6 := by
  intro x hx
  have hball : ∀ y : ℝ, cutoffBaseBump y ≠ 0 → |y| < 6 := fun y hy => by
    have hmem : y ∈ Function.support cutoffBaseBump := Function.mem_support.mpr hy
    rw [cutoffBaseBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    exact hmem
  by_contra hnot
  have hgt : 6 < |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hx0 : cutoffBaseBump x = 0 := by
    by_contra hne; linarith [hball x hne]
  have hnx0 : cutoffBaseBump (-x) = 0 := by
    by_contra hne; have := hball (-x) hne; rw [abs_neg] at this; linarith
  exact hx (by simp [evenCutoffPsi, hx0, hnx0])

lemma evenCutoffPsi_eq_zero_of_abs_gt {x : ℝ} (hx : 6 < |x|) : evenCutoffPsi x = 0 := by
  by_contra hne
  have hmem := evenCutoffPsi_support_subset (Function.mem_support.mpr hne)
  have hle : |x| ≤ 6 := abs_le.mpr hmem
  linarith

end SmoothCutoffs

/-! ## Section 3: Type II Bilinear Bound — Eq. `(5.8)` (`typeII_T3_bound`) -/

section TypeIIBound

/-! ### Step 3.1: Elementary Helpers (Möbius, `roughInd`, `cpow`, Mellin continuity & `L¹` bound) -/

private lemma abs_moebius_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma roughInd_nonneg (z n : ℕ) : 0 ≤ roughInd z n := by
  unfold roughInd; split_ifs <;> norm_num

private lemma roughInd_le_one (z n : ℕ) : roughInd z n ≤ 1 := by
  unfold roughInd; split_ifs <;> norm_num

private lemma norm_natCast_cpow_neg_I_mul {n : ℕ} (hn : 0 < n) (v : ℝ) :
    ‖(n : ℂ) ^ (-Complex.I * (v : ℂ))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hnR]
  have hre : (-Complex.I * (v : ℂ)).re = 0 := by simp
  rw [hre, Real.rpow_zero]

private lemma norm_natCast_cpow_I_mul {n : ℕ} (hn : 0 < n) (v : ℝ) :
    ‖(n : ℂ) ^ (Complex.I * (v : ℂ))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hnR]
  have hre : (Complex.I * (v : ℂ)).re = 0 := by simp
  rw [hre, Real.rpow_zero]

private lemma cpow_div_mul_split {d r N : ℕ} (hd : 0 < d) (hr : 0 < r) (hN : 0 < N) (v : ℝ) :
    ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ)) =
      (N : ℂ) ^ (Complex.I * (v : ℂ)) *
        ((d : ℂ) ^ (-Complex.I * (v : ℂ)) * (r : ℂ) ^ (-Complex.I * (v : ℂ))) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpos : (0 : ℝ) < ((d * r : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hcpow_pos : ∀ {x : ℝ}, 0 < x → ∀ s : ℂ, (x : ℂ) ^ s = Complex.exp ((Real.log x : ℂ) * s) :=
    fun {x} hx s => by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
  rw [hcpow_pos hpos,
    show (N : ℂ) = ((N : ℝ) : ℂ) by simp, hcpow_pos hNR,
    show (d : ℂ) = ((d : ℝ) : ℂ) by simp, hcpow_pos hdR,
    show (r : ℂ) = ((r : ℝ) : ℂ) by simp, hcpow_pos hrR,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Nat.cast_mul, Real.log_div (mul_pos hdR hrR).ne' hNR.ne', Real.log_mul hdR.ne' hrR.ne']
  push_cast
  ring

private lemma continuous_mellinHat {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Set.Icc a b) :
    Continuous (mellinHat w) := by
  let g : ℝ → ℂ := fun u => (w (Real.exp u) : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (hw.continuous.comp Real.continuous_exp)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := Real.log a) (b := Real.log b)) ?_
    intro u hu
    simp only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hu
    have hmem := hsupp hu
    exact ⟨by rw [← Real.log_exp u]; exact Real.log_le_log ha hmem.1,
      by rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hmem.2⟩
  have hFg_cont : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hg_cont.integrable_of_hasCompactSupport hg_supp)
  have heq : mellinHat w = fun v => 𝓕 g (-v / (2 * Real.pi)) :=
    funext (mellinHat_eq_fourier ha hab.le hsupp)
  rw [heq]
  exact hFg_cont.comp (continuous_id.neg.div_const _)

private lemma integral_inv_one_add_abs_sq_le {V : ℝ} (hV : 0 ≤ V) :
    ∫ v in (-V)..V, (1 : ℝ) / (1 + |v|) ^ 2 ≤ 2 := by
  have hcont : Continuous (fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2) :=
    continuous_const.div ((continuous_const.add continuous_abs).pow 2) fun v => by positivity
  have hsplit : (∫ v in (-V)..(0 : ℝ), (1 : ℝ) / (1 + |v|) ^ 2) +
      (∫ v in (0 : ℝ)..V, (1 : ℝ) / (1 + |v|) ^ 2) =
      ∫ v in (-V)..V, (1 : ℝ) / (1 + |v|) ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-V) 0) (hcont.intervalIntegrable 0 V)
  rw [← hsplit]
  have hpos_int : ∫ v in (0 : ℝ)..V, (1 : ℝ) / (1 + |v|) ^ 2 ≤ 1 := by
    have hcongr : ∫ v in (0 : ℝ)..V, (1 : ℝ) / (1 + |v|) ^ 2 =
        ∫ v in (0 : ℝ)..V, (1 : ℝ) / (1 + v) ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hV] at hv
      rw [abs_of_nonneg hv.1]
    rw [hcongr]
    have hftc : ∫ v in (0 : ℝ)..V, (1 : ℝ) / (1 + v) ^ 2 = -(1 + V)⁻¹ - (-(1 + 0)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v : ℝ => -(1 + v)⁻¹)
        (fun v hv => ?_) ?_
      · rw [Set.uIcc_of_le hV] at hv
        have hv1 : 1 + v ≠ 0 := by linarith [hv.1]
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 v := (hasDerivAt_id v).const_add 1
        refine (h1.inv hv1).neg.congr_deriv ?_
        field_simp [hv1]
      · refine ContinuousOn.intervalIntegrable_of_Icc hV fun v hv => ?_
        exact (continuousAt_const.div (((continuous_const.add continuous_id).pow 2).continuousAt)
          (pow_ne_zero 2 (show (1 : ℝ) + v ≠ 0 by linarith [hv.1]))).continuousWithinAt
    rw [hftc]
    have hnn : 0 ≤ (1 + V)⁻¹ := inv_nonneg.mpr (by linarith)
    norm_num
    linarith
  have hneg_eq : ∫ v in (-V)..(0 : ℝ), (1 : ℝ) / (1 + |v|) ^ 2 =
      ∫ v in (0 : ℝ)..V, (1 : ℝ) / (1 + |v|) ^ 2 := by
    have h := intervalIntegral.integral_comp_neg (f := fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2)
      (a := -V) (b := 0)
    simpa [abs_neg] using h
  linarith

private lemma G_k_le_one_of_interior {k : ℕ} {cfg : WindowConfig k} {N v : ℕ} {c : ℝ}
    (hsep : cfg.WindowsSeparated N)
    (hscale : (cfg.activeScaleUpper N) ^ 2 < c * (N : ℝ))
    (hv : c * (N : ℝ) ≤ (v : ℝ)) :
    (G_k cfg N v : ℝ) ≤ 1 := by
  have hscale_all : ∀ i : Fin k,
      Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N < (v : ℝ) := by
    intro i
    have hsingle : Real.exp (cfg.c i * cfg.lam N i) ≤ cfg.activeScaleUpper N := by
      unfold WindowConfig.activeScaleUpper
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr
        (Finset.single_le_sum (fun j _ => mul_nonneg (by linarith [cfg.hc j]) (hsep.1 j).le)
          (Finset.mem_univ i))
    have hS_pos : 0 < cfg.activeScaleUpper N := by
      unfold WindowConfig.activeScaleUpper
      exact Finset.prod_pos fun _ _ => Real.exp_pos _
    calc Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N
        ≤ cfg.activeScaleUpper N * cfg.activeScaleUpper N :=
          mul_le_mul_of_nonneg_right hsingle hS_pos.le
      _ = (cfg.activeScaleUpper N) ^ 2 := (sq _).symm
      _ < c * (N : ℝ) := hscale
      _ ≤ (v : ℝ) := hv
  rw [G_k_eq_indicator hsep hscale_all]
  split_ifs <;> norm_num

/-! ### Step 3.2: Double-Sum Form of `T3_sum`, Coprimality Stripping, and Character Expansion -/

/-- Exact double-sum representation of `T3_sum` over `(d, r) ∈ Ioc U (N / U) × Ioc U (N / U)`. -/
private lemma T3_sum_eq_double_sum {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ}
    (hU : 1 ≤ U) (w : ℝ → ℝ) :
    T3_sum cfg N q₁ a₀ z U U w =
      ∑ d ∈ Finset.Ioc U (N / U),
        ∑ r ∈ Finset.Ioc U (N / U),
          if d * r < N ∧ d * r ≡ a₀ [MOD q₁] then
            w (((d * r : ℕ) : ℝ) / (N : ℝ)) *
              (((μ d : ℤ) : ℝ) * roughInd z d) *
              (vaughanCV U r * roughInd z r) *
              (G_k cfg N (N - d * r) : ℝ)
          else 0 := by
  let S_n := (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁])
  let P_dr := (Finset.Ioc U (N / U) ×ˢ Finset.Ioc U (N / U)).filter
    (fun dr => dr.1 * dr.2 < N ∧ dr.1 * dr.2 ≡ a₀ [MOD q₁])
  have hRHS :
      (∑ d ∈ Finset.Ioc U (N / U), ∑ r ∈ Finset.Ioc U (N / U),
        if d * r < N ∧ d * r ≡ a₀ [MOD q₁] then
          w (((d * r : ℕ) : ℝ) / (N : ℝ)) * (((μ d : ℤ) : ℝ) * roughInd z d) *
            (vaughanCV U r * roughInd z r) * (G_k cfg N (N - d * r) : ℝ)
        else 0) =
      ∑ dr ∈ P_dr,
        w (((dr.1 * dr.2 : ℕ) : ℝ) / (N : ℝ)) * (((μ dr.1 : ℤ) : ℝ) * roughInd z dr.1) *
          (vaughanCV U dr.2 * roughInd z dr.2) * (G_k cfg N (N - dr.1 * dr.2) : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hRHS]
  have hmaps : ∀ dr ∈ P_dr, dr.1 * dr.2 ∈ S_n := fun dr hdr => by
    have ⟨_, hlt, hmod⟩ := Finset.mem_filter.mp hdr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmod⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold T3_sum vaughanT3
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_lt : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  have hn_mod : n ≡ a₀ [MOD q₁] := (Finset.mem_filter.mp hn).2
  rw [Finset.mul_sum, Finset.sum_mul]
  -- Drop divisors `d ∣ n` with `n / d ≤ U` since `vaughanCV U (n / d) = 0`.
  have hdrop :
      ∑ d ∈ n.divisors.filter (fun d => U < d),
        w ((n : ℝ) / (N : ℝ)) *
          (((μ d : ℤ) : ℝ) * roughInd z d * vaughanCV U (n / d) * roughInd z (n / d)) *
          (G_k cfg N (N - n) : ℝ) =
      ∑ d ∈ n.divisors.filter (fun d => U < d ∧ U < n / d),
        w ((n : ℝ) / (N : ℝ)) *
          (((μ d : ℤ) : ℝ) * roughInd z d * vaughanCV U (n / d) * roughInd z (n / d)) *
          (G_k cfg N (N - n) : ℝ) := by
    have hsub : n.divisors.filter (fun d => U < d ∧ U < n / d) =
        (n.divisors.filter (fun d => U < d)).filter (fun d => U < n / d) := by
      ext d; simp only [Finset.mem_filter]; tauto
    rw [hsub]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · rfl
    · rw [vaughanCV_eq_zero_of_le (not_lt.mp h)]; ring
  rw [hdrop]
  refine Finset.sum_bij (fun d _ => (d, n / d)) ?_ ?_ ?_ ?_
  · intro d hd
    have ⟨hd_div, hdU, hndU⟩ := Finset.mem_filter.mp hd
    have ⟨hd_dvd, hn0⟩ := Nat.mem_divisors.mp hd_div
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hd_le : d ≤ N / U := (Nat.le_div_iff_mul_le hU).mpr (by
      calc d * U ≤ d * (n / d) := Nat.mul_le_mul_left d (le_of_lt hndU)
        _ = n := hmul
        _ ≤ N := hn_lt.le)
    have hnd_le : n / d ≤ N / U := (Nat.le_div_iff_mul_le hU).mpr (by
      calc (n / d) * U ≤ (n / d) * d := Nat.mul_le_mul_left (n / d) (le_of_lt hdU)
        _ = n := by rw [mul_comm, hmul]
        _ ≤ N := hn_lt.le)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hdU, hd_le⟩, Finset.mem_Ioc.mpr ⟨hndU, hnd_le⟩⟩,
      hmul.symm ▸ hn_lt, hmul.symm ▸ hn_mod⟩, hmul⟩
  · intro d₁ _ d₂ _ heq; exact congrArg Prod.fst heq
  · intro ⟨d, r⟩ hdr
    rcases Finset.mem_filter.mp hdr with ⟨hP, hmul⟩
    rcases Finset.mem_filter.mp hP with ⟨hprod, _, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hdI, hrI⟩
    have hdU : U < d := (Finset.mem_Ioc.mp hdI).1
    have hrU : U < r := (Finset.mem_Ioc.mp hrI).1
    have hd_pos : 0 < d := by omega
    have hr_pos : 0 < r := by omega
    have hn0 : n ≠ 0 := by rw [← hmul]; exact (Nat.mul_pos hd_pos hr_pos).ne'
    have hdiv : n / d = r := by rw [← hmul, Nat.mul_div_cancel_left r hd_pos]
    refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨r, hmul.symm⟩, hn0⟩, hdU, hdiv.symm ▸ hrU⟩, ?_⟩
    exact Prod.ext rfl hdiv
  · intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    rw [Nat.mul_div_cancel' hd_dvd]
    ring

/-- Coprime-to-`N` restriction of `T3_sum` as a real double sum. -/
private noncomputable def T3_cop {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Ioc U (N / U)).filter (fun d => Nat.Coprime d N),
    ∑ r ∈ (Finset.Ioc U (N / U)).filter (fun r => Nat.Coprime r N),
      if d * r < N ∧ d * r ≡ a₀ [MOD q₁] then
        w (((d * r : ℕ) : ℝ) / (N : ℝ)) *
          (((μ d : ℤ) : ℝ) * roughInd z d) *
          (vaughanCV U r * roughInd z r) *
          (G_k cfg N (N - d * r) : ℝ)
      else 0

/-- Stripping `¬ Nat.Coprime (d * r) N` from `T3_sum` costs at most `8 * N * (log N)^3 / z`. -/
private lemma T3_coprime_strip_bound {k : ℕ} {cfg : WindowConfig k} {N q₁ a₀ z U : ℕ}
    {η : ℝ} {w : ℝ → ℝ}
    (hN4 : 4 ≤ N) (hU : 1 ≤ U) (hz : 1 ≤ z)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1)
    (hsep : cfg.WindowsSeparated N)
    (hscale : (cfg.activeScaleUpper N) ^ 2 < (η / 2) * (N : ℝ)) :
    |T3_sum cfg N q₁ a₀ z U U w - T3_cop cfg N q₁ a₀ z U w| ≤
      8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 / (z : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : Real.exp 1 ≤ (N : ℝ) := by
      have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  let f : ℕ × ℕ → ℝ := fun dr =>
    if dr.1 * dr.2 < N ∧ dr.1 * dr.2 ≡ a₀ [MOD q₁] then
      w (((dr.1 * dr.2 : ℕ) : ℝ) / (N : ℝ)) *
        (((μ dr.1 : ℤ) : ℝ) * roughInd z dr.1) *
        (vaughanCV U dr.2 * roughInd z dr.2) *
        (G_k cfg N (N - dr.1 * dr.2) : ℝ)
    else 0
  let B := Finset.Ioc U (N / U) ×ˢ Finset.Ioc U (N / U)
  have hdiff_eq : T3_sum cfg N q₁ a₀ z U U w - T3_cop cfg N q₁ a₀ z U w =
      ∑ dr ∈ B.filter (fun dr => ¬ Nat.Coprime (dr.1 * dr.2) N), f dr := by
    rw [T3_sum_eq_double_sum cfg hU w]
    unfold T3_cop
    have h1 : (∑ d ∈ Finset.Ioc U (N / U), ∑ r ∈ Finset.Ioc U (N / U), f (d, r)) = ∑ dr ∈ B, f dr :=
      (Finset.sum_product (s := Finset.Ioc U (N / U)) (t := Finset.Ioc U (N / U)) f).symm
    have h2 :
        (∑ d ∈ (Finset.Ioc U (N / U)).filter (fun d => Nat.Coprime d N),
          ∑ r ∈ (Finset.Ioc U (N / U)).filter (fun r => Nat.Coprime r N), f (d, r)) =
        ∑ dr ∈ B.filter (fun dr => Nat.Coprime (dr.1 * dr.2) N), f dr := by
      rw [← Finset.sum_product]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨d, r⟩
      simp only [B, Finset.mem_product, Finset.mem_filter, Nat.coprime_mul_iff_left]
      tauto
    change (∑ d ∈ Finset.Ioc U (N / U), ∑ r ∈ Finset.Ioc U (N / U), f (d, r)) - _ = _
    rw [h1, h2]
    have hsplit := Finset.sum_filter_add_sum_filter_not B (fun dr => Nat.Coprime (dr.1 * dr.2) N) f
    linarith
  rw [hdiff_eq]
  -- Any nonzero term in `B.filter (¬ Coprime (dr.1 * dr.2) N)` has `isRough z (dr.1 * dr.2)`,
  -- hence a prime `q ∈ N.primeFactors.filter (z < ·)` dividing `dr.1` or `dr.2`.
  let P_big := N.primeFactors.filter (fun q => z < q)
  let S_left : ℕ → Finset (ℕ × ℕ) := fun q =>
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun dr => dr.1 * dr.2 < N ∧ q ∣ dr.1)
  let S_right : ℕ → Finset (ℕ × ℕ) := fun q =>
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun dr => dr.1 * dr.2 < N ∧ q ∣ dr.2)
  let E := B.filter (fun dr => ¬ Nat.Coprime (dr.1 * dr.2) N ∧ f dr ≠ 0)
  have hE_eq : ∑ dr ∈ B.filter (fun dr => ¬ Nat.Coprime (dr.1 * dr.2) N), f dr = ∑ dr ∈ E, f dr := by
    have hsub : E = (B.filter (fun dr => ¬ Nat.Coprime (dr.1 * dr.2) N)).filter (fun dr => f dr ≠ 0) := by
      ext dr; simp only [E, Finset.mem_filter]; tauto
    rw [hsub]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun dr _ => ?_
    by_cases h0 : f dr = 0 <;> simp [h0]
  have hE_cover : E ⊆ P_big.biUnion (fun q => S_left q ∪ S_right q) := by
    intro ⟨d, r⟩ hdr
    rcases Finset.mem_filter.mp hdr with ⟨hB, hncop, hfne⟩
    rcases Finset.mem_product.mp hB with ⟨hdI, hrI⟩
    have hd_pos : 1 ≤ d := by have := (Finset.mem_Ioc.mp hdI).1; omega
    have hr_pos : 1 ≤ r := by have := (Finset.mem_Ioc.mp hrI).1; omega
    have hcond : d * r < N ∧ d * r ≡ a₀ [MOD q₁] := by
      by_contra hnot; exact hfne (by simp [f, hnot])
    have hd_le : d ≤ N := le_trans (Nat.le_mul_of_pos_right d hr_pos) hcond.1.le
    have hr_le : r ≤ N := le_trans (Nat.le_mul_of_pos_left r hd_pos) hcond.1.le
    have hrough_d : isRough z d := by
      by_contra hnr
      exact hfne (by simp [f, roughInd, hnr])
    have hrough_r : isRough z r := by
      by_contra hnr
      exact hfne (by simp [f, roughInd, hnr])
    have hgcd_ne : Nat.gcd (d * r) N ≠ 1 := by rwa [Nat.coprime_iff_gcd_eq_one] at hncop
    let q := (Nat.gcd (d * r) N).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hgcd_ne
    have hq_dr : q ∣ d * r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hq_N : q ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hq_gt_z : z < q := (isRough_mul_iff.mpr ⟨hrough_d, hrough_r⟩).2 q hq_prime hq_dr
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hq_prime, hq_N, by omega⟩, hq_gt_z⟩, ?_⟩
    rcases hq_prime.dvd_mul.mp hq_dr with hqd | hqr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩⟩, hcond.1, hqd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩⟩, hcond.1, hqr⟩)
  have hf_le : ∀ dr ∈ E, |f dr| ≤ Real.log (N : ℝ) := by
    intro ⟨d, r⟩ hdr
    rcases Finset.mem_filter.mp hdr with ⟨hB, _, hfne⟩
    have hcond : d * r < N ∧ d * r ≡ a₀ [MOD q₁] := by
      by_contra hnot; exact hfne (by simp [f, hnot])
    have hw_ne : w (((d * r : ℕ) : ℝ) / (N : ℝ)) ≠ 0 := by
      intro h0
      exact hfne (by dsimp only [f]; rw [ite_eq_left hcond, h0]; ring)
    have hmem : ((d * r : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (η / 2) (1 - η / 2) :=
      hw_supp (Function.mem_support.mpr hw_ne)
    have hGk : (G_k cfg N (N - d * r) : ℝ) ≤ 1 := by
      rw [G_k_eq_indicator_of_mem_support hN1 hcond.1 hmem hsep hscale]
      split_ifs <;> norm_num
    have hd_pos : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hB).1).1; omega
    have hr_pos : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hB).2).1; omega
    have hr_le : r ≤ N := le_trans (Nat.le_mul_of_pos_left r hd_pos) hcond.1.le
    have hcv_le : vaughanCV U r ≤ Real.log (N : ℝ) :=
      (vaughanCV_le_log U r).trans (Real.log_le_log (by exact_mod_cast hr_pos) (by exact_mod_cast hr_le))
    dsimp only [f]
    rw [ite_eq_left hcond, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    rw [abs_of_nonneg (hw_range _).1, abs_of_nonneg (roughInd_nonneg z d),
      abs_of_nonneg (vaughanCV_nonneg U r), abs_of_nonneg (roughInd_nonneg z r),
      abs_of_nonneg (a := (G_k cfg N (N - d * r) : ℝ)) (Nat.cast_nonneg _)]
    have h1 : |((μ d : ℤ) : ℝ)| * roughInd z d ≤ 1 := by
      calc |((μ d : ℤ) : ℝ)| * roughInd z d ≤ 1 * 1 :=
            mul_le_mul (abs_moebius_le_one d) (roughInd_le_one z d) (roughInd_nonneg z d) zero_le_one
        _ = 1 := one_mul 1
    have h2 : vaughanCV U r * roughInd z r ≤ Real.log (N : ℝ) := by
      calc vaughanCV U r * roughInd z r ≤ Real.log (N : ℝ) * 1 :=
            mul_le_mul hcv_le (roughInd_le_one z r) (roughInd_nonneg z r) hL_pos.le
        _ = Real.log (N : ℝ) := mul_one _
    have h3 : w (((d * r : ℕ) : ℝ) / (N : ℝ)) * (|((μ d : ℤ) : ℝ)| * roughInd z d) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (hw_range _).2 h1
            (mul_nonneg (abs_nonneg _) (roughInd_nonneg z d)) zero_le_one
        _ = 1 := one_mul 1
    calc w (((d * r : ℕ) : ℝ) / (N : ℝ)) * (|((μ d : ℤ) : ℝ)| * roughInd z d) *
            (vaughanCV U r * roughInd z r) * (G_k cfg N (N - d * r) : ℝ)
        ≤ 1 * Real.log (N : ℝ) * 1 :=
          mul_le_mul
            (mul_le_mul h3 h2 (mul_nonneg (vaughanCV_nonneg U r) (roughInd_nonneg z r)) zero_le_one)
            hGk (Nat.cast_nonneg _) (mul_nonneg zero_le_one hL_pos.le)
      _ = Real.log (N : ℝ) := by ring
  have hSleft_card : ∀ q ∈ P_big, ((S_left q).card : ℝ) ≤ ((N : ℝ) / (z : ℝ)) * (2 * Real.log (N : ℝ)) := by
    intro q hq
    have hq_gt_z : z < q := (Finset.mem_filter.mp hq).2
    have hq_pos : 0 < q := by omega
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hmaps : ∀ dr ∈ S_left q, dr.1 / q ∈ Finset.Icc 1 N := fun dr hdr => by
      rcases Finset.mem_filter.mp hdr with ⟨hprod, hlt, hqd⟩
      have hd1 : 1 ≤ dr.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).1
      have hdN : dr.1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hqd) hq_pos, (Nat.div_le_self _ _).trans hdN⟩
    have hcard_eq := Finset.card_eq_sum_card_fiberwise hmaps
    have hfiber : ∀ m ∈ Finset.Icc 1 N,
        (((S_left q).filter (fun dr => dr.1 / q = m)).card : ℝ) ≤ (N : ℝ) / ((q : ℝ) * (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hqm_pos : 0 < q * m := Nat.mul_pos hq_pos hm1
      have hinj : Set.InjOn Prod.snd ((((S_left q).filter (fun dr => dr.1 / q = m)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro dr₁ h₁ dr₂ h₂ heq
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
        have hd1 : dr₁.1 = q * m := by
          rw [← h1.2, Nat.mul_div_cancel' (Finset.mem_filter.mp h1.1).2.2]
        have hd2 : dr₂.1 = q * m := by
          rw [← h2.2, Nat.mul_div_cancel' (Finset.mem_filter.mp h2.1).2.2]
        exact Prod.ext (hd1.trans hd2.symm) heq
      have hsub : ((S_left q).filter (fun dr => dr.1 / q = m)).image Prod.snd ⊆ Finset.Icc 1 (N / (q * m)) := by
        intro r hr
        obtain ⟨⟨d, r'⟩, hdr', rfl⟩ := Finset.mem_image.mp hr
        rcases Finset.mem_filter.mp hdr' with ⟨hS, hdiv⟩
        rcases Finset.mem_filter.mp hS with ⟨hprod, hlt, hqd⟩
        have hd_eq : d = q * m := by rw [← hdiv, Nat.mul_div_cancel' hqd]
        have hr1 : 1 ≤ r' := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
        refine Finset.mem_Icc.mpr ⟨hr1, (Nat.le_div_iff_mul_le hqm_pos).mpr ?_⟩
        rw [mul_comm, ← hd_eq]; exact hlt.le
      have hnat : ((S_left q).filter (fun dr => dr.1 / q = m)).card ≤ N / (q * m) := by
        calc _ = (((S_left q).filter (fun dr => dr.1 / q = m)).image Prod.snd).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (N / (q * m))).card := Finset.card_le_card hsub
          _ = N / (q * m) := by simp
      calc (((S_left q).filter (fun dr => dr.1 / q = m)).card : ℝ)
          ≤ ((N / (q * m) : ℕ) : ℝ) := by exact_mod_cast hnat
        _ ≤ (N : ℝ) / ((q * m : ℕ) : ℝ) := Nat.cast_div_le
        _ = (N : ℝ) / ((q : ℝ) * (m : ℝ)) := by push_cast; rfl
    calc ((S_left q).card : ℝ)
        = ∑ m ∈ Finset.Icc 1 N, (((S_left q).filter (fun dr => dr.1 / q = m)).card : ℝ) := by
            rw [hcard_eq]; push_cast; rfl
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (N : ℝ) / ((q : ℝ) * (m : ℝ)) := Finset.sum_le_sum hfiber
      _ = ((N : ℝ) / (q : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hN1) (by positivity)
      _ ≤ ((N : ℝ) / (z : ℝ)) * (2 * Real.log (N : ℝ)) := by
            have hqz : (z : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_gt_z.le
            exact mul_le_mul (div_le_div_of_nonneg_left hN_pos.le hz_pos hqz) (by linarith)
              (by linarith) (by positivity)
  have hSright_eq : ∀ q : ℕ, (S_right q).card = (S_left q).card := fun q => by
    refine Finset.card_bij (fun dr _ => (dr.2, dr.1)) ?_ ?_ ?_
    · intro ⟨d, r⟩ hdr
      simp only [S_right, S_left, Finset.mem_filter, Finset.mem_product] at hdr ⊢
      exact ⟨⟨hdr.1.2, hdr.1.1⟩, by rw [mul_comm]; exact hdr.2.1, hdr.2.2⟩
    · intro ⟨d₁, r₁⟩ _ ⟨d₂, r₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨d, r⟩ hdr
      simp only [S_right, S_left, Finset.mem_filter, Finset.mem_product] at hdr ⊢
      exact ⟨(r, d), ⟨⟨hdr.1.2, hdr.1.1⟩, by rw [mul_comm]; exact hdr.2.1, hdr.2.2⟩, rfl⟩
  have hE_card : (E.card : ℝ) ≤ 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (z : ℝ) := by
    have hnat : E.card ≤ ∑ q ∈ P_big, ((S_left q).card + (S_right q).card) := by
      calc E.card ≤ (P_big.biUnion (fun q => S_left q ∪ S_right q)).card := Finset.card_le_card hE_cover
        _ ≤ ∑ q ∈ P_big, (S_left q ∪ S_right q).card := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ P_big, ((S_left q).card + (S_right q).card) :=
            Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
    have hP_card : (P_big.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
      (by exact_mod_cast Finset.card_filter_le _ _ : (P_big.card : ℝ) ≤ (N.primeFactors.card : ℝ)).trans
        (primeFactors_card_le_two_mul_log hN1)
    calc (E.card : ℝ)
        ≤ ∑ q ∈ P_big, (((S_left q).card : ℝ) + ((S_right q).card : ℝ)) := by exact_mod_cast hnat
      _ ≤ ∑ _q ∈ P_big, (2 * (((N : ℝ) / (z : ℝ)) * (2 * Real.log (N : ℝ)))) :=
          Finset.sum_le_sum fun q hq => by rw [hSright_eq q]; linarith [hSleft_card q hq]
      _ = (P_big.card : ℝ) * (2 * (((N : ℝ) / (z : ℝ)) * (2 * Real.log (N : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log (N : ℝ)) * (2 * (((N : ℝ) / (z : ℝ)) * (2 * Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right hP_card (by positivity)
      _ = 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (z : ℝ) := by ring
  rw [hE_eq]
  calc |∑ dr ∈ E, f dr|
      ≤ ∑ dr ∈ E, |f dr| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dr ∈ E, Real.log (N : ℝ) := Finset.sum_le_sum hf_le
    _ = (E.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (z : ℝ)) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hE_card hL_pos.le
    _ = 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 / (z : ℝ) := by ring

/-- Character-twisted Type II sum `T3_char ξ` for `ξ : DirichletCharacter ℂ q₁`. -/
private noncomputable def T3_char {k : ℕ} (cfg : WindowConfig k) (N z U q₁ : ℕ) (w : ℝ → ℝ)
    (ξ : DirichletCharacter ℂ q₁) : ℂ :=
  ∑ d ∈ (Finset.Ioc U (N / U)).filter (fun d => Nat.Coprime d N),
    ∑ r ∈ (Finset.Ioc U (N / U)).filter (fun r => Nat.Coprime r N),
      if d * r < N then
        (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
          (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d) *
          ((vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r) *
          (G_k cfg N (N - d * r) : ℂ)
      else 0

/-- Exact Dirichlet character expansion of `T3_cop` modulo `q₁` for admissible `a₀`. -/
private lemma T3_cop_eq_char_sum {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ}
    [NeZero q₁] (hq₁ : 0 < q₁) (hcop_a₀ : Nat.Coprime a₀ q₁) (w : ℝ → ℝ) :
    (T3_cop cfg N q₁ a₀ z U w : ℂ) =
      (1 / (Nat.totient q₁ : ℂ)) *
        ∑ ξ : DirichletCharacter ℂ q₁, starRingEnd ℂ (ξ a₀) * T3_char cfg N z U q₁ w ξ := by
  have hphi_ne : (Nat.totient q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq₁).ne'
  have horth : ∀ m : ℕ,
      (if m ≡ a₀ [MOD q₁] then (1 : ℂ) else 0) =
        (1 / (Nat.totient q₁ : ℂ)) * ∑ ξ : DirichletCharacter ℂ q₁, starRingEnd ℂ (ξ a₀) * ξ m := by
    intro m
    have h1 := dirichletChar_orthogonality (Q := q₁) m a₀
    have hcomm : (∑ ξ : DirichletCharacter ℂ q₁, starRingEnd ℂ (ξ a₀) * ξ m) =
        ∑ ξ : DirichletCharacter ℂ q₁, ξ m * starRingEnd ℂ (ξ a₀) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, h1]
    have hiff : (Nat.Coprime m q₁ ∧ Nat.Coprime a₀ q₁ ∧ (m : ZMod q₁) = (a₀ : ZMod q₁)) ↔
        m ≡ a₀ [MOD q₁] := by
      rw [ZMod.natCast_eq_natCast_iff]
      constructor
      · exact fun h => h.2.2
      · intro hmod
        refine ⟨?_, hcop_a₀, hmod⟩
        have heqZ : (m : ZMod q₁) = (a₀ : ZMod q₁) := (ZMod.natCast_eq_natCast_iff m a₀ q₁).mpr hmod
        exact (ZMod.isUnit_iff_coprime m q₁).mp (heqZ ▸ (ZMod.isUnit_iff_coprime a₀ q₁).mpr hcop_a₀)
    simp only [hiff]
    split_ifs
    · field_simp [hphi_ne]
    · simp
  unfold T3_cop T3_char
  simp_rw [Complex.ofReal_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hlt : d * r < N
  · have hcast_xi : ∀ ξ : DirichletCharacter ℂ q₁, ξ ((d * r : ℕ) : ZMod q₁) = ξ d * ξ r := fun ξ => by
      rw [Nat.cast_mul, map_mul]
    have hR :
        (∑ ξ : DirichletCharacter ℂ q₁,
          1 / (Nat.totient q₁ : ℂ) * (starRingEnd ℂ (ξ a₀) *
            if d * r < N then
              (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
                (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d) *
                ((vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r) *
                (G_k cfg N (N - d * r) : ℂ)
            else 0)) =
        ((1 / (Nat.totient q₁ : ℂ)) * ∑ ξ : DirichletCharacter ℂ q₁, starRingEnd ℂ (ξ a₀) * ξ ((d * r : ℕ) : ZMod q₁)) *
          ((w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
            (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ)) *
            ((vaughanCV U r : ℂ) * (roughInd z r : ℂ)) *
            (G_k cfg N (N - d * r) : ℂ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [ite_eq_left hlt, hcast_xi ξ]
      ring
    rw [hR, ← horth (d * r)]
    by_cases hmod : d * r ≡ a₀ [MOD q₁]
    · simp only [hlt, hmod, and_self, ↓reduceIte, one_mul]
      push_cast; rfl
    · simp [hlt, hmod]
  · simp [hlt]

/-! ### Step 3.3: Fine-Box Decomposition with Ratio `1 + η / 10` -/

/-- Exact fine-box decomposition of `T3_char` into `O_η(log N)` pairwise disjoint interior boxes. -/
private lemma fine_box_decomposition {k : ℕ} (cfg : WindowConfig k) {N z U q₁ : ℕ}
    {η δ₁' : ℝ} {w : ℝ → ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hL1 : 1 ≤ Real.log (N : ℝ))
    (hU4 : 4 ≤ U) (hU_δ : (N : ℝ) ^ δ₁' + 1 ≤ (U : ℝ)) (hU_sq : U * U < N)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (ξ : DirichletCharacter ℂ q₁) :
    let ρ : ℝ := 1 + η / 10
    let C_box : ℝ :=
      (1 / Real.log ρ + 1) * ((⌊Real.log (2 * ρ ^ 2 / η) / Real.log ρ⌋₊ : ℝ) + 1)
    ∃ (Boxes : Finset (ℕ × ℕ)) (boxM boxM' : ℕ → ℕ),
      (Boxes.card : ℝ) ≤ C_box * Real.log (N : ℝ) ∧
      (∀ b ∈ Boxes,
        (N : ℝ) ^ δ₁' ≤ (boxM b.1 : ℝ) ∧ boxM b.1 ≤ boxM' b.1 ∧ boxM' b.1 ≤ 2 * boxM b.1 ∧
        (N : ℝ) ^ δ₁' ≤ (boxM b.2 : ℝ) ∧ boxM b.2 ≤ boxM' b.2 ∧ boxM' b.2 ≤ 2 * boxM b.2 ∧
        boxM b.1 * boxM b.2 ≤ N ∧
        (η / 8) * (N : ℝ) ≤ (boxM b.1 : ℝ) * (boxM b.2 : ℝ) ∧
        (∀ d ∈ Finset.Ioc (boxM b.1) (boxM' b.1), ∀ r ∈ Finset.Ioc (boxM b.2) (boxM' b.2),
          d * r < N ∧ ((d * r : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (η / 4) (1 - η / 4))) ∧
      T3_char cfg N z U q₁ w ξ =
        ∑ b ∈ Boxes,
          ∑ d ∈ (Finset.Ioc (boxM b.1) (boxM' b.1)).filter (fun d => Nat.Coprime d N),
            ∑ r ∈ (Finset.Ioc (boxM b.2) (boxM' b.2)).filter (fun r => Nat.Coprime r N),
              (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
                (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d) *
                ((vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r) *
                (G_k cfg N (N - d * r) : ℂ) := by
  intro ρ C_box
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith only [hη0]
  have hρ_pos : 0 < ρ := by linarith only [hρ_gt1]
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
  have hU_pos : 0 < U := by omega
  have hU_posR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_pos
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_pos
  have hN_pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hU_sq
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set W_R : ℝ := (N : ℝ) / (U : ℝ)
  have hUW : (U : ℝ) < W_R := by
    rw [lt_div_iff₀ hU_posR]
    exact_mod_cast hU_sq
  have hcov := fine_box_cover_card hη0 hη1 hU_ge1 hUW
  set K : ℕ := ⌈Real.log (W_R / (U : ℝ)) / Real.log ρ⌉₊
  let M_real : ℕ → ℝ := fun j => (U : ℝ) * ρ ^ j
  let boxM : ℕ → ℕ := fun j => ⌊M_real j⌋₊
  let boxM' : ℕ → ℕ := fun j => ⌊M_real j * ρ⌋₊
  have hmem_box_iff : ∀ (j d : ℕ),
      d ∈ Finset.Ioc (boxM j) (boxM' j) ↔ (d : ℝ) ∈ Set.Ioc (M_real j) (M_real j * ρ) := fun j d => by
    have hM_nn : 0 ≤ M_real j := mul_nonneg hU_posR.le (pow_nonneg hρ_pos.le j)
    have hM'_nn : 0 ≤ M_real j * ρ := mul_nonneg hM_nn hρ_pos.le
    rw [Finset.mem_Ioc, Set.mem_Ioc, Nat.floor_lt hM_nn, Nat.le_floor_iff hM'_nn]
  let Boxes : Finset (ℕ × ℕ) := (Finset.range K ×ˢ Finset.range K).filter fun b =>
    ∃ d₀ ∈ Finset.Ioc (boxM b.1) (boxM' b.1),
      ∃ r₀ ∈ Finset.Ioc (boxM b.2) (boxM' b.2),
        (η / 2) * (N : ℝ) ≤ ((d₀ * r₀ : ℕ) : ℝ) ∧ ((d₀ * r₀ : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ)
  have hK_le : (K : ℝ) ≤ (1 / Real.log ρ + 1) * Real.log (N : ℝ) := by
    have hratio_le : W_R / (U : ℝ) ≤ (N : ℝ) := by
      dsimp only [W_R]
      rw [div_div, div_le_iff₀ (mul_pos hU_posR hU_posR)]
      have h1 : (1 : ℝ) ≤ (U : ℝ) * (U : ℝ) := by nlinarith only [hU_ge1]
      exact le_mul_of_one_le_right hN_posR.le h1
    have hlog_le : Real.log (W_R / (U : ℝ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (div_pos (lt_trans hU_posR hUW) hU_posR) hratio_le
    have hceil_lt : (K : ℝ) < Real.log (W_R / (U : ℝ)) / Real.log ρ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hU_posR).mpr hUW.le)) hlogρ_pos.le)
    have hdiv_le : Real.log (W_R / (U : ℝ)) / Real.log ρ ≤ Real.log (N : ℝ) / Real.log ρ :=
      div_le_div_of_nonneg_right hlog_le hlogρ_pos.le
    calc (K : ℝ) ≤ Real.log (N : ℝ) / Real.log ρ + 1 := by linarith only [hceil_lt, hdiv_le]
      _ ≤ Real.log (N : ℝ) / Real.log ρ + Real.log (N : ℝ) := by linarith only [hL1]
      _ = (1 / Real.log ρ + 1) * Real.log (N : ℝ) := by ring
  -- Bound `Boxes.card` by `K * (B_η + 1)`.
  set B_η : ℕ := ⌊Real.log (2 * ρ ^ 2 / η) / Real.log ρ⌋₊
  have hltN_half : (1 - η / 2) * (N : ℝ) < (N : ℝ) :=
    mul_lt_of_lt_one_left hN_posR (by linarith only [hη0])
  have hBoxes_card : (Boxes.card : ℝ) ≤ C_box * Real.log (N : ℝ) := by
    have hfiber_le : ∀ j₁ ∈ Finset.range K,
        ((Finset.range K).filter (fun j₂ => (j₁, j₂) ∈ Boxes)).card ≤ B_η + 1 := by
      intro j₁ _
      set S := (Finset.range K).filter (fun j₂ => (j₁, j₂) ∈ Boxes)
      by_cases hSe : S = ∅
      · rw [hSe, Finset.card_empty]; omega
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
        let j_min := S.min' hSne
        have hjmin_mem : j_min ∈ S := Finset.min'_mem S hSne
        have hsub : S ⊆ Finset.Icc j_min (j_min + B_η) := by
          intro j₂ hj₂
          have hle_min : j_min ≤ j₂ := Finset.min'_le S j₂ hj₂
          obtain ⟨d₁, hd₁, r₁, hr₁, hlo₁, _⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hjmin_mem).2).2
          obtain ⟨d₂, hd₂, r₂, hr₂, _, hhi₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).2).2
          have hd₁R := (hmem_box_iff j₁ d₁).mp hd₁
          have hr₁R := (hmem_box_iff j_min r₁).mp hr₁
          have hd₂R := (hmem_box_iff j₁ d₂).mp hd₂
          have hr₂R := (hmem_box_iff j₂ r₂).mp hr₂
          have hM1_pos : 0 < M_real j₁ := mul_pos hU_posR (pow_pos hρ_pos j₁)
          have hMmin_pos : 0 < M_real j_min := mul_pos hU_posR (pow_pos hρ_pos j_min)
          have hM2_pos : 0 < M_real j₂ := mul_pos hU_posR (pow_pos hρ_pos j₂)
          have hlo_M : (η / 2) * (N : ℝ) ≤ M_real j₁ * M_real j_min * ρ ^ 2 := by
            have hprod : (d₁ : ℝ) * (r₁ : ℝ) ≤ (M_real j₁ * ρ) * (M_real j_min * ρ) :=
              mul_le_mul hd₁R.2 hr₁R.2 (Nat.cast_nonneg _) (mul_nonneg hM1_pos.le hρ_pos.le)
            have hcast : ((d₁ * r₁ : ℕ) : ℝ) = (d₁ : ℝ) * (r₁ : ℝ) := Nat.cast_mul d₁ r₁
            have hrew : (M_real j₁ * ρ) * (M_real j_min * ρ) = M_real j₁ * M_real j_min * ρ ^ 2 := by ring
            linarith only [hlo₁, hprod, hcast, hrew]
          have hhi_M : M_real j₁ * M_real j₂ < (N : ℝ) := by
            have hprod : M_real j₁ * M_real j₂ < (d₂ : ℝ) * (r₂ : ℝ) :=
              mul_lt_mul'' hd₂R.1 hr₂R.1 hM1_pos.le hM2_pos.le
            have hcast : ((d₂ * r₂ : ℕ) : ℝ) = (d₂ : ℝ) * (r₂ : ℝ) := Nat.cast_mul d₂ r₂
            linarith only [hprod, hcast, hhi₂, hltN_half]
          have hpow_le : ρ ^ (j₂ - j_min) ≤ 2 * ρ ^ 2 / η := by
            have hpow_eq : M_real j₂ = M_real j_min * ρ ^ (j₂ - j_min) := by
              dsimp only [M_real]
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle_min]
            rw [le_div_iff₀ hη0]
            have h1 : (η / 2) * (M_real j₁ * M_real j₂) ≤ (η / 2) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hhi_M.le (by linarith only [hη0])
            have h2 : M_real j₁ * M_real j_min * (ρ ^ (j₂ - j_min) * η) ≤
                M_real j₁ * M_real j_min * (2 * ρ ^ 2) := by
              rw [hpow_eq] at h1
              linarith only [h1, hlo_M]
            exact le_of_mul_le_mul_left h2 (mul_pos hM1_pos hMmin_pos)
          have hlog_le : ((j₂ - j_min : ℕ) : ℝ) * Real.log ρ ≤ Real.log (2 * ρ ^ 2 / η) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (pow_pos hρ_pos _) hpow_le
          have hdiff_le : j₂ - j_min ≤ B_η :=
            Nat.le_floor ((le_div_iff₀ hlogρ_pos).mpr hlog_le)
          exact Finset.mem_Icc.mpr ⟨hle_min, by omega⟩
        calc S.card ≤ (Finset.Icc j_min (j_min + B_η)).card := Finset.card_le_card hsub
          _ = B_η + 1 := by rw [Nat.card_Icc]; omega
    have hcard_nat : Boxes.card ≤ K * (B_η + 1) := by
      have hfib : Boxes.card = ∑ j₁ ∈ Finset.range K,
          ((Finset.range K).filter (fun j₂ => (j₁, j₂) ∈ Boxes)).card := by
        have h1 : Boxes.card = ∑ j₁ ∈ Finset.range K,
            ∑ j₂ ∈ Finset.range K, if (j₁, j₂) ∈ Boxes then 1 else 0 := by
          trans (∑ b ∈ Finset.range K ×ˢ Finset.range K, if b ∈ Boxes then 1 else 0)
          · rw [← Finset.sum_filter]
            have hfeq : (Finset.range K ×ˢ Finset.range K).filter (· ∈ Boxes) = Boxes := by
              ext b; simp only [Boxes, Finset.mem_filter]; tauto
            rw [hfeq]; simp
          · exact Finset.sum_product _ _ _
        rw [h1]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← Finset.sum_filter]; simp
      rw [hfib]
      calc _ ≤ ∑ _j₁ ∈ Finset.range K, (B_η + 1) := Finset.sum_le_sum hfiber_le
        _ = K * (B_η + 1) := by simp [Finset.sum_const]
    calc (Boxes.card : ℝ) ≤ (K : ℝ) * ((B_η : ℝ) + 1) := by exact_mod_cast hcard_nat
      _ ≤ ((1 / Real.log ρ + 1) * Real.log (N : ℝ)) * ((B_η : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = C_box * Real.log (N : ℝ) := by dsimp only [C_box, B_η]; ring
  -- Box properties for every `b ∈ Boxes`.
  have hM_props : ∀ j : ℕ,
      (N : ℝ) ^ δ₁' ≤ (boxM j : ℝ) ∧ boxM j ≤ boxM' j ∧ boxM' j ≤ 2 * boxM j ∧ U ≤ boxM j := by
    intro j
    have hMj_ge_U : (U : ℝ) ≤ M_real j :=
      le_mul_of_one_le_right hU_posR.le (one_le_pow₀ hρ_gt1.le)
    have hU_le_boxM : U ≤ boxM j := Nat.le_floor hMj_ge_U
    have hboxM_ge : (N : ℝ) ^ δ₁' ≤ (boxM j : ℝ) := by
      have hlt : M_real j < (boxM j : ℝ) + 1 := Nat.lt_floor_add_one (M_real j)
      linarith only [hU_δ, hMj_ge_U, hlt]
    have hle' : boxM j ≤ boxM' j :=
      Nat.floor_mono (le_mul_of_one_le_right (le_trans hU_posR.le hMj_ge_U) hρ_gt1.le)
    have h2M : boxM' j ≤ 2 * boxM j := by
      have hboxM4 : (4 : ℝ) ≤ (boxM j : ℝ) := by exact_mod_cast (hU4.trans hU_le_boxM)
      have hM_lt : M_real j < (boxM j : ℝ) + 1 := Nat.lt_floor_add_one (M_real j)
      have hρ_le : ρ ≤ 11 / 10 := by dsimp only [ρ]; linarith only [hη1]
      have hprod : M_real j * ρ ≤ (2 * boxM j : ℕ) := by
        push_cast
        have h1 : M_real j * ρ ≤ ((boxM j : ℝ) + 1) * (11 / 10) :=
          mul_le_mul hM_lt.le hρ_le hρ_pos.le (by linarith only [hboxM4])
        linarith only [h1, hboxM4]
      exact Nat.floor_le_of_le hprod
    exact ⟨hboxM_ge, hle', h2M, hU_le_boxM⟩
  have hltN_quarter : (1 - η / 4) * (N : ℝ) < (N : ℝ) :=
    mul_lt_of_lt_one_left hN_posR (by linarith only [hη0])
  have hBox_props : ∀ b ∈ Boxes,
      (N : ℝ) ^ δ₁' ≤ (boxM b.1 : ℝ) ∧ boxM b.1 ≤ boxM' b.1 ∧ boxM' b.1 ≤ 2 * boxM b.1 ∧
      (N : ℝ) ^ δ₁' ≤ (boxM b.2 : ℝ) ∧ boxM b.2 ≤ boxM' b.2 ∧ boxM' b.2 ≤ 2 * boxM b.2 ∧
      boxM b.1 * boxM b.2 ≤ N ∧
      (η / 8) * (N : ℝ) ≤ (boxM b.1 : ℝ) * (boxM b.2 : ℝ) ∧
      (∀ d ∈ Finset.Ioc (boxM b.1) (boxM' b.1), ∀ r ∈ Finset.Ioc (boxM b.2) (boxM' b.2),
        d * r < N ∧ ((d * r : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (η / 4) (1 - η / 4)) := by
    intro b hb
    obtain ⟨d₀, hd₀, r₀, hr₀, hlo₀, hhi₀⟩ := (Finset.mem_filter.mp hb).2
    have hp1 := hM_props b.1
    have hp2 := hM_props b.2
    have hMN_le : boxM b.1 * boxM b.2 ≤ N := by
      have hd₀_gt : boxM b.1 < d₀ := (Finset.mem_Ioc.mp hd₀).1
      have hr₀_gt : boxM b.2 < r₀ := (Finset.mem_Ioc.mp hr₀).1
      have hd₀r₀_le : d₀ * r₀ ≤ N := by
        have hR : ((d₀ * r₀ : ℕ) : ℝ) ≤ (N : ℝ) := hhi₀.trans hltN_half.le
        exact_mod_cast hR
      exact (Nat.mul_le_mul hd₀_gt.le hr₀_gt.le).trans hd₀r₀_le
    have hMN_lb : (η / 8) * (N : ℝ) ≤ (boxM b.1 : ℝ) * (boxM b.2 : ℝ) := by
      have hd₀_le : (d₀ : ℝ) ≤ 2 * (boxM b.1 : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp hd₀).2.trans hp1.2.2.1
      have hr₀_le : (r₀ : ℝ) ≤ 2 * (boxM b.2 : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp hr₀).2.trans hp2.2.2.1
      have hmul : ((d₀ * r₀ : ℕ) : ℝ) ≤ 4 * ((boxM b.1 : ℝ) * (boxM b.2 : ℝ)) := by
        rw [Nat.cast_mul]
        calc (d₀ : ℝ) * (r₀ : ℝ) ≤ (2 * (boxM b.1 : ℝ)) * (2 * (boxM b.2 : ℝ)) :=
              mul_le_mul hd₀_le hr₀_le (Nat.cast_nonneg _) (by positivity)
          _ = 4 * ((boxM b.1 : ℝ) * (boxM b.2 : ℝ)) := by ring
      linarith only [hlo₀, hmul]
    have hint : ∀ d ∈ Finset.Ioc (boxM b.1) (boxM' b.1), ∀ r ∈ Finset.Ioc (boxM b.2) (boxM' b.2),
        d * r < N ∧ ((d * r : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (η / 4) (1 - η / 4) := by
      intro d hd r hr
      have hinter : ∃ x ∈ Set.Ioc (M_real b.1) (M_real b.1 * ρ),
          ∃ y ∈ Set.Ioc (M_real b.2) (M_real b.2 * ρ),
            (η / 2) * (N : ℝ) ≤ x * y ∧ x * y ≤ (1 - η / 2) * (N : ℝ) := by
        refine ⟨(d₀ : ℝ), (hmem_box_iff b.1 d₀).mp hd₀, (r₀ : ℝ), (hmem_box_iff b.2 r₀).mp hr₀, ?_, ?_⟩
        · rwa [← Nat.cast_mul]
        · rwa [← Nat.cast_mul]
      have hfb := fine_box_interior_bounds hη0 hη1 hN_posR
        (mul_pos hU_posR (pow_pos hρ_pos b.1)) (mul_pos hU_posR (pow_pos hρ_pos b.2))
        hinter (d : ℝ) ((hmem_box_iff b.1 d).mp hd) (r : ℝ) ((hmem_box_iff b.2 r).mp hr)
      have hlt_R : ((d * r : ℕ) : ℝ) < (1 - η / 4) * (N : ℝ) := by
        rw [Nat.cast_mul]; linarith only [hfb.1]
      have hgt_R : (η / 4) * (N : ℝ) < ((d * r : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; linarith only [hfb.2]
      refine ⟨by exact_mod_cast (lt_trans hlt_R hltN_quarter),
        ⟨(le_div_iff₀ hN_posR).mpr hgt_R.le, (div_le_iff₀ hN_posR).mpr hlt_R.le⟩⟩
    exact ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp2.1, hp2.2.1, hp2.2.2.1, hMN_le, hMN_lb, hint⟩
  -- Exact sum decomposition identity.
  let term : ℕ × ℕ → ℂ := fun dr =>
    (w (((dr.1 * dr.2 : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
      (((μ dr.1 : ℤ) : ℂ) * (roughInd z dr.1 : ℂ) * ξ dr.1) *
      ((vaughanCV U dr.2 : ℂ) * (roughInd z dr.2 : ℂ) * ξ dr.2) *
      (G_k cfg N (N - dr.1 * dr.2) : ℂ)
  let boxFin : ℕ × ℕ → Finset (ℕ × ℕ) := fun b =>
    (Finset.Ioc (boxM b.1) (boxM' b.1)).filter (fun d => Nat.Coprime d N) ×ˢ
      (Finset.Ioc (boxM b.2) (boxM' b.2)).filter (fun r => Nat.Coprime r N)
  have hdisj : Set.PairwiseDisjoint (Boxes : Set (ℕ × ℕ)) boxFin := by
    intro b₁ _ b₂ _ hne
    change Disjoint (boxFin b₁) (boxFin b₂)
    rw [Finset.disjoint_left]
    intro ⟨d, r⟩ h1 h2
    rcases Finset.mem_product.mp h1 with ⟨hd1, hr1⟩
    rcases Finset.mem_product.mp h2 with ⟨hd2, hr2⟩
    have hd1R := (hmem_box_iff b₁.1 d).mp (Finset.mem_filter.mp hd1).1
    have hd2R := (hmem_box_iff b₂.1 d).mp (Finset.mem_filter.mp hd2).1
    have hr1R := (hmem_box_iff b₁.2 r).mp (Finset.mem_filter.mp hr1).1
    have hr2R := (hmem_box_iff b₂.2 r).mp (Finset.mem_filter.mp hr2).1
    by_cases hfst : b₁.1 = b₂.1
    · have hsnd : b₁.2 ≠ b₂.2 := fun h => hne (Prod.ext hfst h)
      exact Set.disjoint_left.mp (hcov.2.1 b₁.2 b₂.2 hsnd) hr1R hr2R
    · exact Set.disjoint_left.mp (hcov.2.1 b₁.1 b₂.1 hfst) hd1R hd2R
  let Dom := (Finset.Ioc U (N / U)).filter (fun d => Nat.Coprime d N) ×ˢ
    (Finset.Ioc U (N / U)).filter (fun r => Nat.Coprime r N)
  have hsum_eq : T3_char cfg N z U q₁ w ξ = ∑ b ∈ Boxes, ∑ dr ∈ boxFin b, term dr := by
    rw [← Finset.sum_biUnion hdisj]
    unfold T3_char
    have hLHS :
        (∑ d ∈ (Finset.Ioc U (N / U)).filter (fun d => Nat.Coprime d N),
          ∑ r ∈ (Finset.Ioc U (N / U)).filter (fun r => Nat.Coprime r N),
            if d * r < N then term (d, r) else 0) =
        ∑ dr ∈ Dom.filter (fun dr => dr.1 * dr.2 < N), term dr := by
      symm
      rw [Finset.sum_filter (s := Dom), Finset.sum_product]
    rw [hLHS]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
    · intro ⟨d, r⟩ hdr hnot
      by_contra hne
      have hw_ne : w (((d * r : ℕ) : ℝ) / (N : ℝ)) ≠ 0 := by
        intro h0
        exact hne (by dsimp only [term]; rw [h0]; simp)
      have hmem := hw_supp (Function.mem_support.mpr hw_ne)
      rcases Finset.mem_filter.mp hdr with ⟨hDom, hlt⟩
      rcases Finset.mem_product.mp hDom with ⟨hd, hr⟩
      have hd_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1
      have hr_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
      have hd_W : (d : ℝ) ∈ Set.Ioc (U : ℝ) W_R :=
        ⟨by exact_mod_cast hd_Ioc.1, (by exact_mod_cast hd_Ioc.2 : (d : ℝ) ≤ ((N / U : ℕ) : ℝ)).trans Nat.cast_div_le⟩
      have hr_W : (r : ℝ) ∈ Set.Ioc (U : ℝ) W_R :=
        ⟨by exact_mod_cast hr_Ioc.1, (by exact_mod_cast hr_Ioc.2 : (r : ℝ) ≤ ((N / U : ℕ) : ℝ)).trans Nat.cast_div_le⟩
      have hd_u := hcov.1 hd_W
      have hr_u := hcov.1 hr_W
      simp only [Set.mem_iUnion, Finset.mem_range] at hd_u hr_u
      obtain ⟨j₁, hj₁, hdj₁⟩ := hd_u
      obtain ⟨j₂, hj₂, hrj₂⟩ := hr_u
      have hd_box : d ∈ Finset.Ioc (boxM j₁) (boxM' j₁) := (hmem_box_iff j₁ d).mpr hdj₁
      have hr_box : r ∈ Finset.Ioc (boxM j₂) (boxM' j₂) := (hmem_box_iff j₂ r).mpr hrj₂
      have hb_mem : (j₁, j₂) ∈ Boxes :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj₁, Finset.mem_range.mpr hj₂⟩,
          ⟨d, hd_box, r, hr_box, (le_div_iff₀ hN_posR).mp hmem.1, (div_le_iff₀ hN_posR).mp hmem.2⟩⟩
      exact hnot (Finset.mem_biUnion.mpr ⟨(j₁, j₂), hb_mem,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hd_box, (Finset.mem_filter.mp hd).2⟩,
          Finset.mem_filter.mpr ⟨hr_box, (Finset.mem_filter.mp hr).2⟩⟩⟩)
    · intro ⟨d, r⟩ hdr hnot
      exfalso
      obtain ⟨b, hb, hmem⟩ := Finset.mem_biUnion.mp hdr
      rcases Finset.mem_product.mp hmem with ⟨hd, hr⟩
      have hbp := hBox_props b hb
      have hdI := (Finset.mem_filter.mp hd).1
      have hrI := (Finset.mem_filter.mp hr).1
      have hlt : d * r < N := (hbp.2.2.2.2.2.2.2.2 d hdI r hrI).1
      have hU_le1 : U ≤ boxM b.1 := (hM_props b.1).2.2.2
      have hU_le2 : U ≤ boxM b.2 := (hM_props b.2).2.2.2
      have hdU : U < d := lt_of_le_of_lt hU_le1 (Finset.mem_Ioc.mp hdI).1
      have hrU : U < r := lt_of_le_of_lt hU_le2 (Finset.mem_Ioc.mp hrI).1
      have hd_le : d ≤ N / U := (Nat.le_div_iff_mul_le hU_pos).mpr (by
        calc d * U ≤ d * r := Nat.mul_le_mul_left d hrU.le
          _ ≤ N := hlt.le)
      have hr_le : r ≤ N / U := (Nat.le_div_iff_mul_le hU_pos).mpr (by
        calc r * U ≤ r * d := Nat.mul_le_mul_left r hdU.le
          _ = d * r := mul_comm r d
          _ ≤ N := hlt.le)
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdU, hd_le⟩, (Finset.mem_filter.mp hd).2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrU, hr_le⟩, (Finset.mem_filter.mp hr).2⟩⟩, hlt⟩)
  refine ⟨Boxes, boxM, boxM', hBoxes_card, hBox_props, ?_⟩
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact Finset.sum_product _ _ _

/-! ### Step 3.4: Mellin Inversion on a Single Fine Box -/

/-- Mellin-twisted Type II sum `T_box` for a fixed fine box `(M, M', N₀, N₀')`, character `ξ`,
and frequency `v : ℝ`. -/
private noncomputable def T_box {k : ℕ} (cfg : WindowConfig k) (N z U M M' N₀ N₀' q₁ : ℕ)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) : ℂ :=
  ∑ d ∈ (Finset.Ioc M M').filter (fun d => Nat.Coprime d N),
    ∑ r ∈ (Finset.Ioc N₀ N₀').filter (fun r => Nat.Coprime r N),
      (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d * (d : ℂ) ^ (-Complex.I * (v : ℂ))) *
      ((if r ≤ N then (vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r *
        (r : ℂ) ^ (-Complex.I * (v : ℂ)) else 0)) *
      (G_k cfg N (N - d * r) : ℂ)

/-- Smooth Mellin inversion bound on a single active fine box `(M, M', N₀, N₀')`. -/
private lemma mellin_box_bound {k : ℕ} {cfg : WindowConfig k} {N z U M M' N₀ N₀' q₁ : ℕ}
    {η B_box : ℝ} {w : ℝ → ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ Real.log (N : ℝ))
    (hM1 : 1 ≤ M) (hM'2M : M' ≤ 2 * M) (hN₀1 : 1 ≤ N₀) (hN₀'2N₀ : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N)
    (hsep : cfg.WindowsSeparated N)
    (hscale : (cfg.activeScaleUpper N) ^ 2 < (η / 4) * (N : ℝ))
    (hint_box : ∀ d ∈ Finset.Ioc M M', ∀ r ∈ Finset.Ioc N₀ N₀',
      d * r < N ∧ ((d * r : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (η / 4) (1 - η / 4))
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (ξ : DirichletCharacter ℂ q₁)
    (hB_nn : 0 ≤ B_box)
    (hT_bound : ∀ v : ℝ, |v| ≤ (Real.log (N : ℝ)) ^ 10 →
      ‖T_box cfg N z U M M' N₀ N₀' q₁ ξ v‖ ≤ B_box) :
    ‖∑ d ∈ (Finset.Ioc M M').filter (fun d => Nat.Coprime d N),
      ∑ r ∈ (Finset.Ioc N₀ N₀').filter (fun r => Nat.Coprime r N),
        (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
          (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d) *
          ((vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r) *
          (G_k cfg N (N - d * r) : ℂ)‖ ≤
      (mellinDecayConst w 2 / Real.pi) * B_box +
        (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-19 : ℝ) := by
  set L : ℝ := Real.log (N : ℝ)
  set V : ℝ := L ^ 10
  have hL_pos : 0 < L := by linarith
  have hV_pos : 0 < V := pow_pos hL_pos 10
  have hN_pos : 0 < N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have ha_pos : (0 : ℝ) < η / 4 := by linarith
  have hab : η / 4 < 1 - η / 4 := by linarith
  have hw_supp' : Function.support w ⊆ Set.Icc (η / 4) (1 - η / 4) :=
    hw_supp.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  let MF := (Finset.Ioc M M').filter (fun d => Nat.Coprime d N)
  let NF := (Finset.Ioc N₀ N₀').filter (fun r => Nat.Coprime r N)
  let c_dr : ℕ → ℕ → ℂ := fun d r =>
    (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d) *
    ((vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r) *
    (G_k cfg N (N - d * r) : ℂ)
  let I_w : ℕ → ℕ → ℂ := fun d r =>
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ v in (-V)..V,
        mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))
  -- Split `∑ d, ∑ r, w * c_dr` into `(∑ d, ∑ r, I_w * c_dr) + (∑ d, ∑ r, (w - I_w) * c_dr)`.
  have hdecomp :
      (∑ d ∈ MF, ∑ r ∈ NF,
        (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
          (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d) *
          ((vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r) *
          (G_k cfg N (N - d * r) : ℂ)) =
      (∑ d ∈ MF, ∑ r ∈ NF, I_w d r * c_dr d r) +
        (∑ d ∈ MF, ∑ r ∈ NF, ((w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) - I_w d r) * c_dr d r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by dsimp only [c_dr]; ring
  rw [hdecomp]
  -- Bound the Mellin truncation error.
  have hErr :
      ‖∑ d ∈ MF, ∑ r ∈ NF, ((w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) - I_w d r) * c_dr d r‖ ≤
        (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ) := by
    have hterm_le : ∀ d ∈ MF, ∀ r ∈ NF,
        ‖((w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) - I_w d r) * c_dr d r‖ ≤
          (mellinDecayConst w 3 / (2 * Real.pi)) * L ^ (-19 : ℝ) := by
      intro d hd r hr
      have hdI := (Finset.mem_filter.mp hd).1
      have hrI := (Finset.mem_filter.mp hr).1
      have ⟨hlt, hx_mem⟩ := hint_box d hdI r hrI
      have hd_pos : 0 < d := lt_of_lt_of_le (by omega) (Finset.mem_Ioc.mp hdI).1.le
      have hr_pos : 0 < r := lt_of_lt_of_le (by omega) (Finset.mem_Ioc.mp hrI).1.le
      have hr_leN : r ≤ N := le_trans (Nat.le_mul_of_pos_left r hd_pos) hlt.le
      have hmell := smooth_mellin_inversion_explicit ha_pos hab hw_diff hw_supp'
        (M := 3) (by norm_num) hx_mem hV_pos
      have hG1 : (G_k cfg N (N - d * r) : ℝ) ≤ 1 := by
        refine G_k_le_one_of_interior hsep hscale ?_
        have h1 : ((d * r : ℕ) : ℝ) ≤ (1 - η / 4) * (N : ℝ) := (div_le_iff₀ hN_posR).mp hx_mem.2
        rw [Nat.cast_sub hlt.le]
        linarith
      have hc_le : ‖c_dr d r‖ ≤ L := by
        dsimp only [c_dr]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
        have hμ1 : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
          rw [show ((μ d : ℤ) : ℂ) = (((μ d : ℤ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
          exact abs_moebius_le_one d
        have hrd : ‖(roughInd z d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (roughInd_nonneg z d)]
          exact roughInd_le_one z d
        have hrr : ‖(roughInd z r : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (roughInd_nonneg z r)]
          exact roughInd_le_one z r
        have hξd : ‖ξ d‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
        have hξr : ‖ξ r‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
        have hcv : ‖(vaughanCV U r : ℂ)‖ ≤ L := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vaughanCV_nonneg U r)]
          exact (vaughanCV_le_log U r).trans
            (Real.log_le_log (by exact_mod_cast hr_pos) (by exact_mod_cast hr_leN))
        have hGnorm : ‖(G_k cfg N (N - d * r) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_natCast]; exact hG1
        have hA : ‖((μ d : ℤ) : ℂ)‖ * ‖(roughInd z d : ℂ)‖ * ‖ξ d‖ ≤ 1 := by
          have h12 : ‖((μ d : ℤ) : ℂ)‖ * ‖(roughInd z d : ℂ)‖ ≤ 1 :=
            (mul_le_mul hμ1 hrd (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul h12 hξd (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hB : ‖(vaughanCV U r : ℂ)‖ * ‖(roughInd z r : ℂ)‖ * ‖ξ r‖ ≤ L := by
          have h12 : ‖(vaughanCV U r : ℂ)‖ * ‖(roughInd z r : ℂ)‖ ≤ L :=
            (mul_le_mul hcv hrr (norm_nonneg _) hL_pos.le).trans_eq (mul_one L)
          exact (mul_le_mul h12 hξr (norm_nonneg _) hL_pos.le).trans_eq (mul_one L)
        have hAB : (‖((μ d : ℤ) : ℂ)‖ * ‖(roughInd z d : ℂ)‖ * ‖ξ d‖) *
            (‖(vaughanCV U r : ℂ)‖ * ‖(roughInd z r : ℂ)‖ * ‖ξ r‖) ≤ L :=
          (mul_le_mul hA hB (by positivity) zero_le_one).trans_eq (one_mul L)
        exact (mul_le_mul hAB hGnorm (norm_nonneg _) hL_pos.le).trans_eq (mul_one L)
      have hpow20 : L / V ^ 2 = L ^ (-19 : ℝ) := by
        dsimp only [V]
        rw [← pow_mul, show (10 : ℕ) * 2 = 20 by norm_num,
          show (-19 : ℝ) = (1 : ℝ) - ((20 : ℕ) : ℝ) by norm_num,
          Real.rpow_sub hL_pos, Real.rpow_one, Real.rpow_natCast]
      rw [norm_mul]
      calc ‖(w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) - I_w d r‖ * ‖c_dr d r‖
          ≤ ((mellinDecayConst w 3 / (Real.pi * ((3 - 1 : ℕ) : ℝ))) / V ^ (3 - 1)) * L :=
            mul_le_mul hmell hc_le (norm_nonneg _) (by
              have := mellinDecayConst_nonneg w 3
              have : (0 : ℝ) < Real.pi := Real.pi_pos
              positivity)
        _ = (mellinDecayConst w 3 / (2 * Real.pi)) * (L / V ^ 2) := by
            norm_num; ring
        _ = (mellinDecayConst w 3 / (2 * Real.pi)) * L ^ (-19 : ℝ) := by rw [hpow20]
    have hcard_prod : (MF.card : ℝ) * (NF.card : ℝ) ≤ (N : ℝ) := by
      have hMF : MF.card ≤ M := by
        calc MF.card ≤ (Finset.Ioc M M').card := Finset.card_filter_le _ _
          _ = M' - M := Nat.card_Ioc M M'
          _ ≤ M := by omega
      have hNF : NF.card ≤ N₀ := by
        calc NF.card ≤ (Finset.Ioc N₀ N₀').card := Finset.card_filter_le _ _
          _ = N₀' - N₀ := Nat.card_Ioc N₀ N₀'
          _ ≤ N₀ := by omega
      have hnat : MF.card * NF.card ≤ N := (Nat.mul_le_mul hMF hNF).trans hMN_le
      exact_mod_cast hnat
    calc ‖∑ d ∈ MF, ∑ r ∈ NF, ((w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) - I_w d r) * c_dr d r‖
        ≤ ∑ d ∈ MF, ∑ r ∈ NF, ‖((w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) - I_w d r) * c_dr d r‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _d ∈ MF, ∑ _r ∈ NF, ((mellinDecayConst w 3 / (2 * Real.pi)) * L ^ (-19 : ℝ)) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r hr => hterm_le d hd r hr
      _ = ((MF.card : ℝ) * (NF.card : ℝ)) * ((mellinDecayConst w 3 / (2 * Real.pi)) * L ^ (-19 : ℝ)) := by
          simp [Finset.sum_const]; ring
      _ ≤ (N : ℝ) * ((mellinDecayConst w 3 / (2 * Real.pi)) * L ^ (-19 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_prod
            (mul_nonneg (div_nonneg (mellinDecayConst_nonneg w 3) (by positivity))
              (Real.rpow_nonneg hL_pos.le _))
      _ = (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ) := by ring
  -- Bound the main Mellin integral by swapping finite sums with `∫ v in (-V)..V`.
  have hcont_mel : Continuous (mellinHat w) := continuous_mellinHat ha_pos hab hw_diff hw_supp'
  have hMain_eq :
      (∑ d ∈ MF, ∑ r ∈ NF, I_w d r * c_dr d r) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ v in (-V)..V,
            mellinHat w v * (N : ℂ) ^ (Complex.I * (v : ℂ)) *
              T_box cfg N z U M M' N₀ N₀' q₁ ξ v := by
    have hcont_term : ∀ d ∈ MF, ∀ r ∈ NF,
        Continuous (fun v : ℝ =>
          (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r) := by
      intro d hd r hr
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 0 < d by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega)
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast (show 0 < r by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega)
      have hx_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) / (N : ℝ) := by
        rw [Nat.cast_mul]; positivity
      have hphase : Continuous (fun v : ℝ => ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) := by
        have hpeq : (fun v : ℝ => ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) =
            fun v : ℝ => Complex.exp ((Real.log (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) * (-Complex.I * (v : ℂ))) :=
          funext fun v => by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
              Complex.ofReal_log hx_pos.le]
        rw [hpeq]
        fun_prop
      exact (hcont_mel.mul hphase).mul continuous_const
    have hpull : ∀ d ∈ MF, ∀ r ∈ NF,
        I_w d r * c_dr d r =
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ v in (-V)..V,
              (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r := by
      intro d _ r _
      dsimp only [I_w]
      rw [mul_assoc, intervalIntegral.integral_mul_const]
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => hpull d hd r hr]
    simp_rw [← Finset.mul_sum]
    congr 1
    have hswap_inner : ∀ d ∈ MF,
        (∑ r ∈ NF, ∫ v in (-V)..V,
          (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r) =
        ∫ v in (-V)..V, ∑ r ∈ NF,
          (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r := by
      intro d hd
      exact (intervalIntegral.integral_finsetSum fun r hr =>
        (hcont_term d hd r hr).intervalIntegrable (-V) V).symm
    have hswap2 :
        (∑ d ∈ MF, ∑ r ∈ NF, ∫ v in (-V)..V,
          (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r) =
        ∫ v in (-V)..V, ∑ d ∈ MF, ∑ r ∈ NF,
          (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r := by
      rw [Finset.sum_congr rfl hswap_inner]
      exact (intervalIntegral.integral_finsetSum fun d hd =>
        (continuous_finsetSum NF fun r hr => hcont_term d hd r hr).intervalIntegrable (-V) V).symm
    have hpt : ∀ v : ℝ,
        (∑ d ∈ MF, ∑ r ∈ NF,
          (mellinHat w v * ((((d * r : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (v : ℂ))) * c_dr d r) =
        mellinHat w v * (N : ℂ) ^ (Complex.I * (v : ℂ)) * T_box cfg N z U M M' N₀ N₀' q₁ ξ v := by
      intro v
      unfold T_box
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hdI := (Finset.mem_filter.mp hd).1
      have hrI := (Finset.mem_filter.mp hr).1
      have hd_pos : 0 < d := lt_of_lt_of_le (by omega) (Finset.mem_Ioc.mp hdI).1.le
      have hr_pos : 0 < r := lt_of_lt_of_le (by omega) (Finset.mem_Ioc.mp hrI).1.le
      have hr_leN : r ≤ N := le_trans (Nat.le_mul_of_pos_left r hd_pos) (hint_box d hdI r hrI).1.le
      rw [ite_eq_left hr_leN, cpow_div_mul_split hd_pos hr_pos hN_pos v]
      dsimp only [c_dr]
      ring
    rw [hswap2]
    exact intervalIntegral.integral_congr fun v _ => hpt v
  have hMain :
      ‖∑ d ∈ MF, ∑ r ∈ NF, I_w d r * c_dr d r‖ ≤ (mellinDecayConst w 2 / Real.pi) * B_box := by
    rw [hMain_eq, norm_mul, Complex.norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hcont_g : Continuous (fun v : ℝ => (mellinDecayConst w 2 / (1 + |v|) ^ 2) * B_box) :=
      (continuous_const.div ((continuous_const.add continuous_abs).pow 2) fun v =>
        pow_ne_zero 2 (show (1 : ℝ) + |v| ≠ 0 by linarith [abs_nonneg v])).mul continuous_const
    have hint_le :
        ‖∫ v in (-V)..V,
          mellinHat w v * (N : ℂ) ^ (Complex.I * (v : ℂ)) *
            T_box cfg N z U M M' N₀ N₀' q₁ ξ v‖ ≤
        ∫ v in (-V)..V, (mellinDecayConst w 2 / (1 + |v|) ^ 2) * B_box := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun v hv => ?_)
        (hcont_g.intervalIntegrable (-V) V)
      have hv_abs : |v| ≤ V := abs_le.mpr ⟨hv.1.le, hv.2⟩
      rw [norm_mul, norm_mul, norm_natCast_cpow_I_mul hN_pos v, mul_one]
      exact mul_le_mul (mellinHat_rapid_decay_explicit ha_pos hab hw_diff hw_supp' 2 v)
        (hT_bound v hv_abs) (norm_nonneg _) (div_nonneg (mellinDecayConst_nonneg w 2) (by positivity))
    have hg_eval :
        (∫ v in (-V)..V, (mellinDecayConst w 2 / (1 + |v|) ^ 2) * B_box) ≤
          2 * mellinDecayConst w 2 * B_box := by
      have hrew : (fun v : ℝ => (mellinDecayConst w 2 / (1 + |v|) ^ 2) * B_box) =
          fun v : ℝ => (mellinDecayConst w 2 * B_box) * ((1 : ℝ) / (1 + |v|) ^ 2) :=
        funext fun v => by ring
      rw [hrew, intervalIntegral.integral_const_mul]
      have h2 := integral_inv_one_add_abs_sq_le hV_pos.le
      have hnn : 0 ≤ mellinDecayConst w 2 * B_box := mul_nonneg (mellinDecayConst_nonneg w 2) hB_nn
      nlinarith
    calc 1 / (2 * Real.pi) *
            ‖∫ v in (-V)..V,
              mellinHat w v * (N : ℂ) ^ (Complex.I * (v : ℂ)) *
                T_box cfg N z U M M' N₀ N₀' q₁ ξ v‖
        ≤ 1 / (2 * Real.pi) * (2 * mellinDecayConst w 2 * B_box) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hg_eval) (by positivity)
      _ = (mellinDecayConst w 2 / Real.pi) * B_box := by field_simp [Real.pi_ne_zero]
  exact (norm_add_le _ _).trans (add_le_add hMain hErr)

/-! ### Step 3.5: Dyadic Scale Decomposition and Single-Scale Cauchy–Schwarz / Arc Split -/

/-- Active dyadic scales `J_Y` covering all `a ∈ cfg.activeProducts N`. -/
private noncomputable def dyadicScales {k : ℕ} (hk0 : 0 < k) (cfg : WindowConfig k) (N : ℕ) :
    Finset ℤ :=
  let j_hi : ℕ := ⌈Real.log (cfg.activeScaleUpper N) / Real.log 2⌉₊
  (Finset.Icc (0 : ℤ) (j_hi : ℤ)).filter fun j =>
    (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, hk0⟩) ≤ (2 : ℝ) ^ j ∧
      (2 : ℝ) ^ j ≤ cfg.activeScaleUpper N

/-- Single dyadic scale piece `T_box_Y` of `T_box`. -/
private noncomputable def T_box_Y {k : ℕ} (cfg : WindowConfig k) (N z U M M' N₀ N₀' q₁ : ℕ)
    (Y : ℝ) (ξ : DirichletCharacter ℂ q₁) (v : ℝ) : ℂ :=
  let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
  ∑ d ∈ (Finset.Ioc M M').filter (fun d => Nat.Coprime d N),
    ∑ r ∈ (Finset.Ioc N₀ N₀').filter (fun r => Nat.Coprime r N),
      (((μ d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d * (d : ℂ) ^ (-Complex.I * (v : ℂ))) *
      (if r ≤ N then (vaughanCV U r : ℂ) * (roughInd z r : ℂ) * ξ r *
        (r : ℂ) ^ (-Complex.I * (v : ℂ)) else 0) *
      ∑ a ∈ A_Y, if a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime then
        (dyadicBump ((a : ℝ) / Y) : ℂ) else 0

/-- Exact dyadic decomposition `T_box = ∑ j ∈ dyadicScales, T_box_Y (2^j)` and cardinality bound. -/
private lemma dyadic_scale_T_box_eq {k : ℕ} (hk0 : 0 < k) (cfg : WindowConfig k)
    {N z U M M' N₀ N₀' q₁ : ℕ} {β : ℝ}
    (hsep : cfg.WindowsSeparated N)
    (hlam0_ge4 : 4 ≤ Real.exp (cfg.lam N ⟨0, hk0⟩))
    (hL1 : 1 ≤ Real.log (N : ℝ)) (hβ_nn : 0 ≤ β)
    (hclam : ∀ i : Fin k, cfg.c i * cfg.lam N i ≤ (1 / (k : ℝ)) * (Real.log (N : ℝ)) ^ β)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) :
    ((dyadicScales hk0 cfg N).card : ℝ) ≤ (1 / Real.log 2 + 2) * (Real.log (N : ℝ)) ^ β ∧
    T_box cfg N z U M M' N₀ N₀' q₁ ξ v =
      ∑ j ∈ dyadicScales hk0 cfg N, T_box_Y cfg N z U M M' N₀ N₀' q₁ ((2 : ℝ) ^ j) ξ v := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSA_ge1 : 1 ≤ cfg.activeScaleUpper N := by
    unfold WindowConfig.activeScaleUpper
    rw [← Real.exp_sum]
    exact Real.one_le_exp (Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [cfg.hc i]) (hsep.1 i).le)
  have hlogSA_le : Real.log (cfg.activeScaleUpper N) ≤ (Real.log (N : ℝ)) ^ β := by
    unfold WindowConfig.activeScaleUpper
    rw [← Real.exp_sum, Real.log_exp]
    calc ∑ i : Fin k, cfg.c i * cfg.lam N i
        ≤ ∑ _i : Fin k, (1 / (k : ℝ)) * (Real.log (N : ℝ)) ^ β := Finset.sum_le_sum fun i _ => hclam i
      _ = (k : ℝ) * ((1 / (k : ℝ)) * (Real.log (N : ℝ)) ^ β) := by simp [Finset.sum_const]
      _ = (Real.log (N : ℝ)) ^ β := by
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
          field_simp [hk_ne]
  constructor
  · set j_hi : ℕ := ⌈Real.log (cfg.activeScaleUpper N) / Real.log 2⌉₊
    have hcard_le : (dyadicScales hk0 cfg N).card ≤ j_hi + 1 := by
      have h1 := Finset.card_filter_le (Finset.Icc (0 : ℤ) (j_hi : ℤ))
        (fun j => (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, hk0⟩) ≤ (2 : ℝ) ^ j ∧
          (2 : ℝ) ^ j ≤ cfg.activeScaleUpper N)
      have h2 : (Finset.Icc (0 : ℤ) (j_hi : ℤ)).card = j_hi + 1 := by
        rw [Int.card_Icc]; omega
      exact h1.trans_eq h2
    have hjhi_lt : (j_hi : ℝ) < Real.log (cfg.activeScaleUpper N) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hSA_ge1) hlog2_pos.le)
    have hLβ_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ β := Real.one_le_rpow hL1 hβ_nn
    calc ((dyadicScales hk0 cfg N).card : ℝ) ≤ (j_hi : ℝ) + 1 := by exact_mod_cast hcard_le
      _ ≤ Real.log (cfg.activeScaleUpper N) / Real.log 2 + 2 := by linarith
      _ ≤ (Real.log (N : ℝ)) ^ β / Real.log 2 + 2 * (Real.log (N : ℝ)) ^ β := by
          have hdiv := div_le_div_of_nonneg_right hlogSA_le hlog2_pos.le
          linarith
      _ = (1 / Real.log 2 + 2) * (Real.log (N : ℝ)) ^ β := by ring
  · -- Partition of unity for every `a ∈ cfg.activeProducts N`.
    have hpart : ∀ a ∈ cfg.activeProducts N,
        ∑ j ∈ dyadicScales hk0 cfg N, (dyadicBump ((a : ℝ) / (2 : ℝ) ^ j) : ℂ) = 1 := by
      intro a ha
      rw [← Complex.ofReal_sum, ← Complex.ofReal_one]; congr 1
      obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
      have ha_gt : Real.exp (cfg.lam N ⟨0, hk0⟩) < ((∏ i : Fin k, r i : ℕ) : ℝ) := by
        have h0 := ((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk0⟩).mp (hr ⟨0, hk0⟩)).2.1
        have hprod_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase (⟨0, hk0⟩ : Fin k), (r i : ℝ) := by
          calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase (⟨0, hk0⟩ : Fin k), (1 : ℝ) := by simp
            _ ≤ ∏ i ∈ Finset.univ.erase (⟨0, hk0⟩ : Fin k), (r i : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
                exact_mod_cast ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.one_le
        rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ (fun i => (r i : ℝ)) (Finset.mem_univ ⟨0, hk0⟩)]
        exact lt_of_lt_of_le h0 (le_mul_of_one_le_right (by positivity) hprod_ge1)
      have ha_le : ((∏ i : Fin k, r i : ℕ) : ℝ) ≤ cfg.activeScaleUpper N :=
        WindowConfig.activeProduct_le_scaleUpper ha
      have ha_pos : (0 : ℝ) < ((∏ i : Fin k, r i : ℕ) : ℝ) := lt_trans (Real.exp_pos _) ha_gt
      refine dyadicBump_partition_of_unity ha_pos fun j hlo hhi => ?_
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
      have h2j_le_a : (2 : ℝ) ^ j ≤ ((∏ i : Fin k, r i : ℕ) : ℝ) := by
        have := (le_div_iff₀ h2j_pos).mp hlo; linarith
      have ha_le_42j : ((∏ i : Fin k, r i : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ j := (div_le_iff₀ h2j_pos).mp hhi
      have h2j_lo : (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, hk0⟩) ≤ (2 : ℝ) ^ j := by linarith
      have h2j_hi : (2 : ℝ) ^ j ≤ cfg.activeScaleUpper N := h2j_le_a.trans ha_le
      have hj0 : (0 : ℤ) ≤ j := by
        by_contra hlt
        have hj_neg : j ≤ (-1 : ℤ) := by omega
        have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj_neg
        norm_num at hpow
        linarith
      have hj_hi_le : j ≤ (⌈Real.log (cfg.activeScaleUpper N) / Real.log 2⌉₊ : ℤ) := by
        have hlog_le : (j : ℝ) * Real.log 2 ≤ Real.log (cfg.activeScaleUpper N) := by
          have h2j_eq : Real.log ((2 : ℝ) ^ j) = (j : ℝ) * Real.log 2 := by
            rw [← Real.rpow_intCast, Real.log_rpow (by norm_num)]
          rw [← h2j_eq]
          exact Real.log_le_log h2j_pos h2j_hi
        have hdiv : (j : ℝ) ≤ Real.log (cfg.activeScaleUpper N) / Real.log 2 :=
          (le_div_iff₀ hlog2_pos).mpr hlog_le
        have hR : (j : ℝ) ≤ ((⌈Real.log (cfg.activeScaleUpper N) / Real.log 2⌉₊ : ℤ) : ℝ) := by
          push_cast; exact hdiv.trans (Nat.le_ceil _)
        exact_mod_cast hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj0, hj_hi_le⟩, h2j_lo, h2j_hi⟩
    unfold T_box T_box_Y
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Show `(G_k cfg N (N - d * r) : ℂ) = ∑ j ∈ dyadicScales, ∑ a ∈ A_Y(2^j), ...`.
    unfold G_k
    rw [Nat.cast_sum, Finset.sum_filter]
    have hswap :
        (∑ j ∈ dyadicScales hk0 cfg N,
          ∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => (2 : ℝ) ^ j ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * (2 : ℝ) ^ j),
            if a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime then (dyadicBump ((a : ℝ) / (2 : ℝ) ^ j) : ℂ) else 0) =
        ∑ a ∈ cfg.activeProducts N,
          ∑ j ∈ dyadicScales hk0 cfg N,
            if a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime then (dyadicBump ((a : ℝ) / (2 : ℝ) ^ j) : ℂ) else 0 := by
      have hdrop : ∀ j ∈ dyadicScales hk0 cfg N,
          (∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => (2 : ℝ) ^ j ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * (2 : ℝ) ^ j),
            if a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime then (dyadicBump ((a : ℝ) / (2 : ℝ) ^ j) : ℂ) else 0) =
          ∑ a ∈ cfg.activeProducts N,
            if a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime then (dyadicBump ((a : ℝ) / (2 : ℝ) ^ j) : ℂ) else 0 := by
        intro j _
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h1 h2
        · rfl
        · rfl
        · have h0 : dyadicBump ((a : ℝ) / (2 : ℝ) ^ j) = 0 := by
            by_contra hne
            have hmem := dyadicBump_support_subset (Function.mem_support.mpr hne)
            have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
            exact h1 ⟨by have := (le_div_iff₀ h2j_pos).mp hmem.1; linarith,
              (div_le_iff₀ h2j_pos).mp hmem.2⟩
          simp [h0]
        · rfl
      rw [Finset.sum_congr rfl hdrop, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hdvd : a ∣ (N - d * r)
    · by_cases hpr : ((N - d * r) / a).Prime
      · simp only [hdvd, hpr, and_self, ↓reduceIte, Nat.cast_one]
        exact (hpart a ha).symm
      · simp [hdvd, hpr]
    · simp [hdvd]

/-- Single-scale bilinear bound on `‖T_box_Y‖^2` via prime Cauchy–Schwarz + Chebyshev,
shared-prime bound, reflected determinant identity, and `H_maj + H_min` decomposition. -/
private lemma single_scale_sq_bound {k : ℕ} (hk0 : 0 < k) (cfg : WindowConfig k)
    {N z U M M' N₀ N₀' q₁ : ℕ} {A₀ Y : ℝ}
    (hN1 : 1 ≤ N) (hL1 : 1 ≤ Real.log (N : ℝ)) (hlog4N : Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ))
    (hM1 : 1 ≤ M) (hM'2M : M' ≤ 2 * M) (hN₀1 : 1 ≤ N₀) (hN₀'2N₀ : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N)
    (hsep : cfg.WindowsSeparated N)
    (hV_pos : 0 < V_active cfg N)
    (hY_ge1 : 1 ≤ Y) (hY4 : Y ^ 4 ≤ 4 * ((M * N₀ : ℕ) : ℝ))
    (hNY_ge2 : 2 ≤ (N : ℝ) / Y) (hlogNY : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / Y))
    (hint_box : ∀ d ∈ Finset.Ioc M M', ∀ r ∈ Finset.Ioc N₀ N₀', d * r < N)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) :
    let L : ℝ := Real.log (N : ℝ)
    let α₁ : ℕ → ℂ := fun m =>
      ((μ m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m * (m : ℂ) ^ (-Complex.I * (v : ℂ))
    let β₁ : ℕ → ℂ := fun n =>
      if n ≤ N then (vaughanCV U n : ℂ) * (roughInd z n : ℂ) * ξ n *
        (n : ℂ) ^ (-Complex.I * (v : ℂ)) else 0
    let η_Y : ℕ → ℝ := fun a => dyadicBump ((a : ℝ) / Y)
    ‖T_box_Y cfg N z U M M' N₀ N₀' q₁ Y ξ v‖ ^ 2 ≤
      ((4 * Real.log 4 + 4) * (N : ℝ) / (Y * L)) *
        ((V_active cfg N) ^ 2 *
          (‖Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀ Y evenCutoffPsi η_Y ξ v β₁ β₁‖ +
           ‖Q_Y_min_coprime cfg N z M M' N₀ N₀' L A₀ Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖) +
         65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩)) := by
  intro L α₁ β₁ η_Y
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := by linarith
  have hN_pos : 0 < N := by omega
  let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
  let MF := (Finset.Ioc M M').filter (fun d => Nat.Coprime d N)
  let NF := (Finset.Ioc N₀ N₀').filter (fun r => Nat.Coprime r N)
  let U_primes := (Finset.Icc 1 ⌊(N : ℝ) / Y⌋₊).filter Nat.Prime
  let α_box : ℕ → ℂ := fun d => if d ∈ MF then α₁ d else 0
  let β_box : ℕ → ℂ := fun r => if r ∈ NF then β₁ r else 0
  let B_coeff : ℕ → ℕ → ℂ := fun a u => ∑ m ∈ (N - a * u).divisors, α_box m * β_box ((N - a * u) / m)
  let B_u : ℕ → ℂ := fun u => ∑ a ∈ A_Y, if a * u < N then (η_Y a : ℂ) * B_coeff a u else 0
  -- Exact identity `B_coeff a u = ∑ d ∈ MF, ∑ r ∈ NF, if d * r = N - a * u then α₁ d * β₁ r else 0`.
  have hBcoeff_eq : ∀ a u : ℕ, a * u < N →
      B_coeff a u = ∑ d ∈ MF, ∑ r ∈ NF, if d * r = N - a * u then α₁ d * β₁ r else 0 := by
    intro a u hau
    have hv_pos : 0 < N - a * u := by omega
    unfold B_coeff
    have hinner : ∀ d ∈ MF,
        (∑ r ∈ NF, if d * r = N - a * u then α₁ d * β₁ r else 0) =
        if d ∈ (N - a * u).divisors then α_box d * β_box ((N - a * u) / d) else 0 := by
      intro d hd
      have hd_pos : 0 < d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      by_cases hdvd : d ∣ N - a * u
      · have hmem_div : d ∈ (N - a * u).divisors := Nat.mem_divisors.mpr ⟨hdvd, hv_pos.ne'⟩
        rw [ite_eq_left hmem_div]
        by_cases hr_mem : (N - a * u) / d ∈ NF
        · rw [Finset.sum_eq_single ((N - a * u) / d)]
          · rw [ite_eq_left (Nat.mul_div_cancel' hdvd)]; simp [α_box, β_box, hd, hr_mem]
          · intro r _ hne
            have hneq : d * r ≠ N - a * u := fun h => hne (by rw [← h, Nat.mul_div_cancel_left r hd_pos])
            rw [ite_eq_right hneq]
          · intro hnot; exact absurd hr_mem hnot
        · simp only [α_box, β_box, hd, hr_mem, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hneq : d * r ≠ N - a * u := fun h => hr_mem (by
            rwa [← h, Nat.mul_div_cancel_left r hd_pos])
          rw [ite_eq_right hneq]
      · have hnot_div : d ∉ (N - a * u).divisors := fun h => hdvd (Nat.mem_divisors.mp h).1
        rw [ite_eq_right hnot_div]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hneq : d * r ≠ N - a * u := fun h => hdvd ⟨r, h.symm⟩
        rw [ite_eq_right hneq]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (N - a * u).divisors.filter (· ∈ MF) = MF.filter (· ∈ (N - a * u).divisors) := by
      ext d; simp only [Finset.mem_filter]; tauto
    symm
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∈ MF
    · simp [hd]
    · simp [hd, α_box]
  -- Step 1: Rewrite `T_box_Y = ∑ u ∈ U_primes, B_u u`.
  have hT_eq_Bu : T_box_Y cfg N z U M M' N₀ N₀' q₁ Y ξ v = ∑ u ∈ U_primes, B_u u := by
    unfold T_box_Y
    have hRHS' :
        (∑ u ∈ U_primes, B_u u) =
        ∑ d ∈ MF, ∑ r ∈ NF, α₁ d * β₁ r *
          ∑ a ∈ A_Y, ∑ u ∈ U_primes,
            if a * u < N ∧ d * r = N - a * u then (η_Y a : ℂ) else 0 := by
      have h1 : ∀ u ∈ U_primes,
          B_u u = ∑ d ∈ MF, ∑ r ∈ NF, ∑ a ∈ A_Y,
            if a * u < N ∧ d * r = N - a * u then α₁ d * β₁ r * (η_Y a : ℂ) else 0 := by
        intro u _
        dsimp only [B_u]
        have h2 : ∀ a ∈ A_Y,
            (if a * u < N then (η_Y a : ℂ) * B_coeff a u else 0) =
            ∑ d ∈ MF, ∑ r ∈ NF,
              if a * u < N ∧ d * r = N - a * u then α₁ d * β₁ r * (η_Y a : ℂ) else 0 := by
          intro a _
          by_cases hau : a * u < N
          · rw [ite_eq_left hau, hBcoeff_eq a u hau, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases heq : d * r = N - a * u
            · rw [ite_eq_left heq, ite_eq_left ⟨hau, heq⟩]; ring
            · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.2), mul_zero]
          · simp [hau]
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hRHS']
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun r hr => ?_
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdI := (Finset.mem_filter.mp hd).1
    have hrI := (Finset.mem_filter.mp hr).1
    have hlt := hint_box d hdI r hrI
    have hd_pos : 0 < d := by have := (Finset.mem_Ioc.mp hdI).1; omega
    have hr_pos : 0 < r := by have := (Finset.mem_Ioc.mp hrI).1; omega
    have ha_lo : Y ≤ (a : ℝ) := (Finset.mem_filter.mp ha).2.1
    have ha_pos : 0 < a := by exact_mod_cast (show (0 : ℝ) < (a : ℝ) by linarith)
    by_cases hcond : a ∣ (N - d * r) ∧ ((N - d * r) / a).Prime
    · rw [ite_eq_left hcond]
      set u₀ := (N - d * r) / a
      have hu₀_mem : u₀ ∈ U_primes := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.2.one_le, Nat.le_floor ?_⟩, hcond.2⟩
        have hmul : a * u₀ = N - d * r := Nat.mul_div_cancel' hcond.1
        have hle_R : (a : ℝ) * (u₀ : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show a * u₀ ≤ N by omega)
        rw [le_div_iff₀ hY_pos]
        calc (u₀ : ℝ) * Y ≤ (u₀ : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left ha_lo (Nat.cast_nonneg _)
          _ = (a : ℝ) * (u₀ : ℝ) := mul_comm _ _
          _ ≤ (N : ℝ) := hle_R
      rw [Finset.sum_eq_single u₀]
      · have hmul : a * u₀ = N - d * r := Nat.mul_div_cancel' hcond.1
        have h1 : a * u₀ < N := by
          have : 0 < d * r := Nat.mul_pos hd_pos hr_pos
          omega
        have h2 : d * r = N - a * u₀ := by omega
        rw [ite_eq_left ⟨h1, h2⟩]
      · intro u _ hne
        have hnot : ¬ (a * u < N ∧ d * r = N - a * u) := by
          rintro ⟨h1, h2⟩
          have : a * u = N - d * r := by omega
          exact hne (by dsimp only [u₀]; rw [← this, Nat.mul_div_cancel_left u ha_pos])
        rw [ite_eq_right hnot]
      · intro hnot; exact absurd hu₀_mem hnot
    · rw [ite_eq_right hcond]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hnot : ¬ (a * u < N ∧ d * r = N - a * u) := by
        rintro ⟨h1, h2⟩
        have hmul : a * u = N - d * r := by omega
        have hdvd : a ∣ N - d * r := ⟨u, hmul.symm⟩
        have hq : (N - d * r) / a = u := by rw [← hmul, Nat.mul_div_cancel_left u ha_pos]
        exact hcond ⟨hdvd, hq.symm ▸ (Finset.mem_filter.mp hu).2⟩
      rw [ite_eq_right hnot]
  -- Step 2: Apply prime Cauchy–Schwarz + Chebyshev, then drop primality on `u`.
  have hCS_base := typeII_cauchy_schwarz_prime_chebyshev hNY_ge2 (Finset.Subset.refl U_primes) B_u
  have hcheb_le : (2 * Real.log 4 + 2) * ((N : ℝ) / Y) / Real.log ((N : ℝ) / Y) ≤
      (4 * Real.log 4 + 4) * (N : ℝ) / (Y * L) := by
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ (2 * Real.log 4 + 2) * ((N : ℝ) / Y) by positivity)
      (by positivity : 0 < (1 / 2 : ℝ) * L) hlogNY
    refine h1.trans (le_of_eq ?_)
    field_simp [hY_pos.ne', hL_pos.ne']
    ring
  have hU_sub : U_primes ⊆ Finset.Icc 1 N := by
    intro u hu
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1 with ⟨hu1, hu_fl⟩
    refine Finset.mem_Icc.mpr ⟨hu1, le_trans hu_fl (Nat.floor_le_of_le ?_)⟩
    exact div_le_self (Nat.cast_nonneg N) hY_ge1
  have hsum_drop : ∑ u ∈ U_primes, ‖B_u u‖ ^ 2 ≤ ∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ => sq_nonneg _
  -- Step 3: Expand `∑ u ∈ Icc 1 N, ‖B_u u‖^2` into `S_cop + S_noncop`.
  set X : ℕ := M * N₀
  let S_pair : ℕ → ℕ → ℂ := fun a b =>
    (η_Y a : ℂ) * (η_Y b : ℂ) *
      ∑ u ∈ (Finset.Icc 1 N).filter (fun u =>
          a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X),
        B_coeff a u * starRingEnd ℂ (B_coeff b u)
  let S_cop : ℂ := ∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => Nat.Coprime ab.1 ab.2), S_pair ab.1 ab.2
  let S_noncop : ℂ := ∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2), S_pair ab.1 ab.2
  have hBcoeff_4X : ∀ a u : ℕ, a * u < N → 4 * X < N - a * u → B_coeff a u = 0 := by
    intro a u hau hgt
    rw [hBcoeff_eq a u hau]
    refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
    have hd_le : d ≤ 2 * M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).2.trans hM'2M
    have hr_le : r ≤ 2 * N₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2.trans hN₀'2N₀
    have hmul : d * r ≤ 4 * X := by
      calc d * r ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hd_le hr_le
        _ = 4 * X := by dsimp only [X]; ring
    rw [ite_eq_right (by omega)]
  have hexpand_sq : ((∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2 : ℝ) : ℂ) = S_cop + S_noncop := by
    have hsplit_cop : S_cop + S_noncop = ∑ ab ∈ A_Y ×ˢ A_Y, S_pair ab.1 ab.2 :=
      Finset.sum_filter_add_sum_filter_not (A_Y ×ˢ A_Y) (fun ab => Nat.Coprime ab.1 ab.2)
        (fun ab => S_pair ab.1 ab.2)
    rw [hsplit_cop, Finset.sum_product]
    push_cast
    have hper_u : ∀ u ∈ Finset.Icc 1 N,
        ((‖B_u u‖ : ℂ) ^ 2) = ∑ a ∈ A_Y, ∑ b ∈ A_Y,
          if a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X then
            (η_Y a : ℂ) * (η_Y b : ℂ) * (B_coeff a u * starRingEnd ℂ (B_coeff b u))
          else 0 := by
      intro u _
      have hsq : ((‖B_u u‖ : ℂ) ^ 2) = B_u u * starRingEnd ℂ (B_u u) := by
        rw [Complex.mul_conj']
      rw [hsq]
      dsimp only [B_u]
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a * u < N
      · by_cases hb : b * u < N
        · by_cases h4a : N - a * u ≤ 4 * X
          · by_cases h4b : N - b * u ≤ 4 * X
            · simp only [ha, hb, h4a, h4b, and_self, ↓reduceIte, map_mul, Complex.conj_ofReal]
              ring
            · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right (by tauto), hBcoeff_4X b u hb (by omega)]
              simp
          · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right (by tauto), hBcoeff_4X a u ha (by omega)]
            simp
        · simp [ha, hb]
      · simp [ha]
    rw [Finset.sum_congr rfl hper_u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [S_pair]
    rw [Finset.mul_sum, Finset.sum_filter]
  have hsum_le_norms : ∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2 ≤ ‖S_cop‖ + ‖S_noncop‖ := by
    have hnn : 0 ≤ ∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2
        = ‖((∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖S_cop + S_noncop‖ := by rw [hexpand_sq]
      _ ≤ ‖S_cop‖ + ‖S_noncop‖ := norm_add_le _ _
  -- Step 4: Bound `‖S_noncop‖` via `shared_prime_bilinear_bound_windows`.
  have hSnoncop_le : ‖S_noncop‖ ≤ 65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩) := by
    have hX1 : 1 ≤ X := Nat.mul_pos hM1 hN₀1
    have hη1 : ∀ a : ℕ, ‖(η_Y a : ℂ)‖ ≤ 1 := fun a => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicBump_range _).1]
      exact (dyadicBump_range _).2
    have hαL : ∀ m : ℕ, ‖α_box m‖ ≤ L := fun m => by
      dsimp only [α_box]
      split_ifs with hm
      · have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
        dsimp only [α₁]
        rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_neg_I_mul hm_pos v, mul_one]
        have hμ1 : ‖((μ m : ℤ) : ℂ)‖ ≤ 1 := by
          rw [show ((μ m : ℤ) : ℂ) = (((μ m : ℤ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
          exact abs_moebius_le_one m
        have hr1 : ‖(roughInd z m : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (roughInd_nonneg z m)]
          exact roughInd_le_one z m
        have hξ1 : ‖ξ m‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
        have h12 : ‖((μ m : ℤ) : ℂ)‖ * ‖(roughInd z m : ℂ)‖ ≤ 1 :=
          (mul_le_mul hμ1 hr1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact ((mul_le_mul h12 hξ1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)).trans hL1
      · simpa using hL_pos.le
    have hβL : ∀ n : ℕ, ‖β_box n‖ ≤ L := fun n => by
      dsimp only [β_box]
      split_ifs with hn
      · have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
        dsimp only [β₁]
        split_ifs with hnN
        · rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_neg_I_mul hn_pos v, mul_one]
          have hcv : ‖(vaughanCV U n : ℂ)‖ ≤ L := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vaughanCV_nonneg U n)]
            exact (vaughanCV_le_log U n).trans
              (Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hnN))
          have hr1 : ‖(roughInd z n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (roughInd_nonneg z n)]
            exact roughInd_le_one z n
          have hξ1 : ‖ξ n‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
          have h12 : ‖(vaughanCV U n : ℂ)‖ * ‖(roughInd z n : ℂ)‖ ≤ L :=
            (mul_le_mul hcv hr1 (norm_nonneg _) hL_pos.le).trans_eq (mul_one L)
          exact (mul_le_mul h12 hξ1 (norm_nonneg _) hL_pos.le).trans_eq (mul_one L)
        · simpa using hL_pos.le
      · simpa using hL_pos.le
    have hsp := shared_prime_bilinear_bound_windows hk0 cfg (N := N) (X := X) (Y := Y) (sup_coeff := L)
      (η := fun a => (η_Y a : ℂ)) (α := α_box) (β := β_box) hsep hX1 hY_pos hY4 hL_pos.le hη1 hαL hβL
    have hX_le_N : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
    have hlog4X_le : Real.log (4 * (X : ℝ)) ≤ 2 * L :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog4N
    have hlog4X_nn : 0 ≤ Real.log (4 * (X : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
      linarith)
    calc ‖S_noncop‖
        ≤ 8192 * (X : ℝ) * Y * (Real.log (4 * (X : ℝ))) ^ 3 * L ^ 4 * Real.exp (-cfg.lam N ⟨0, hk0⟩) := hsp
      _ ≤ 8192 * (N : ℝ) * Y * (2 * L) ^ 3 * L ^ 4 * Real.exp (-cfg.lam N ⟨0, hk0⟩) := by
          have hpow3 : (Real.log (4 * (X : ℝ))) ^ 3 ≤ (2 * L) ^ 3 :=
            pow_le_pow_left₀ hlog4X_nn hlog4X_le 3
          gcongr
      _ = 65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩) := by ring
  -- Step 5: Exact identity `S_cop = (V_active cfg N : ℂ)^2 * (Q_Y_maj_coprime + Q_Y_min_coprime)`.
  have hScop_eq :
      S_cop = ((V_active cfg N : ℂ) ^ 2) *
        (Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀ Y evenCutoffPsi η_Y ξ v β₁ β₁ +
         Q_Y_min_coprime cfg N z M M' N₀ N₀' L A₀ Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁) := by
    have hV_ne : (V_active cfg N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV_pos.ne'
    have hcancel : ((V_active cfg N : ℂ) ^ 2) * ((V_active cfg N : ℂ)⁻¹ ^ 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hV_ne, one_pow]
    unfold Q_Y_maj_coprime Q_Y_min_coprime
    change S_cop = ((V_active cfg N : ℂ) ^ 2) *
      (((V_active cfg N : ℂ)⁻¹ ^ 2) * _ + ((V_active cfg N : ℂ)⁻¹ ^ 2) * _)
    rw [← mul_add, ← mul_assoc, hcancel, one_mul]
    -- Collapse `S_cop` from `A_Y ×ˢ A_Y` filter to nested `a ∈ A_Y`, `b ∈ A_Y.filter (Coprime a)`.
    have hScop_nest :
        S_cop = ∑ a ∈ A_Y, ∑ b ∈ A_Y.filter (fun b => Nat.Coprime a b), S_pair a b := by
      dsimp only [S_cop]
      rw [Finset.sum_filter (s := A_Y ×ˢ A_Y), Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact (Finset.sum_filter (s := A_Y) (p := fun b => Nat.Coprime a b) (f := S_pair a)).symm
    rw [hScop_nest, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hcop_ab : Nat.Coprime a b := (Finset.mem_filter.mp hb).2
    have ha_bounds := (Finset.mem_filter.mp ha).2
    have hb_bounds := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have ha_pos : 0 < a := by exact_mod_cast (show (0 : ℝ) < (a : ℝ) by linarith [ha_bounds.1])
    have hb_pos : 0 < b := by exact_mod_cast (show (0 : ℝ) < (b : ℝ) by linarith [hb_bounds.1])
    -- Expand `S_pair a b` over `(m, r, n, s) ∈ MF × MF × NF × NF`.
    have hSpair_exp :
        S_pair a b =
          ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
            (η_Y a : ℂ) * (η_Y b : ℂ) *
              α₁ m * starRingEnd ℂ (α₁ r) * β₁ n * starRingEnd ℂ (β₁ s) *
              (∑ u ∈ (Finset.Icc 1 N).filter (fun u =>
                  a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X),
                if m * n = N - a * u ∧ r * s = N - b * u then (1 : ℂ) else 0) := by
      dsimp only [S_pair]
      have hterm_u : ∀ u ∈ (Finset.Icc 1 N).filter (fun u =>
            a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X),
          B_coeff a u * starRingEnd ℂ (B_coeff b u) =
            ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
              if m * n = N - a * u ∧ r * s = N - b * u then
                α₁ m * starRingEnd ℂ (α₁ r) * β₁ n * starRingEnd ℂ (β₁ s)
              else 0 := by
        intro u hu
        have hcond := (Finset.mem_filter.mp hu).2
        rw [hBcoeff_eq a u hcond.1, hBcoeff_eq b u hcond.2.2.1, map_sum]
        simp_rw [map_sum]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : m * n = N - a * u
        · by_cases h2 : r * s = N - b * u
          · simp only [h1, h2, and_self, ↓reduceIte, map_mul]; ring
          · simp [h1, h2]
        · simp [h1]
      rw [Finset.sum_congr rfl hterm_u]
      -- Swap `∑ u` inside `∑ m, ∑ r, ∑ n, ∑ s`, and distribute `(η_Y a) * (η_Y b)`.
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hSpair_exp]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr =>
      Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => ?_
    have hmI := (Finset.mem_filter.mp hm).1
    have hrI := (Finset.mem_filter.mp hr).1
    have hnI := (Finset.mem_filter.mp hn).1
    have hsI := (Finset.mem_filter.mp hs).1
    have hmn_lt : m * n < N := hint_box m hmI n hnI
    have hrs_lt : r * s < N := hint_box r hrI s hsI
    have hmn_pos : 0 < m * n := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hmI).1; omega)
      (by have := (Finset.mem_Ioc.mp hnI).1; omega)
    have hrs_pos : 0 < r * s := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hrI).1; omega)
      (by have := (Finset.mem_Ioc.mp hsI).1; omega)
    have hmn_4X : m * n ≤ 4 * X := by
      have h1 : m ≤ 2 * M := (Finset.mem_Ioc.mp hmI).2.trans hM'2M
      have h2 : n ≤ 2 * N₀ := (Finset.mem_Ioc.mp hnI).2.trans hN₀'2N₀
      calc m * n ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul h1 h2
        _ = 4 * X := by dsimp only [X]; ring
    have hrs_4X : r * s ≤ 4 * X := by
      have h1 : r ≤ 2 * M := (Finset.mem_Ioc.mp hrI).2.trans hM'2M
      have h2 : s ≤ 2 * N₀ := (Finset.mem_Ioc.mp hsI).2.trans hN₀'2N₀
      calc r * s ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul h1 h2
        _ = 4 * X := by dsimp only [X]; ring
    -- Evaluate the inner `u`-sum using `reflected_det_eq_iff` + `H_maj_add_H_min`.
    have hu_sum :
        (∑ u ∈ (Finset.Icc 1 N).filter (fun u =>
            a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X),
          if m * n = N - a * u ∧ r * s = N - b * u then (1 : ℂ) else 0) =
        if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
          H_maj L A₀ Y evenCutoffPsi (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b +
          H_min L A₀ Y evenCutoffPsi (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
        else 0 := by
      have hdet_iff := reflected_det_eq_iff hcop_ab ha_pos hb_pos hmn_lt hrs_lt
      have hstep1 :
          (∑ u ∈ (Finset.Icc 1 N).filter (fun u =>
              a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X),
            if m * n = N - a * u ∧ r * s = N - b * u then (1 : ℂ) else 0) =
          if (b : ℤ) * (m * n) - (a : ℤ) * (r * s) = (N : ℤ) * ((b : ℤ) - (a : ℤ)) then 1 else 0 := by
        by_cases hdet : (b : ℤ) * (m * n) - (a : ℤ) * (r * s) = (N : ℤ) * ((b : ℤ) - (a : ℤ))
        · rw [ite_eq_left hdet]
          obtain ⟨ha_dvd, hb_dvd, hq_eq⟩ := hdet_iff.mpr hdet
          set u₀ := (N - m * n) / a
          have hau₀ : a * u₀ = N - m * n := Nat.mul_div_cancel' ha_dvd
          have hbu₀ : b * u₀ = N - r * s := by rw [hq_eq]; exact Nat.mul_div_cancel' hb_dvd
          have hu₀_pos : 1 ≤ u₀ := by
            have : 0 < a * u₀ := by omega
            exact Nat.pos_of_mul_pos_left this
          have hu₀_leN : u₀ ≤ N := by
            have : u₀ ≤ a * u₀ := Nat.le_mul_of_pos_left u₀ ha_pos
            omega
          have hu₀_mem : u₀ ∈ (Finset.Icc 1 N).filter (fun u =>
              a * u < N ∧ N - a * u ≤ 4 * X ∧ b * u < N ∧ N - b * u ≤ 4 * X) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu₀_pos, hu₀_leN⟩,
              by omega, by omega, by omega, by omega⟩
          rw [Finset.sum_eq_single u₀]
          · rw [ite_eq_left ⟨by omega, by omega⟩]
          · intro u _ hne
            have hnot : ¬ (m * n = N - a * u ∧ r * s = N - b * u) := by
              rintro ⟨h1, _⟩
              have : a * u = N - m * n := by omega
              exact hne (by dsimp only [u₀]; rw [← this, Nat.mul_div_cancel_left u ha_pos])
            rw [ite_eq_right hnot]
          · intro hnot; exact absurd hu₀_mem hnot
        · rw [ite_eq_right hdet]
          refine Finset.sum_eq_zero fun u hu => ?_
          have hcond := (Finset.mem_filter.mp hu).2
          have hnot : ¬ (m * n = N - a * u ∧ r * s = N - b * u) := by
            rintro ⟨h1, h2⟩
            have hau : a * u = N - m * n := by omega
            have hbu : b * u = N - r * s := by omega
            have ha_dvd : a ∣ N - m * n := ⟨u, hau.symm⟩
            have hb_dvd : b ∣ N - r * s := ⟨u, hbu.symm⟩
            have hq : (N - m * n) / a = (N - r * s) / b := by
              rw [← hau, ← hbu, Nat.mul_div_cancel_left u ha_pos, Nat.mul_div_cancel_left u hb_pos]
            exact hdet (hdet_iff.mp ⟨ha_dvd, hb_dvd, hq⟩)
          rw [ite_eq_right hnot]
      rw [hstep1]
      set t : ℤ := (b : ℤ) * m * n - (a : ℤ) * r * s
      have ht_eq : (b : ℤ) * (m * n) - (a : ℤ) * (r * s) = t := by dsimp only [t]; ring
      rw [ht_eq]
      by_cases hNdvd : (N : ℤ) ∣ t
      · rw [ite_eq_left hNdvd, H_maj_add_H_min (L_val := L) (A₀ := A₀) hY_pos
          (fun _ hx => evenCutoffPsi_eq_one_on hx)
          (by exact_mod_cast ha_bounds.1) (by exact_mod_cast ha_bounds.2)
          (by exact_mod_cast hb_bounds.1) (by exact_mod_cast hb_bounds.2)]
        have hiff : t = (N : ℤ) * ((b : ℤ) - (a : ℤ)) ↔ t / (N : ℤ) = (b : ℤ) - (a : ℤ) := by
          have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN_pos.ne'
          constructor
          · intro h; rw [h, Int.mul_ediv_cancel_left _ hN0]
          · intro h; rw [← h, Int.mul_ediv_cancel' hNdvd]
        simp only [hiff]
      · rw [ite_eq_right hNdvd, ite_eq_right (fun h => hNdvd ⟨(b : ℤ) - (a : ℤ), h⟩)]
    rw [hu_sum]
    split_ifs
    · dsimp only [α₁]; ring
    · simp
  have hScop_norm :
      ‖S_cop‖ ≤ (V_active cfg N) ^ 2 *
        (‖Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀ Y evenCutoffPsi η_Y ξ v β₁ β₁‖ +
         ‖Q_Y_min_coprime cfg N z M M' N₀ N₀' L A₀ Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖) := by
    rw [hScop_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV_pos]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
  -- Combine Steps 1–5!
  rw [hT_eq_Bu]
  calc ‖∑ u ∈ U_primes, B_u u‖ ^ 2
      ≤ ((2 * Real.log 4 + 2) * ((N : ℝ) / Y) / Real.log ((N : ℝ) / Y)) *
          ∑ u ∈ U_primes, ‖B_u u‖ ^ 2 := hCS_base
    _ ≤ ((4 * Real.log 4 + 4) * (N : ℝ) / (Y * L)) *
          ∑ u ∈ Finset.Icc 1 N, ‖B_u u‖ ^ 2 :=
        mul_le_mul hcheb_le hsum_drop (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity)
    _ ≤ ((4 * Real.log 4 + 4) * (N : ℝ) / (Y * L)) * (‖S_cop‖ + ‖S_noncop‖) :=
        mul_le_mul_of_nonneg_left hsum_le_norms
          (by have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity)
    _ ≤ ((4 * Real.log 4 + 4) * (N : ℝ) / (Y * L)) *
          ((V_active cfg N) ^ 2 *
            (‖Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀ Y evenCutoffPsi η_Y ξ v β₁ β₁‖ +
             ‖Q_Y_min_coprime cfg N z M M' N₀ N₀' L A₀ Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖) +
           65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩)) :=
        mul_le_mul_of_nonneg_left (add_le_add hScop_norm hSnoncop_le)
          (by have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity)

/-! ### Step 3.6: Complete Type II Bound `typeII_T3_bound` (Eq. `(5.8)`) -/

/-- **Type II Bilinear Bound (Eq. `(5.8)`) under `QRH σ₀`**:
for every certified `p : ParamSet`, matching `cfg : WindowConfig p.k`, modulus `q₁ > 0`,
`0 < η ≤ 1 / 10`, and smooth interior weight `w ∈ C_c^∞([η/2, 1 - η/2])` (`0 ≤ w ≤ 1`),
there exists `C₃ > 0` such that eventually for even `N` and uniformly over all admissible
residue classes `a₀ [MOD q₁]`:
`|T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w| ≤ C₃ * N * (log N)^(-1 - p.deltaStar)`. -/
theorem typeII_T3_bound {σ₀ η : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k)
    (hcfg_α_lo : ∀ i, (p.α : ℝ) ≤ cfg.α i)
    (hcfg_α_hi : ∀ i, cfg.α i < (p.β : ℝ))
    (hcfg_c : ∀ i, cfg.c i ≤ (p.c_max : ℝ))
    (hcfg_rsep : (p.r_sep : ℝ) ≤ cfg.r_sep)
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {w : ℝ → ℝ} (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) :
    let δ₁ : ℝ := (1 - (1 + σ₀) / 2) / 20
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
    ∃ C₃ > 0, ∀ᶠ N : ℕ in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w| ≤
        C₃ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-1 - (p.deltaStar : ℝ)) := by
  intro δ₁ U_V z_N
  have hk0 : 0 < p.k := by have := p.hk; omega
  have : NeZero q₁ := ⟨by omega⟩
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith [hQRH.2.1]
  have hδ₁_le_half : δ₁ ≤ 1 / 4 := by dsimp only [δ₁]; linarith [hQRH.1]
  set δ₁' : ℝ := δ₁ / 2
  have hδ₁'_pos : 0 < δ₁' := half_pos hδ₁_pos
  have hδ₁'_le : δ₁' ≤ 1 / 4 := by dsimp only [δ₁']; linarith
  have hα_pos : (0 : ℝ) < (p.α : ℝ) := Rat.cast_pos.mpr p.hα_pos
  have hβ_pos : (0 : ℝ) < (p.β : ℝ) := Rat.cast_pos.mpr p.β_pos
  have hζ_pos : (0 : ℝ) < (p.ζ : ℝ) := Rat.cast_pos.mpr (lt_trans p.β_pos p.hβ_lt_ζ)
  have hζ_lt1 : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  have hE₀_pos : (0 : ℝ) < (p.E₀ : ℝ) := Rat.cast_pos.mpr p.E₀_pos
  -- Invoke Major Arc Proposition 4.1 (coprime variant) and Minor Arc Per-Box Engine.
  obtain ⟨C_maj, N_maj, hCmaj_pos, hMaj⟩ :=
    major_arc_proposition_4_1_coprime hQRH p cfg (hcfg_α_lo ⟨0, hk0⟩) q₁ hq₁
      (C_β := 1) (δ₁ := δ₁') (C_ψ := 6) (A := (p.E₀ : ℝ) + 10)
      zero_le_one hδ₁'_pos hδ₁'_le (by linarith)
      evenCutoffPsi_contDiff evenCutoffPsi_support_subset
      dyadicBump_contDiff dyadicBump_support_subset
  obtain ⟨N_min, C_min, hCmin_pos, hMin⟩ :=
    minor_arc_per_box_bound p cfg hcfg_α_lo hcfg_α_hi hcfg_c hcfg_rsep
      (δ₁ := δ₁') (c_box := η / 8) (C_psi := 6) hδ₁'_pos (by linarith) (by norm_num)
      (evenCutoffPsi_contDiff.of_le (by simp)) evenCutoffPsi_even
      evenCutoffPsi_range (fun _ hx => evenCutoffPsi_eq_zero_of_abs_gt hx)
  -- Collect all eventual thresholds in `atTop`.
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN_pow_top : ∀ {θ : ℝ}, 0 < θ → Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
    fun hθ => (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hev_log4N : ∀ᶠ N : ℕ in atTop, Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (Real.log 4)),
        Filter.eventually_ge_atTop (1 : ℕ)] with N hL hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [Real.log_mul (by norm_num) hN_pos.ne']; linarith
  have hev_clam : ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin p.k, cfg.c i * cfg.lam N i ≤ (1 / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
    rw [Filter.eventually_all]
    intro i
    have hdiff : 0 < (p.β : ℝ) - cfg.α i := sub_pos.mpr (hcfg_α_hi i)
    let const_i : ℝ := if cfg.isConfigA then cfg.c i else cfg.c i * cfg.r_sep ^ (i : ℕ)
    have htend : Tendsto (fun N : ℕ => (p.k : ℝ) * const_i * (Real.log (N : ℝ)) ^ (-((p.β : ℝ) - cfg.α i)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hdiff).comp hlog_top).const_mul ((p.k : ℝ) * const_i)
    filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop 1),
        htend.eventually (Iio_mem_nhds zero_lt_one)] with N hL1 hlt
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hk_posR : (0 : ℝ) < (p.k : ℝ) := by exact_mod_cast hk0
    have hmul : cfg.c i * cfg.lam N i =
        (const_i * (Real.log (N : ℝ)) ^ (-((p.β : ℝ) - cfg.α i))) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
      unfold WindowConfig.lam
      dsimp only [const_i]
      have hpow : (Real.log (N : ℝ)) ^ (-((p.β : ℝ) - cfg.α i)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) =
          (Real.log (N : ℝ)) ^ (cfg.α i) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      split_ifs
      · rw [mul_assoc, hpow]
      · rw [mul_assoc, hpow]; ring
    rw [hmul]
    have hcoeff : const_i * (Real.log (N : ℝ)) ^ (-((p.β : ℝ) - cfg.α i)) ≤ 1 / (p.k : ℝ) := by
      rw [le_div_iff₀ hk_posR]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hL_pos.le _)
  have hev_lam0_ge4 : ∀ᶠ N : ℕ in atTop, 4 ≤ Real.exp (cfg.lam N ⟨0, hk0⟩) := by
    have ht : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (p.α : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop hα_pos).comp hlog_top
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop 1),
        ht.eventually (Filter.eventually_ge_atTop (Real.log 4))] with N hL1 hge
    have hlam := (Real.rpow_le_rpow_of_exponent_le hL1 (hcfg_α_lo ⟨0, hk0⟩)).trans
      (cfg.lam_ge_log_rpow hL1 ⟨0, hk0⟩)
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (cfg.lam N ⟨0, hk0⟩) := Real.exp_le_exp.mpr (hge.trans hlam)
  have hev_U : ∀ᶠ N : ℕ in atTop,
      4 ≤ U_V N ∧ (N : ℝ) ^ δ₁' + 1 ≤ (U_V N : ℝ) ∧ U_V N * U_V N < N := by
    have h1 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ δ₁ :=
      (hN_pow_top hδ₁_pos).eventually (Filter.eventually_ge_atTop 4)
    have h2 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ δ₁' :=
      (hN_pow_top hδ₁'_pos).eventually (Filter.eventually_ge_atTop 2)
    have h3 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < (N : ℝ) ^ (1 - 2 * δ₁) :=
      (hN_pow_top (by linarith : 0 < 1 - 2 * δ₁)).eventually (Filter.eventually_gt_atTop 1)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), h1, h2, h3] with N hN1 h4 h2' h1'
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hU4 : 4 ≤ U_V N := Nat.le_floor h4
    have hsq_eq : (N : ℝ) ^ δ₁ = (N : ℝ) ^ δ₁' * (N : ℝ) ^ δ₁' := by
      rw [← Real.rpow_add hN_pos]; congr 1; dsimp only [δ₁']; ring
    have hU_ge : (N : ℝ) ^ δ₁' + 1 ≤ (U_V N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ δ₁)
      have h2x : (N : ℝ) ^ δ₁' + 2 ≤ (N : ℝ) ^ δ₁ := by
        rw [hsq_eq]; nlinarith
      dsimp only [U_V]; linarith
    have hU_sq : U_V N * U_V N < N := by
      have hfl : (U_V N : ℝ) ≤ (N : ℝ) ^ δ₁ := Nat.floor_le (by positivity)
      have hpow : ((N : ℝ) ^ δ₁) ^ 2 < (N : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le]
        have hmul : (N : ℝ) ^ (δ₁ * 2) * (N : ℝ) ^ (1 - 2 * δ₁) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; ring_nf; exact Real.rpow_one _
        calc (N : ℝ) ^ (δ₁ * 2) = (N : ℝ) ^ (δ₁ * 2) * 1 := (mul_one _).symm
          _ < (N : ℝ) ^ (δ₁ * 2) * (N : ℝ) ^ (1 - 2 * δ₁) :=
              mul_lt_mul_of_pos_left h1' (Real.rpow_pos_of_pos hN_pos _)
          _ = (N : ℝ) := hmul
      have hR : ((U_V N * U_V N : ℕ) : ℝ) < (N : ℝ) := by
        rw [Nat.cast_mul, ← sq]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2).trans_lt hpow
      exact_mod_cast hR
    exact ⟨hU4, hU_ge, hU_sq⟩
  have hev_SA : ∀ᶠ N : ℕ in atTop,
      cfg.activeScaleUpper N < (N : ℝ) ^ (min (δ₁' / 4) (1 / 4 : ℝ)) ∧
      (cfg.activeScaleUpper N) ^ 2 < (η / 4) * (N : ℝ) ∧
      2 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hδ_sc : 0 < min (δ₁' / 4) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
    have h1 := WindowConfig.eventually_activeScaleUpper_lt_rpow cfg hδ_sc
    have h2 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 2 : ℝ) < (η / 4) * (N : ℝ) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 4)),
          Filter.eventually_ge_atTop (1 : ℕ)] with N hlt hN1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hpow : (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) := by
        rw [← Real.rpow_add_one hN_pos.ne']; congr 1; norm_num
      rw [hpow]
      exact mul_lt_mul_of_pos_right hlt hN_pos
    have h3 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
      (hN_pow_top (by norm_num : (0 : ℝ) < 3 / 4)).eventually (Filter.eventually_ge_atTop 2)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), h1, h2, h3] with N hN1 hSA hhalf h2'
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hSA_nn : 0 ≤ cfg.activeScaleUpper N := by
      unfold WindowConfig.activeScaleUpper; exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hSA_14 : cfg.activeScaleUpper N < (N : ℝ) ^ (1 / 4 : ℝ) :=
      hSA.trans_le (Real.rpow_le_rpow_of_exponent_le hN_ge1 (min_le_right _ _))
    have hsq : (cfg.activeScaleUpper N) ^ 2 < (η / 4) * (N : ℝ) := by
      calc (cfg.activeScaleUpper N) ^ 2
          ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hSA_nn hSA_14.le 2
        _ = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
        _ < (η / 4) * (N : ℝ) := hhalf
    exact ⟨hSA, hsq, h2'⟩
  have hev_z_err : ∀ᶠ N : ℕ in atTop,
      1 ≤ z_N N ∧ 8 * (Real.log (N : ℝ)) ^ 3 / (z_N N : ℝ) ≤ (Real.log (N : ℝ)) ^ (-2 : ℝ) := by
    obtain ⟨L_z, _, hLz⟩ := poly_mul_exp_neg_le_rpow
      (C_coef := 16) (p_exp := 3) (c_dec := 1) (α_dec := (p.ζ : ℝ)) (target := -2)
      (by norm_num) zero_lt_one hζ_pos
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (max L_z 2)),
        ((tendsto_rpow_atTop hζ_pos).comp hlog_top).eventually (Filter.eventually_ge_atTop (Real.log 4))]
      with N hL hζ4
    have hL_ge : L_z ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hL
    have hexp4 : 4 ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) := by
      calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) := Real.exp_le_exp.mpr hζ4
    have hz_ge_half : (1 / 2 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) ≤ (z_N N : ℝ) := by
      have hfl := Nat.lt_floor_add_one (Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)))
      dsimp only [z_N]; linarith
    have hz1 : 1 ≤ z_N N := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    have hdec := hLz (Real.log (N : ℝ)) hL_ge
    rw [neg_mul, one_mul, Real.exp_neg] at hdec
    have hL3 : (Real.log (N : ℝ)) ^ (3 : ℕ) = (Real.log (N : ℝ)) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    have hL_nn : 0 ≤ Real.log (N : ℝ) := by linarith [le_max_right L_z 2]
    refine ⟨hz1, ?_⟩
    calc 8 * (Real.log (N : ℝ)) ^ 3 / (z_N N : ℝ)
        ≤ 8 * (Real.log (N : ℝ)) ^ 3 / ((1 / 2 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge_half
      _ = 16 * (Real.log (N : ℝ)) ^ (3 : ℝ) * (Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)))⁻¹ := by
          rw [hL3]; ring
      _ ≤ (Real.log (N : ℝ)) ^ (-2 : ℝ) := hdec
  have hev_noncop : ∀ᶠ N : ℕ in atTop,
      65536 * (Real.log (N : ℝ)) ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩) ≤
        (Real.log (N : ℝ)) ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
    obtain ⟨L_nc, _, hLnc⟩ := poly_mul_exp_neg_le_rpow
      (C_coef := 65536) (p_exp := 7) (c_dec := 1) (α_dec := (p.α : ℝ))
      (target := 2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) (by norm_num) zero_lt_one hα_pos
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (max L_nc 2))] with N hL
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith [le_max_right L_nc 2]
    have hlam0 : (Real.log (N : ℝ)) ^ (p.α : ℝ) ≤ cfg.lam N ⟨0, hk0⟩ :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (hcfg_α_lo ⟨0, hk0⟩)).trans (cfg.lam_ge_log_rpow hL1 ⟨0, hk0⟩)
    have hL7 : (Real.log (N : ℝ)) ^ (7 : ℕ) = (Real.log (N : ℝ)) ^ (7 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    calc 65536 * (Real.log (N : ℝ)) ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩)
        ≤ 65536 * (Real.log (N : ℝ)) ^ (7 : ℝ) * Real.exp (-1 * (Real.log (N : ℝ)) ^ (p.α : ℝ)) := by
          rw [hL7, neg_mul, one_mul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlam0))
            (by positivity)
      _ ≤ (Real.log (N : ℝ)) ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) :=
          hLnc (Real.log (N : ℝ)) (le_trans (le_max_left _ _) hL)
  -- Assemble the explicit final constant `C₃ > 0`.
  set ρ : ℝ := 1 + η / 10
  set C_box : ℝ := (1 / Real.log ρ + 1) * ((⌊Real.log (2 * ρ ^ 2 / η) / Real.log ρ⌋₊ : ℝ) + 1)
  set C_V : ℝ := (2 : ℝ) ^ p.k * cfg.windowConstant
  set C_S : ℝ := C_V ^ 2 * (C_maj + C_min) + 1
  set C_Y : ℝ := Real.sqrt ((4 * Real.log 4 + 4) * C_S)
  set C_J : ℝ := 1 / Real.log 2 + 2
  set C_char : ℝ := (Fintype.card (DirichletCharacter ℂ q₁) : ℝ) / (Nat.totient q₁ : ℝ)
  set C_main : ℝ := C_box * ((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y) +
    mellinDecayConst w 3 / (2 * Real.pi))
  set C₃ : ℝ := C_char * C_main + 1
  have hC₃_pos : 0 < C₃ := by
    have hlogρ : 0 < Real.log ρ := Real.log_pos (by dsimp only [ρ]; linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCbox_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
    have hCJ_nn : 0 ≤ C_J := by dsimp only [C_J]; positivity
    have hCY_nn : 0 ≤ C_Y := Real.sqrt_nonneg _
    have hCmain_nn : 0 ≤ C_main := by
      dsimp only [C_main]
      have h2 := mellinDecayConst_nonneg w 2
      have h3 := mellinDecayConst_nonneg w 3
      have hpi := Real.pi_pos
      positivity
    have hCchar_nn : 0 ≤ C_char := by dsimp only [C_char]; positivity
    dsimp only [C₃]
    linarith [mul_nonneg hCchar_nn hCmain_nn]
  refine ⟨C₃, hC₃_pos, ?_⟩
  -- Pass from `atTop` to `evenAtTop`.
  refine Filter.Eventually.filter_mono inf_le_left ?_
  filter_upwards [Filter.eventually_ge_atTop (max (max N_maj N_min) 4),
      hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      hev_log4N,
      WindowConfig.eventually_windowsSeparated cfg,
      eventually_window_harmonic_bounds cfg,
      hev_clam, hev_lam0_ge4, hev_U, hev_SA, hev_z_err, hev_noncop] with
    N hN_thr hL2 hlog4N hsep hharm hclam hlam0_4 hU_all hSA_all hz_err hnoncop_dec
  have hN_maj : N_maj ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_thr
  have hN_min : N_min ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_thr
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN_thr
  have hN1 : 1 ≤ N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set L : ℝ := Real.log (N : ℝ)
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  -- Harmonic product bounds: `0 < V_active cfg N ≤ C_V`.
  have hV_pos : 0 < V_active cfg N := by
    unfold V_active
    refine Finset.prod_pos fun i _ => ?_
    have hlo := (hharm i).1
    have hlogc := Real.log_pos (cfg.hc i)
    dsimp only [V_window]; linarith
  have hV_le : V_active cfg N ≤ C_V := by
    unfold V_active
    calc ∏ i : Fin p.k, V_window cfg N i
        ≤ ∏ i : Fin p.k, (2 * Real.log (cfg.c i)) :=
          Finset.prod_le_prod₀ (fun i _ => V_window_nonneg cfg N i) (fun i _ => (hharm i).2.1)
      _ = C_V := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rfl
  -- Exponent comparisons valid for all `p : ParamSet`.
  have hdelta_lt1 : (p.deltaStar : ℝ) < 1 := by
    have hq : p.deltaStar < 1 :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith [p.β_pos])
    exact_mod_cast hq
  have hT3_exp_le : (p.T3Exponent : ℝ) ≤ -1 - (p.deltaStar : ℝ) := by
    have hq : p.T3Exponent ≤ -1 - p.deltaStar := by
      rw [p.T3Exponent_eq]
      have hle : p.deltaStar ≤ (p.E₀ - p.E₀Req) / 2 := min_le_right _ _
      linarith
    exact_mod_cast hq
  have hT3_exp_eq : (1 : ℝ) + (p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2 = (p.T3Exponent : ℝ) := by
    unfold ParamSet.T3Exponent; push_cast; ring
  have hneg2_le : (-2 : ℝ) ≤ -1 - (p.deltaStar : ℝ) := by linarith
  -- Uniform bound on `‖T3_char cfg N (z_N N) (U_V N) q₁ w ξ‖` for ALL `ξ : DirichletCharacter ℂ q₁`!
  have hchar_bound : ∀ ξ : DirichletCharacter ℂ q₁,
      ‖T3_char cfg N (z_N N) (U_V N) q₁ w ξ‖ ≤
        C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by
    intro ξ
    obtain ⟨Boxes, boxM, boxM', hBoxes_card, hBox_props, hbox_eq⟩ :=
      fine_box_decomposition cfg hη0 hη1 hL1 hU_all.1 hU_all.2.1 hU_all.2.2 hw_supp ξ
    rw [hbox_eq]
    have hper_box : ∀ b ∈ Boxes,
        ‖∑ d ∈ (Finset.Ioc (boxM b.1) (boxM' b.1)).filter (fun d => Nat.Coprime d N),
          ∑ r ∈ (Finset.Ioc (boxM b.2) (boxM' b.2)).filter (fun r => Nat.Coprime r N),
            (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
              (((μ d : ℤ) : ℂ) * (roughInd (z_N N) d : ℂ) * ξ d) *
              ((vaughanCV (U_V N) r : ℂ) * (roughInd (z_N N) r : ℂ) * ξ r) *
              (G_k cfg N (N - d * r) : ℂ)‖ ≤
          ((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) *
            (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) +
          (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ) := by
      intro b hb
      obtain ⟨hM_lo, hMM', hM'2M, hN₀_lo, hN₀N₀', hN₀'2N₀, hMN_le, hMN_lb, hint_b⟩ := hBox_props b hb
      have hM1 : 1 ≤ boxM b.1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ₁' := Real.one_le_rpow (by exact_mod_cast hN1) hδ₁'_pos.le
        exact_mod_cast (h1.trans hM_lo)
      have hN₀1 : 1 ≤ boxM b.2 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ₁' := Real.one_le_rpow (by exact_mod_cast hN1) hδ₁'_pos.le
        exact_mod_cast (h1.trans hN₀_lo)
      -- Bound `‖T_box ... v‖` uniformly for `|v| ≤ L ^ 10`.
      have hTbox_le : ∀ v : ℝ, |v| ≤ L ^ 10 →
          ‖T_box cfg N (z_N N) (U_V N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁ ξ v‖ ≤
            (C_J * C_Y) * (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) := by
        intro v hv
        obtain ⟨hJ_card, hT_dyad⟩ :=
          dyadic_scale_T_box_eq hk0 cfg hsep hlam0_4 hL1 hβ_pos.le hclam ξ v
        rw [hT_dyad]
        have hper_Y : ∀ j ∈ dyadicScales hk0 cfg N,
            ‖T_box_Y cfg N (z_N N) (U_V N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
              ((2 : ℝ) ^ j) ξ v‖ ≤
              C_Y * (N : ℝ) * L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) := by
          intro j hj
          set Y : ℝ := (2 : ℝ) ^ j
          have ⟨hY_lo, hY_hi⟩ := (Finset.mem_filter.mp hj).2
          have hY_ge1 : 1 ≤ Y := by linarith
          have hY_pos : 0 < Y := by linarith
          have hY_lt_min : Y < (N : ℝ) ^ (min (δ₁' / 4) (1 / 4 : ℝ)) := lt_of_le_of_lt hY_hi hSA_all.1
          have hY4 : Y ^ 4 ≤ 4 * ((boxM b.1 * boxM b.2 : ℕ) : ℝ) := by
            have hY_δ : Y < (N : ℝ) ^ (δ₁' / 4) :=
              hY_lt_min.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (min_le_left _ _))
            have h1 : Y ^ 4 ≤ (N : ℝ) ^ δ₁' := by
              calc Y ^ 4 ≤ ((N : ℝ) ^ (δ₁' / 4)) ^ 4 := pow_le_pow_left₀ hY_pos.le hY_δ.le 4
                _ = ((N : ℝ) ^ (δ₁' / 4)) ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
                _ = (N : ℝ) ^ δ₁' := by rw [← Real.rpow_mul hN_posR.le]; congr 1; ring
            have h2 : (boxM b.1 : ℝ) ≤ ((boxM b.1 * boxM b.2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_mul_of_pos_right (boxM b.1) hN₀1
            linarith
          have hY_14 : Y < (N : ℝ) ^ (1 / 4 : ℝ) :=
            hY_lt_min.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (min_le_right _ _))
          have hNY_ge34 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) / Y := by
            rw [le_div_iff₀ hY_pos]
            calc (N : ℝ) ^ (3 / 4 : ℝ) * Y
                ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_left hY_14.le (by positivity)
              _ = (N : ℝ) := by rw [← Real.rpow_add hN_posR]; norm_num
          have hNY_ge2 : 2 ≤ (N : ℝ) / Y := hSA_all.2.2.trans hNY_ge34
          have hlogNY : (1 / 2 : ℝ) * L ≤ Real.log ((N : ℝ) / Y) := by
            have h1 := Real.log_le_log (by positivity) hNY_ge34
            rw [Real.log_rpow hN_posR] at h1
            linarith
          have hsq := single_scale_sq_bound hk0 cfg (z := z_N N) (U := U_V N) (A₀ := (p.A₀ : ℝ)) hN1 hL1 hlog4N
            hM1 hM'2M hN₀1 hN₀'2N₀ hMN_le hsep hV_pos hY_ge1 hY4 hNY_ge2 hlogNY
            (fun d hd r hr => (hint_b d hd r hr).1) ξ v
          dsimp only at hsq
          set α₁ : ℕ → ℂ := fun m =>
            ((μ m : ℤ) : ℂ) * (roughInd (z_N N) m : ℂ) * ξ m * (m : ℂ) ^ (-Complex.I * (v : ℂ))
          set β₁ : ℕ → ℂ := fun n =>
            if n ≤ N then (vaughanCV (U_V N) n : ℂ) * (roughInd (z_N N) n : ℂ) * ξ n *
              (n : ℂ) ^ (-Complex.I * (v : ℂ)) else 0
          set η_Y : ℕ → ℝ := fun a => dyadicBump ((a : ℝ) / Y)
          have hα₁_le : ∀ m : ℕ, ‖α₁ m‖ ≤ roughInd (z_N N) m := fun m => by
            by_cases hm0 : m = 0
            · subst hm0
              have hnr : ¬ isRough (z_N N) 0 := fun h => (lt_irrefl 0) h.1
              simp [α₁, roughInd, hnr]
            · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
              dsimp only [α₁]
              rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_neg_I_mul hm_pos v, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (roughInd_nonneg _ _)]
              have hμ1 : ‖((μ m : ℤ) : ℂ)‖ ≤ 1 := by
                rw [show ((μ m : ℤ) : ℂ) = (((μ m : ℤ) : ℝ) : ℂ) by push_cast; rfl,
                  Complex.norm_real, Real.norm_eq_abs]
                exact abs_moebius_le_one m
              have hξ1 : ‖ξ m‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
              calc ‖((μ m : ℤ) : ℂ)‖ * roughInd (z_N N) m * ‖ξ m‖
                  ≤ 1 * roughInd (z_N N) m * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hμ1 (roughInd_nonneg _ _)) hξ1
                      (norm_nonneg _) (by linarith [roughInd_nonneg (z_N N) m])
                _ = roughInd (z_N N) m := by ring
          have hβ₁_le : ∀ n : ℕ, ‖β₁ n‖ ≤ L * roughInd (z_N N) n := fun n => by
            dsimp only [β₁]
            split_ifs with hnN
            · by_cases hn0 : n = 0
              · subst hn0
                have hnr : ¬ isRough (z_N N) 0 := fun h => (lt_irrefl 0) h.1
                simp [roughInd, hnr]
              · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
                rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_neg_I_mul hn_pos v, mul_one,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vaughanCV_nonneg _ _),
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (roughInd_nonneg _ _)]
                have hcv : vaughanCV (U_V N) n ≤ L :=
                  (vaughanCV_le_log (U_V N) n).trans
                    (Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hnN))
                have hξ1 : ‖ξ n‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
                calc vaughanCV (U_V N) n * roughInd (z_N N) n * ‖ξ n‖
                    ≤ L * roughInd (z_N N) n * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_right hcv (roughInd_nonneg _ _)) hξ1
                        (norm_nonneg _) (mul_nonneg hL_pos.le (roughInd_nonneg _ _))
                  _ = L * roughInd (z_N N) n := mul_one _
            · rw [norm_zero]; exact mul_nonneg hL_pos.le (roughInd_nonneg _ _)
          have hβ₁_L1 : ∀ n : ℕ, ‖β₁ n‖ ≤ L ^ (1 : ℝ) := fun n => by
            rw [Real.rpow_one]
            exact (hβ₁_le n).trans (mul_le_of_le_one_right hL_pos.le (roughInd_le_one _ _))
          -- Major Arc bound.
          have hQmaj_le :
              ‖Q_Y_maj_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                L (p.A₀ : ℝ) Y evenCutoffPsi η_Y ξ v β₁ β₁‖ ≤
                C_maj * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
            have h1 := hMaj N hN_maj (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2)
              hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le Y hY_lo hY_hi ξ v hv β₁ β₁ hβ₁_L1 hβ₁_L1
            have hexp : -((p.E₀ : ℝ) + 10) ≤ 2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ) := by linarith
            have hpow : L ^ (-((p.E₀ : ℝ) + 10)) ≤ L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hL1 hexp
            exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
          -- Minor Arc bound.
          have hQmin_le :
              ‖Q_Y_min_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2)
                L (p.A₀ : ℝ) Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖ ≤
                C_min * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
            have hcbox : (η / 8) * (N : ℝ) ≤ Y * (boxM b.1 : ℝ) * (boxM b.2 : ℝ) := by
              calc (η / 8) * (N : ℝ) ≤ (boxM b.1 : ℝ) * (boxM b.2 : ℝ) := hMN_lb
                _ ≤ Y * ((boxM b.1 : ℝ) * (boxM b.2 : ℝ)) :=
                    le_mul_of_one_le_left (by positivity) hY_ge1
                _ = Y * (boxM b.1 : ℝ) * (boxM b.2 : ℝ) := by ring
            have hη_bdd : ∀ a : ℕ, |η_Y a| ≤ 1 := fun a => by
              dsimp only [η_Y]
              rw [abs_of_nonneg (dyadicBump_range _).1]
              exact (dyadicBump_range _).2
            have hη_supp : ∀ a : ℕ, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y := fun a ha => by
              have hmem := dyadicBump_support_subset (Function.mem_support.mpr ha)
              exact ⟨by have := (le_div_iff₀ hY_pos).mp hmem.1; linarith,
                (div_le_iff₀ hY_pos).mp hmem.2⟩
            have h1 := hMin N (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) Y α₁ α₁ β₁ β₁ η_Y
              hN_min hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le hcbox hY_lo hY_hi
              hη_bdd hη_supp hα₁_le hα₁_le hβ₁_le hβ₁_le
            have hMN_R : (boxM b.1 : ℝ) * (boxM b.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
            refine h1.trans ?_
            have hnn : 0 ≤ Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) :=
              mul_nonneg hY_pos.le (Real.rpow_nonneg hL_pos.le _)
            calc C_min * ((boxM b.1 : ℝ) * (boxM b.2 : ℝ)) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ))
                = (C_min * ((boxM b.1 : ℝ) * (boxM b.2 : ℝ))) * (Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ))) := by ring
              _ ≤ (C_min * (N : ℝ)) * (Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ))) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN_R hCmin_pos.le) hnn
              _ = C_min * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by ring
          -- Combine Major + Minor + Shared-prime inside `hsq`, cancel `Y`, and take square roots.
          have hS_tot :
              (V_active cfg N) ^ 2 *
                (‖Q_Y_maj_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                    L (p.A₀ : ℝ) Y evenCutoffPsi η_Y ξ v β₁ β₁‖ +
                 ‖Q_Y_min_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2)
                    L (p.A₀ : ℝ) Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖) +
                65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩) ≤
              C_S * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
            have hV2 : (V_active cfg N) ^ 2 ≤ C_V ^ 2 := pow_le_pow_left₀ hV_pos.le hV_le 2
            have hQsum :
                ‖Q_Y_maj_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                    L (p.A₀ : ℝ) Y evenCutoffPsi η_Y ξ v β₁ β₁‖ +
                ‖Q_Y_min_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2)
                    L (p.A₀ : ℝ) Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖ ≤
                (C_maj + C_min) * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
              linarith
            have hterm1 :
                (V_active cfg N) ^ 2 *
                  (‖Q_Y_maj_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                      L (p.A₀ : ℝ) Y evenCutoffPsi η_Y ξ v β₁ β₁‖ +
                   ‖Q_Y_min_coprime cfg N (z_N N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2)
                      L (p.A₀ : ℝ) Y evenCutoffPsi η_Y α₁ α₁ β₁ β₁‖) ≤
                C_V ^ 2 * ((C_maj + C_min) * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ))) :=
              mul_le_mul hV2 hQsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _)
            have hterm2 :
                65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩) ≤
                  (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
              calc 65536 * (N : ℝ) * Y * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩)
                  = ((N : ℝ) * Y) * (65536 * L ^ 7 * Real.exp (-cfg.lam N ⟨0, hk0⟩)) := by ring
                _ ≤ ((N : ℝ) * Y) * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) :=
                    mul_le_mul_of_nonneg_left hnoncop_dec (by positivity)
                _ = (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by ring
            dsimp only [C_S]
            linarith
          have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hCS_nn : 0 ≤ C_S := by
            dsimp only [C_S]; positivity
          have hsq_final :
              ‖T_box_Y cfg N (z_N N) (U_V N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                Y ξ v‖ ^ 2 ≤
              (C_Y * (N : ℝ) * L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) ^ 2 := by
            have hL_div : L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / L =
                (L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) ^ 2 := by
              rw [← Real.rpow_two, ← Real.rpow_mul hL_pos.le]
              conv_rhs =>
                rw [show (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2 * 2 =
                    (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) - 1 by ring,
                  Real.rpow_sub hL_pos, Real.rpow_one]
            have hCY_sq : C_Y ^ 2 = (4 * Real.log 4 + 4) * C_S :=
              Real.sq_sqrt (mul_nonneg (by linarith) hCS_nn)
            calc ‖T_box_Y cfg N (z_N N) (U_V N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                    Y ξ v‖ ^ 2
                ≤ ((4 * Real.log 4 + 4) * (N : ℝ) / (Y * L)) *
                    (C_S * (N : ℝ) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ))) :=
                  hsq.trans (mul_le_mul_of_nonneg_left hS_tot (by positivity))
              _ = ((4 * Real.log 4 + 4) * C_S) * (N : ℝ) ^ 2 *
                    (L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / L) := by
                  field_simp [hY_pos.ne', hL_pos.ne']
              _ = C_Y ^ 2 * (N : ℝ) ^ 2 * (L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) ^ 2 := by
                  rw [hCY_sq, hL_div]
              _ = (C_Y * (N : ℝ) * L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) ^ 2 := by ring
          exact le_of_sq_le_sq hsq_final (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN_posR.le)
            (Real.rpow_nonneg hL_pos.le _))
        -- Sum over `j ∈ dyadicScales hk0 cfg N`.
        calc ‖∑ j ∈ dyadicScales hk0 cfg N,
                T_box_Y cfg N (z_N N) (U_V N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                  ((2 : ℝ) ^ j) ξ v‖
            ≤ ∑ j ∈ dyadicScales hk0 cfg N,
                ‖T_box_Y cfg N (z_N N) (U_V N) (boxM b.1) (boxM' b.1) (boxM b.2) (boxM' b.2) q₁
                  ((2 : ℝ) ^ j) ξ v‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ dyadicScales hk0 cfg N,
                (C_Y * (N : ℝ) * L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) :=
              Finset.sum_le_sum hper_Y
          _ = ((dyadicScales hk0 cfg N).card : ℝ) *
                (C_Y * (N : ℝ) * L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_J * L ^ (p.β : ℝ)) *
                (C_Y * (N : ℝ) * L ^ ((1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) :=
              mul_le_mul_of_nonneg_right hJ_card (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN_posR.le)
                (Real.rpow_nonneg hL_pos.le _))
          _ = (C_J * C_Y) * (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) := by
              rw [Real.rpow_add hL_pos]; ring
      -- Apply `mellin_box_bound` to this active box!
      have hB_nn : 0 ≤ (C_J * C_Y) * (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hCJ_nn : 0 ≤ C_J := by dsimp only [C_J]; positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg hCJ_nn (Real.sqrt_nonneg _)) hN_posR.le)
          (Real.rpow_nonneg hL_pos.le _)
      have hm := mellin_box_bound (cfg := cfg) (z := z_N N) (U := U_V N) hη0 hη1 hN1 hL1
        hM1 hM'2M hN₀1 hN₀'2N₀ hMN_le hsep hSA_all.2.1 hint_b hw_diff hw_supp ξ hB_nn hTbox_le
      simpa [mul_assoc] using hm
    -- Sum `hper_box` over all `b ∈ Boxes`!
    have hpow_main : L * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) ≤
        L ^ (-1 - (p.deltaStar : ℝ)) := by
      have h1 : L * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) = L ^ (p.T3Exponent : ℝ) := by
        have hT3_neg : (p.T3Exponent : ℝ) < 0 :=
          lt_trans (by exact_mod_cast p.T3Exponent_lt_neg_one : (p.T3Exponent : ℝ) < -1) (by norm_num)
        rw [← Real.rpow_one_add' hL_pos.le (by rw [← add_assoc, hT3_exp_eq]; exact hT3_neg.ne),
          ← add_assoc, hT3_exp_eq]
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hT3_exp_le
    have hpow_mel : L * L ^ (-19 : ℝ) ≤ L ^ (-1 - (p.deltaStar : ℝ)) := by
      have h1 : L * L ^ (-19 : ℝ) = L ^ (-18 : ℝ) := by
        rw [← Real.rpow_one_add' hL_pos.le (by norm_num)]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hbox_rhs_nn :
        0 ≤ ((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) *
              (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) +
            (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hCJ_nn : 0 ≤ C_J := by dsimp only [C_J]; positivity
      have hCY_nn : 0 ≤ C_Y := Real.sqrt_nonneg _
      have h2 := mellinDecayConst_nonneg w 2
      have h3 := mellinDecayConst_nonneg w 3
      have hpi := Real.pi_pos
      have hr1 := Real.rpow_nonneg hL_pos.le ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)
      have hr2 := Real.rpow_nonneg hL_pos.le (-19 : ℝ)
      positivity
    calc ‖∑ b ∈ Boxes,
            ∑ d ∈ (Finset.Ioc (boxM b.1) (boxM' b.1)).filter (fun d => Nat.Coprime d N),
              ∑ r ∈ (Finset.Ioc (boxM b.2) (boxM' b.2)).filter (fun r => Nat.Coprime r N),
                (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
                  (((μ d : ℤ) : ℂ) * (roughInd (z_N N) d : ℂ) * ξ d) *
                  ((vaughanCV (U_V N) r : ℂ) * (roughInd (z_N N) r : ℂ) * ξ r) *
                  (G_k cfg N (N - d * r) : ℂ)‖
        ≤ ∑ b ∈ Boxes,
            ‖∑ d ∈ (Finset.Ioc (boxM b.1) (boxM' b.1)).filter (fun d => Nat.Coprime d N),
              ∑ r ∈ (Finset.Ioc (boxM b.2) (boxM' b.2)).filter (fun r => Nat.Coprime r N),
                (w (((d * r : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
                  (((μ d : ℤ) : ℂ) * (roughInd (z_N N) d : ℂ) * ξ d) *
                  ((vaughanCV (U_V N) r : ℂ) * (roughInd (z_N N) r : ℂ) * ξ r) *
                  (G_k cfg N (N - d * r) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ Boxes,
            (((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) *
              (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) +
             (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ)) :=
          Finset.sum_le_sum hper_box
      _ = (Boxes.card : ℝ) *
            (((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) *
              (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) +
             (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_box * L) *
            (((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) *
              (N : ℝ) * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2) +
             (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-19 : ℝ)) :=
          mul_le_mul_of_nonneg_right hBoxes_card hbox_rhs_nn
      _ = C_box * ((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) * (N : ℝ) *
            (L * L ^ ((p.β : ℝ) + (1 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) / 2)) +
          C_box * (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * (L * L ^ (-19 : ℝ)) := by ring
      _ ≤ C_box * ((mellinDecayConst w 2 / Real.pi) * (C_J * C_Y)) * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) +
          C_box * (mellinDecayConst w 3 / (2 * Real.pi)) * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by
          have hlogρ : 0 < Real.log ρ := Real.log_pos (by dsimp only [ρ]; linarith)
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hCbox_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
          have hCJ_nn : 0 ≤ C_J := by dsimp only [C_J]; positivity
          have hCY_nn : 0 ≤ C_Y := Real.sqrt_nonneg _
          have h2 := mellinDecayConst_nonneg w 2
          have h3 := mellinDecayConst_nonneg w 3
          have hpi := Real.pi_pos
          exact add_le_add
            (mul_le_mul_of_nonneg_left hpow_main (by positivity))
            (mul_le_mul_of_nonneg_left hpow_mel (by positivity))
      _ = C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by dsimp only [C_main]; ring
  -- Now conclude uniformly for EVERY admissible residue `a₀ [MOD q₁]`!
  intro a₀ hadm
  have hTcop_le : |T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w| ≤
      (C_char * C_main) * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by
    have hnorm_eq : |T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w| =
        ‖(T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, T3_cop_eq_char_sum cfg hq₁ hadm.2.1 w, norm_mul, Complex.norm_div, norm_one,
      Complex.norm_natCast]
    have hsum_xi :
        ‖∑ ξ : DirichletCharacter ℂ q₁, starRingEnd ℂ (ξ a₀) * T3_char cfg N (z_N N) (U_V N) q₁ w ξ‖ ≤
        (Fintype.card (DirichletCharacter ℂ q₁) : ℝ) *
          (C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ))) := by
      calc _ ≤ ∑ ξ : DirichletCharacter ℂ q₁,
                ‖starRingEnd ℂ (ξ a₀) * T3_char cfg N (z_N N) (U_V N) q₁ w ξ‖ := norm_sum_le _ _
        _ ≤ ∑ _ξ : DirichletCharacter ℂ q₁, (C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ))) := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            rw [norm_mul, Complex.norm_conj]
            calc ‖ξ a₀‖ * ‖T3_char cfg N (z_N N) (U_V N) q₁ w ξ‖
                ≤ 1 * (C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ))) :=
                  mul_le_mul (DirichletCharacter.norm_le_one ξ _) (hchar_bound ξ)
                    (norm_nonneg _) zero_le_one
              _ = C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := one_mul _
        _ = (Fintype.card (DirichletCharacter ℂ q₁) : ℝ) *
              (C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc 1 / (Nat.totient q₁ : ℝ) *
            ‖∑ ξ : DirichletCharacter ℂ q₁, starRingEnd ℂ (ξ a₀) * T3_char cfg N (z_N N) (U_V N) q₁ w ξ‖
        ≤ 1 / (Nat.totient q₁ : ℝ) *
            ((Fintype.card (DirichletCharacter ℂ q₁) : ℝ) *
              (C_main * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_xi (by positivity)
      _ = (C_char * C_main) * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by dsimp only [C_char]; ring
  have hstrip : |T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w - T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w| ≤
      (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by
    have hSA_2 : (cfg.activeScaleUpper N) ^ 2 < (η / 2) * (N : ℝ) :=
      hSA_all.2.1.trans (mul_lt_mul_of_pos_right (by linarith only [hη0]) hN_posR)
    have h1 := T3_coprime_strip_bound (q₁ := q₁) (a₀ := a₀) hN4 (by omega : 1 ≤ U_V N) hz_err.1
      hw_supp hw_range hsep hSA_2
    have h2 : L ^ (-2 : ℝ) ≤ L ^ (-1 - (p.deltaStar : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hneg2_le
    calc _ ≤ 8 * (N : ℝ) * L ^ 3 / (z_N N : ℝ) := h1
      _ = (N : ℝ) * (8 * L ^ 3 / (z_N N : ℝ)) := by ring
      _ ≤ (N : ℝ) * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hz_err.2 hN_posR.le
      _ ≤ (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := mul_le_mul_of_nonneg_left h2 hN_posR.le
  have hid : T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w =
      (T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w - T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w) +
      T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w := by ring
  rw [hid]
  calc |(T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w - T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w) +
          T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w|
      ≤ |T3_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w - T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w| +
        |T3_cop cfg N q₁ a₀ (z_N N) (U_V N) w| := abs_add_le _ _
    _ ≤ (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) +
        (C_char * C_main) * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := add_le_add hstrip hTcop_le
    _ = C₃ * (N : ℝ) * L ^ (-1 - (p.deltaStar : ℝ)) := by dsimp only [C₃]; ring

end TypeIIBound

/-! ## Section 4: Published Main Theorems (Theorem 1 & Corollary 1') -/

section MainTheorems

/-- **Theorem 1 — Equation `(1.3)` (Smooth Weighted Asymptotic, General `k ≥ 8`, Config A & B)**:
Under `QRH σ₀` (in particular `GRH`), for any `k ≥ 8`, any admissible `WindowConfig k`,
any modulus `q₁ > 0`, any `0 < η ≤ 1 / 10`, and any smooth interior weight
`w ∈ C_c^∞([η / 2, 1 - η / 2])` with `0 ≤ w ≤ 1`, there exist `δ_* > 0` and `C > 0` such that
eventually for even `N` and uniformly over all admissible residue classes `a₀ [MOD q₁]`:
`|weightedPrimeCount cfg N q₁ a₀ w - cfg.windowConstant * (∫_0^1 w) * (𝔖(N; q₁) / φ(q₁)) * N / (log N)^2|`
`≤ C * (𝔖(N; q₁) / φ(q₁)) * (N / (log N)^2) * (log N)^(-δ_*)`. -/
theorem theorem_1_smooth {σ₀ η : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k)
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {w : ℝ → ℝ} (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) :
    ∃ δ_star : ℝ, δ_star > 0 ∧ ∃ C > 0, ∀ᶠ N : ℕ in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |weightedPrimeCount cfg N q₁ a₀ w -
        cfg.windowConstant * (∫ t in (0 : ℝ)..1, w t) *
          (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          (N : ℝ) / (Real.log (N : ℝ)) ^ 2| ≤
        C * (singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ (-δ_star) := by
  rcases exists_paramSet_for_windowConfig hk cfg with ⟨p, rfl, hα_lo, hα_hi, hc, hrsep⟩
  have hδ_T3 : 0 < (p.deltaStar : ℝ) := Rat.cast_pos.mpr p.deltaStar_pos
  have hT3 := typeII_T3_bound hQRH p cfg hα_lo hα_hi hc hrsep hq₁ hη0 hη1 hw_diff hw_supp hw_range
  exact ⟨min (p.deltaStar : ℝ) (min (1 - (p.β : ℝ)) (1 / 2 : ℝ)), delta_star_pos p hδ_T3,
    smooth_asymptotic_of_T3_bound hQRH p cfg (fun i => (hα_hi i).le) hq₁ hη0 hη1
      hw_diff hw_supp hw_range hδ_T3 hT3⟩

/-- **Theorem 1 — Equation `(1.2)` (Uniform-in-`a₀` Sharp Asymptotic, General `k ≥ 8`)**:
Under `QRH σ₀`, for any `k ≥ 8`, any admissible `WindowConfig k`, and any modulus `q₁ > 0`,
the band-restricted representation count `bandCount cfg N q₁ a₀` satisfies Eq. `(1.2)`
uniformly over all admissible residue classes `a₀ [MOD q₁]`. -/
theorem theorem_1_uniform {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k) {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∀ ε > 0, ∀ᶠ N : ℕ in evenAtTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
          ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)) -
        cfg.windowConstant| < ε := by
  rcases exists_paramSet_for_windowConfig hk cfg with ⟨p, rfl, hα_lo, hα_hi, hc, hrsep⟩
  have hδ_T3 : 0 < (p.deltaStar : ℝ) := Rat.cast_pos.mpr p.deltaStar_pos
  exact bandCount_uniform_asymptotic_of_T3_bound hQRH p cfg (fun i => (hα_hi i).le) hq₁ hδ_T3
    (fun η hη0 hη1 w hw_diff hw_supp hw_range =>
      typeII_T3_bound hQRH p cfg hα_lo hα_hi hc hrsep hq₁ hη0 hη1 hw_diff hw_supp hw_range)

/-- **Theorem 1 — Equation `(1.2)` (`Filter.Tendsto` Form, General `k ≥ 8`)**:
For any `hQRH : QRH σ₀`, any `k ≥ 8`, any `WindowConfig k`, any `q₁ > 0`, and any `a₀ : ℕ`,
`(bandCount cfg N q₁ a₀) * (log N)^2 / ((𝔖(N; q₁) / φ(q₁)) * N) → ∏_i log(c_i)`
along `evenAtTop ⊓ Filter.principal {N | AdmissibleResidue N q₁ a₀}`. -/
theorem theorem_1_general {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (hk : 8 ≤ k) (cfg : WindowConfig k) {q₁ : ℕ} (hq₁ : 0 < q₁) (a₀ : ℕ) :
    Tendsto (fun N : ℕ =>
      (bandCount cfg N q₁ a₀ : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        ((singularSeriesMod N q₁ / (Nat.totient q₁ : ℝ)) * (N : ℝ)))
      (evenAtTop ⊓ Filter.principal {N : ℕ | AdmissibleResidue N q₁ a₀})
      (𝓝 cfg.windowConstant) :=
  bandCount_tendsto_of_uniform cfg q₁ a₀ (theorem_1_uniform hQRH hk cfg hq₁)

/-- **Theorem 1 — Canonical `k = 8` (`1 + E_9`), `q₁ = 1, a₀ = 0`**:
Under `QRH σ₀` (in particular `GRH`),
`(bandCount canonicalK8Config N 1 0) * (log N)^2 / (𝔖(N) * N) → (log 2)^8`
along `evenAtTop`. -/
theorem theorem_1_canonical_k8 {σ₀ : ℝ} (hQRH : QRH σ₀) :
    Tendsto (fun N : ℕ =>
      (bandCount canonicalK8Config N 1 0 : ℝ) * (Real.log (N : ℝ)) ^ 2 /
        (singularSeries N * (N : ℝ)))
      evenAtTop (𝓝 ((Real.log 2) ^ 8)) := by
  have ht := bandCount_tendsto_mod_one_of_uniform canonicalK8Config
    (theorem_1_uniform hQRH (le_refl 8) canonicalK8Config Nat.one_pos)
  rwa [canonicalK8Config_windowConstant] at ht

/-- **Corollary 1'(1) (Canonical Exact `1 + E_9` Goldbach Asymptotic & Existence under `QRH σ₀`)**:
Under `QRH σ₀`, pairwise-distinct `1 + E_9` representations satisfy the exact asymptotic
`((log 2)^8 + o(1)) * 𝔖(N) * N / (log N)^2`, and every sufficiently large even integer `N`
admits a representation `N = p + ℓ * r₀ * ... * r₇` with pairwise distinct primes,
`Squarefree (N - p)`, `ω(N - p) = Ω(N - p) = 9`, and `μ(N - p) = -1`. -/
theorem corollary_1_part1_e9 {σ₀ : ℝ} (hQRH : QRH σ₀) :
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
  corollary1_part1_e9_of_uniform (theorem_1_uniform hQRH (le_refl 8) canonicalK8Config Nat.one_pos)

/-- **Corollary 1'(2) (Exact `1 + E_9` with Sum-of-Two-Squares Prime `p = x^2 + y^2 ≡ 1 [MOD 4]`)**:
Under `QRH σ₀`, restricting `p ≡ 1 [MOD 4]` gives the exact asymptotic
`((1 / 2) * (log 2)^8 + o(1)) * 𝔖(N) * N / (log N)^2` and eventual existence of pairwise-distinct
exact `1 + E_9` representations with `p = x^2 + y^2`. -/
theorem corollary_1_part2_e9_sum_two_squares {σ₀ : ℝ} (hQRH : QRH σ₀) :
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
  exists_e9_sum_two_squares_of_uniform
    (theorem_1_uniform hQRH (le_refl 8) canonicalK8Config (by norm_num))

/-- **Corollary 1'(3) (General Exact `1 + E_{k+1}` for Every `k ≥ 8` and Admissible Residue `a₀`)**:
Under `QRH σ₀`, for every `k ≥ 8`, every admissible `WindowConfig k`, and every `q₁ > 0`,
eventually for all even `N` and all admissible `a₀ [MOD q₁]`, there exist pairwise-distinct
exact `1 + E_{k+1}` representations `N = p + ℓ * ∏ r_i` with `p ≡ a₀ [MOD q₁]`,
`Squarefree (N - p)`, `ω(N - p) = Ω(N - p) = k + 1`, and `μ(N - p) = (-1)^(k + 1)`. -/
theorem corollary_1_part3_exact_er {σ₀ : ℝ} (hQRH : QRH σ₀)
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
  exists_bandDistinct_exact_er_of_uniform cfg hq₁ (theorem_1_uniform hQRH hk cfg hq₁)

end MainTheorems

end GoldbachE9
