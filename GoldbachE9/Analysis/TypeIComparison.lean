import GoldbachE9.Analysis.TypeIWeight

open scoped Classical Real Topology BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Filter MeasureTheory Set Finset

namespace GoldbachE9

/-! ## Section 2: Type I Comparison Lemma & Sieved Reduction (Equation (5.6)) -/

section TypeIComparison

/-- Rough Type I progression sum `S_Gk(q, t)` from Section 5.2. -/
noncomputable def S_Gk {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z q : ℕ) (η t : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
      (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ t ∧ (q * m) ≡ a₀ [MOD q₁]),
    roughInd z m * (G_k cfg N (N - q * m) : ℝ)

/-- Weighted Vaughan Type I sum `T₁` in residue class `a₀ [MOD q₁]`. -/
noncomputable def T1_sum {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
    w ((n : ℝ) / (N : ℝ)) * vaughanT1 z U n * (G_k cfg N (N - n) : ℝ)

/-- Weighted Vaughan Type I/II mixed sum `T₂` in residue class `a₀ [MOD q₁]`. -/
noncomputable def T2_sum {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U V : ℕ) (w : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
    w ((n : ℝ) / (N : ℝ)) * vaughanT2 z U V n * (G_k cfg N (N - n) : ℝ)

/-- Eventual scale and separation properties of `WindowConfig p.k` relative to `z_N` and `N`. -/
lemma eventually_window_scales_TypeI (p : ParamSet) (cfg : WindowConfig p.k)
    (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ)) {q₁ : ℕ} (_hq₁ : 0 < q₁)
    {η δ₁ : ℝ} (hη0 : 0 < η) (hδ₁ : 0 < δ₁) :
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
    ∃ C_cfg > 0, ∀ᶠ N : ℕ in atTop,
      cfg.WindowsSeparated N ∧
      (∑ i : Fin p.k, cfg.c i * cfg.lam N i) ≤ C_cfg * (Real.log (N : ℝ)) ^ (p.β : ℝ) ∧
      cfg.activeScaleUpper N < (z_N N : ℝ) ∧
      cfg.activeScaleUpper N < (N : ℝ) ^ (δ₁ / 4) ∧
      (∀ i : Fin p.k, (q₁ : ℝ) < Real.exp (cfg.lam N i)) ∧
      (∀ i : Fin p.k, (2 : ℝ) < Real.exp (cfg.lam N i)) ∧
      cfg.activeScaleUpper N * (z_N N : ℝ) < (η / 16) * (N : ℝ) ∧
      (cfg.activeScaleUpper N) ^ 2 < (η / 16) * (N : ℝ) ∧
      q₁ < z_N N ∧ 3 ≤ z_N N := by
  intro z_N
  have hβ_lt_ζ : (p.β : ℝ) < (p.ζ : ℝ) := by exact_mod_cast p.hβ_lt_ζ
  have hζ_pos : (0 : ℝ) < (p.ζ : ℝ) := lt_trans (by exact_mod_cast p.β_pos) hβ_lt_ζ
  have hζ_lt1 : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Bound `∑ c_i λ_i(N) ≤ C_cfg * L^β`.
  set C_cfg : ℝ := (∑ i : Fin p.k, cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ)) + 1
  have hC_cfg_pos : 0 < C_cfg := by
    have hsum_nn : 0 ≤ ∑ i : Fin p.k, cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [cfg.hc i]) (pow_nonneg (by positivity) _)
    linarith
  have hsum_lam_le : ∀ᶠ N : ℕ in atTop,
      (∑ i : Fin p.k, cfg.c i * cfg.lam N i) ≤ C_cfg * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
    filter_upwards [hlog_top.eventually (eventually_gt_atTop 1)] with N hL1
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hterm : ∀ i : Fin p.k,
        cfg.c i * cfg.lam N i ≤
          (cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
      intro i
      have hci_pos : 0 < cfg.c i := by linarith [cfg.hc i]
      have hα_le : (Real.log (N : ℝ)) ^ cfg.α i ≤ (Real.log (N : ℝ)) ^ (p.β : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1.le (hcfg_α i)
      unfold WindowConfig.lam
      split_ifs with hA
      · have hpow_ge1 : (1 : ℝ) ≤ (max cfg.r_sep 1) ^ (i : ℕ) := one_le_pow₀ (le_max_right _ _)
        calc cfg.c i * (Real.log (N : ℝ)) ^ cfg.α i
            ≤ cfg.c i * (Real.log (N : ℝ)) ^ (p.β : ℝ) := mul_le_mul_of_nonneg_left hα_le hci_pos.le
          _ = (cfg.c i * 1) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by ring
          _ ≤ (cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
              gcongr
      · have hr_pos : 0 ≤ cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
        have hpow_le : cfg.r_sep ^ (i : ℕ) ≤ (max cfg.r_sep 1) ^ (i : ℕ) :=
          pow_le_pow_left₀ hr_pos (le_max_left _ _) _
        calc cfg.c i * (cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ cfg.α i)
            = (cfg.c i * cfg.r_sep ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ cfg.α i := by ring
          _ ≤ (cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hci_pos.le) hα_le
                (Real.rpow_nonneg hL_pos.le _) (by positivity)
    calc ∑ i : Fin p.k, cfg.c i * cfg.lam N i
        ≤ ∑ i : Fin p.k, (cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin p.k, cfg.c i * (max cfg.r_sep 1) ^ (i : ℕ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_cfg * (Real.log (N : ℝ)) ^ (p.β : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_cfg]; linarith) (Real.rpow_nonneg hL_pos.le _)
  -- Since `β < ζ`, eventually `C_cfg * L^β + 2 < L^ζ`, hence `activeScaleUpper N < z_N N`.
  have hβ_vs_ζ : ∀ᶠ N : ℕ in atTop,
      C_cfg * (Real.log (N : ℝ)) ^ (p.β : ℝ) + 2 < (Real.log (N : ℝ)) ^ (p.ζ : ℝ) := by
    have hdiff_pos : 0 < (p.ζ : ℝ) - (p.β : ℝ) := sub_pos.mpr hβ_lt_ζ
    have htop := (tendsto_rpow_atTop hdiff_pos).comp hlog_top
    have htop2 := (tendsto_rpow_atTop (by exact_mod_cast p.β_pos : (0 : ℝ) < (p.β : ℝ))).comp hlog_top
    filter_upwards [hlog_top.eventually (eventually_gt_atTop 1),
        htop.eventually (eventually_gt_atTop (C_cfg + 2)),
        htop2.eventually (eventually_gt_atTop 1)] with N hL1 hgt hgt2
    dsimp only [Function.comp_def] at hgt hgt2
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hsplit : (Real.log (N : ℝ)) ^ (p.ζ : ℝ) =
        (Real.log (N : ℝ)) ^ ((p.ζ : ℝ) - (p.β : ℝ)) * (Real.log (N : ℝ)) ^ (p.β : ℝ) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    rw [hsplit]
    nlinarith only [hgt, hgt2, hC_cfg_pos]
  -- Each `exp (lam N i) → ∞`.
  have hlam_gt : ∀ᶠ N : ℕ in atTop,
      (∀ i : Fin p.k, (q₁ : ℝ) < Real.exp (cfg.lam N i)) ∧
      (∀ i : Fin p.k, (2 : ℝ) < Real.exp (cfg.lam N i)) := by
    have hall : ∀ i : Fin p.k, ∀ᶠ N : ℕ in atTop,
        max (q₁ : ℝ) 2 < Real.exp (cfg.lam N i) := by
      intro i
      have htop : Tendsto (fun N : ℕ => Real.exp (cfg.lam N i)) atTop atTop := by
        refine Real.tendsto_exp_atTop.comp ?_
        have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ cfg.α i) atTop atTop :=
          (tendsto_rpow_atTop (cfg.hα_pos i)).comp hlog_top
        cases hA : cfg.isConfigA
        · have hr_pos : 0 < cfg.r_sep ^ (i : ℕ) := pow_pos (by linarith [cfg.hc i, cfg.hr_sep i]) _
          simpa [WindowConfig.lam, hA] using hpow.const_mul_atTop hr_pos
        · simpa [WindowConfig.lam, hA] using hpow
      exact htop.eventually (eventually_gt_atTop _)
    have hfin : ∀ᶠ N : ℕ in atTop, ∀ i : Fin p.k, max (q₁ : ℝ) 2 < Real.exp (cfg.lam N i) :=
      Filter.eventually_all.mpr hall
    filter_upwards [hfin] with N hN
    exact ⟨fun i => lt_of_le_of_lt (le_max_left _ _) (hN i),
      fun i => lt_of_le_of_lt (le_max_right _ _) (hN i)⟩
  -- `exp(L^ζ) < N^(1/4)` eventually, and `(η/16) * N > N^(1/2)`.
  have hz_small : ∀ᶠ N : ℕ in atTop, Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) < (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hdiff : 0 < 1 - (p.ζ : ℝ) := sub_pos.mpr hζ_lt1
    have htop := (tendsto_rpow_atTop hdiff).comp hlog_top
    filter_upwards [hlog_top.eventually (eventually_gt_atTop 1),
        htop.eventually (eventually_gt_atTop 4), eventually_gt_atTop (1 : ℕ)] with N hL1 hgt hN1
    dsimp only [Function.comp_def] at hgt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have h1 : (Real.log (N : ℝ)) ^ (p.ζ : ℝ) < (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      have hsp : Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (1 - (p.ζ : ℝ)) * (Real.log (N : ℝ)) ^ (p.ζ : ℝ) := by
        rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
      have hp : 0 < (Real.log (N : ℝ)) ^ (p.ζ : ℝ) := Real.rpow_pos_of_pos hL_pos _
      conv_rhs => rw [hsp]
      nlinarith only [hgt, hp]
    rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    exact Real.exp_strictMono h1
  have hz_top : Tendsto (fun N : ℕ => Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ_pos).comp hlog_top)
  have hN_half : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 2 : ℝ) < (η / 16) * (N : ℝ) := by
    have htop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htop.eventually (eventually_gt_atTop (16 / η)), eventually_gt_atTop (1 : ℕ)] with N hgt hN1
    dsimp only [Function.comp_def] at hgt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hmul : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have h1 : (16 / η) * (N : ℝ) ^ (1 / 2 : ℝ) < (N : ℝ) := by
      conv_rhs => rw [← hmul]
      exact mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hN_pos _)
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < η / 16)
    have hsimp : (η / 16) * ((16 / η) * (N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [hη0.ne']
    linarith only [h2, hsimp]
  refine ⟨C_cfg, hC_cfg_pos, ?_⟩
  filter_upwards [cfg.eventually_windowsSeparated, hsum_lam_le, hβ_vs_ζ,
      cfg.eventually_activeScaleUpper_lt_rpow (by positivity : 0 < δ₁ / 4),
      hlam_gt, hz_small, hz_top.eventually (eventually_gt_atTop ((max (q₁ + 1) 4 : ℕ) : ℝ)),
      hN_half, eventually_gt_atTop (1 : ℕ)]
    with N hsep hsum hβζ hscale_δ hlam hzs hzt hNh hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hscale_eq : cfg.activeScaleUpper N = Real.exp (∑ i : Fin p.k, cfg.c i * cfg.lam N i) := by
    unfold WindowConfig.activeScaleUpper; rw [Real.exp_sum]
  have hz_ge_half : Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) / 2 ≤ (z_N N : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)))
    have h4 : (4 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) :=
      lt_of_le_of_lt (by exact_mod_cast le_max_right (q₁ + 1) 4) hzt
    linarith only [h1, h4]
  have hscale_lt_z : cfg.activeScaleUpper N < (z_N N : ℝ) := by
    rw [hscale_eq]
    have hexp2 : Real.exp 2 > 2 := by
      have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
    have h1 : Real.exp (∑ i : Fin p.k, cfg.c i * cfg.lam N i) * 2 <
        Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) := by
      calc Real.exp (∑ i : Fin p.k, cfg.c i * cfg.lam N i) * 2
          < Real.exp (∑ i : Fin p.k, cfg.c i * cfg.lam N i) * Real.exp 2 :=
            mul_lt_mul_of_pos_left hexp2 (Real.exp_pos _)
        _ = Real.exp ((∑ i : Fin p.k, cfg.c i * cfg.lam N i) + 2) := (Real.exp_add _ _).symm
        _ < Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) := Real.exp_strictMono (by linarith only [hsum, hβζ])
    linarith only [h1, hz_ge_half]
  have hz_le_exp : (z_N N : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) :=
    Nat.floor_le (Real.exp_pos _).le
  have hz_lt_N4 : (z_N N : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := lt_of_le_of_lt hz_le_exp hzs
  have hscale_nn : 0 ≤ cfg.activeScaleUpper N := by rw [hscale_eq]; exact (Real.exp_pos _).le
  have hsz_lt : cfg.activeScaleUpper N * (z_N N : ℝ) < (η / 16) * (N : ℝ) := by
    have hsq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    calc cfg.activeScaleUpper N * (z_N N : ℝ)
        < (z_N N : ℝ) * (z_N N : ℝ) := mul_lt_mul_of_pos_right hscale_lt_z (lt_of_le_of_lt hscale_nn hscale_lt_z)
      _ < (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_lt_mul'' hz_lt_N4 hz_lt_N4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := hsq
      _ < (η / 16) * (N : ℝ) := hNh
  have hss_lt : (cfg.activeScaleUpper N) ^ 2 < (η / 16) * (N : ℝ) := by
    rw [sq]
    exact lt_trans (mul_lt_mul_of_pos_left hscale_lt_z (by rw [hscale_eq]; exact Real.exp_pos _)) hsz_lt
  have hq1_lt_z : q₁ < z_N N := by
    have h1 : ((q₁ + 1 : ℕ) : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) :=
      (by exact_mod_cast le_max_left (q₁ + 1) 4 : ((q₁ + 1 : ℕ) : ℝ) ≤ ((max (q₁ + 1) 4 : ℕ) : ℝ)).trans hzt.le
    have h2 : q₁ + 1 ≤ z_N N := Nat.le_floor h1
    omega
  have hz_ge3 : 3 ≤ z_N N := by
    have h4 : (4 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ)) :=
      (by exact_mod_cast le_max_right (q₁ + 1) 4 : (4 : ℝ) ≤ ((max (q₁ + 1) 4 : ℕ) : ℝ)).trans hzt.le
    exact Nat.le_floor (by norm_num; linarith only [h4])
  exact ⟨hsep, hsum, hscale_lt_z, hscale_δ, hlam.1, hlam.2, hsz_lt, hss_lt, hq1_lt_z, hz_ge3⟩

/-- Every active product `a ∈ cfg.activeProducts N` is positive and coprime to `q₁`
once all window lower endpoints exceed `q₁`. -/
lemma activeProduct_pos_and_coprime_q1 {k : ℕ} {cfg : WindowConfig k} {N q₁ a : ℕ}
    (hq₁ : 0 < q₁) (ha : a ∈ cfg.activeProducts N)
    (hlam : ∀ i : Fin k, (q₁ : ℝ) < Real.exp (cfg.lam N i)) :
    0 < a ∧ Nat.Coprime a q₁ := by
  obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
  refine ⟨Finset.prod_pos fun i _ => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.pos, ?_⟩
  refine Nat.Coprime.prod_left fun i _ => ?_
  have hri := (WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)
  rw [hri.1.coprime_iff_not_dvd]
  intro hdvd
  have hle : (r i : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hq₁ hdvd
  linarith [hlam i, hri.2.1]

/-- Any `z`-rough integer `q` is coprime to any positive integer `m ≤ z`, and to any divisor of `primorial z`. -/
lemma isRough_coprime_of_le {z q m : ℕ} (hq : isRough z q) (hm : 0 < m) (hmz : m ≤ z) :
    Nat.Coprime q m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd q m).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hgt : z < p := hq.2 p hp hpq
  have hle : p ≤ m := Nat.le_of_dvd hm hpm
  omega

lemma isRough_coprime_dvd_primorial {z q r : ℕ} (hq : isRough z q) (hr : r ∣ primorial z) :
    Nat.Coprime q r := by
  have hcopP : Nat.Coprime q (primorial z) := (isRough_iff_coprime_primorial hq.1).mp hq
  exact hcopP.coprime_dvd_right hr

/-- If a prime `ℓ > z` with `a * ℓ < N` solves `(N - a * ℓ) ≡ a₀ [MOD q₁]` and `r ∣ (N - a * ℓ)`
for `r ∣ primorial z`, then `r` MUST be coprime to `N`, `a`, and `q₁`. -/
lemma coprime_of_prime_sol_dvd {N q₁ a₀ z r a ℓ : ℕ}
    (hadm : AdmissibleResidue N q₁ a₀) (haN : Nat.Coprime a N) (hrP : r ∣ primorial z)
    (hℓ : ℓ.Prime) (hℓz : z < ℓ) (haℓ : a * ℓ < N)
    (hmod : (N - a * ℓ) ≡ a₀ [MOD q₁]) (hr_dvd : r ∣ (N - a * ℓ)) :
    Nat.Coprime r N ∧ Nat.Coprime r a ∧ Nat.Coprime r q₁ := by
  have hp_le_z : ∀ p : ℕ, p.Prime → p ∣ r → p ≤ z := by
    intro p hp hpr
    have hmem : p ∈ (primorial z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpr hrP, (squarefree_primorial z).ne_zero⟩
    rw [primeFactors_primorial] at hmem
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd r N).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_sub : p ∣ N - a * ℓ := dvd_trans hpr hr_dvd
    have hp_aℓ : p ∣ a * ℓ := by
      have h1 : p ∣ (N - a * ℓ) + a * ℓ := by rwa [Nat.sub_add_cancel haℓ.le]
      exact (Nat.dvd_add_right hp_sub).mp h1
    rcases hp.dvd_mul.mp hp_aℓ with hpa | hpℓ
    · exact hp.not_dvd_one (haN ▸ Nat.dvd_gcd hpa hpN)
    · have hEq := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hpℓ
      have hle := hp_le_z p hp hpr
      omega
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd r a).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_sub : p ∣ N - a * ℓ := dvd_trans hpr hr_dvd
    have hpN : p ∣ N := by
      have := Nat.dvd_add hp_sub (dvd_mul_of_dvd_left hpa ℓ)
      rwa [Nat.sub_add_cancel haℓ.le] at this
    exact hp.not_dvd_one (haN ▸ Nat.dvd_gcd hpa hpN)
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd r q₁).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q₁ := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_sub : p ∣ N - a * ℓ := dvd_trans hpr hr_dvd
    have hmod_p : (N - a * ℓ) ≡ a₀ [MOD p] := hmod.of_dvd hpq
    have hpa0 : p ∣ a₀ := by
      rw [Nat.dvd_iff_mod_eq_zero, ← hmod_p]
      exact Nat.dvd_iff_mod_eq_zero.mp hp_sub
    exact hp.not_dvd_one (hadm.2.1 ▸ Nat.dvd_gcd hpa0 hpq)

/-- Exact CRT reduction of `((N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q * r) ∣ (N - a * ℓ))` to a single
coprime congruence `ℓ ≡ b [MOD q * (r * q₁)]`. -/
lemma exists_coprime_residue_crt {N q₁ a₀ q r a : ℕ}
    (hadm : AdmissibleResidue N q₁ a₀)
    (hq : 0 < q) (hr : 0 < r)
    (hq_q1 : Nat.Coprime q q₁) (hq_r : Nat.Coprime q r) (hr_q1 : Nat.Coprime r q₁)
    (hqN : Nat.Coprime q N) (hrN : Nat.Coprime r N)
    (haq : Nat.Coprime a q) (har : Nat.Coprime a r) (haq1 : Nat.Coprime a q₁) :
    ∃ b : ℕ, Nat.Coprime b (q * (r * q₁)) ∧
      ∀ ℓ : ℕ, a * ℓ ≤ N →
        (((N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q * r) ∣ (N - a * ℓ)) ↔
          ℓ ≡ b [MOD q * (r * q₁)]) := by
  have _ := hq_r
  have hq₁_pos : 0 < q₁ := hadm.1
  have hqr_pos : 0 < q * r := Nat.mul_pos hq hr
  have hM_pos : 0 < (q * r) * q₁ := Nat.mul_pos hqr_pos hq₁_pos
  have : NeZero q₁ := ⟨hq₁_pos.ne'⟩
  have : NeZero (q * r) := ⟨hqr_pos.ne'⟩
  have : NeZero ((q * r) * q₁) := ⟨hM_pos.ne'⟩
  have hcop_qr_q1 : Nat.Coprime (q * r) q₁ := hq_q1.mul_left hr_q1
  -- Mod `q₁`: solve `a * ℓ ≡ N - a₀ [MOD q₁]`.
  let u_a1 : (ZMod q₁)ˣ := ZMod.unitOfCoprime a haq1
  let v₁ : ZMod q₁ := (N : ZMod q₁) - (a₀ : ZMod q₁)
  have hv₁_unit : IsUnit v₁ := by
    by_cases hq1 : q₁ = 1
    · subst hq1
      have : v₁ = 1 := Subsingleton.elim _ _
      rw [this]; exact isUnit_one
    · have ha0_lt : a₀ < N := by
        by_contra hnot
        have hsub0 : N - a₀ = 0 := by omega
        have hcop0 := hadm.2.2
        rw [hsub0, Nat.coprime_zero_left] at hcop0
        exact hq1 hcop0
      have hv_eq : v₁ = ((N - a₀ : ℕ) : ZMod q₁) := by
        dsimp [v₁]; rw [Nat.cast_sub ha0_lt.le]
      rw [hv_eq]
      exact (ZMod.isUnit_iff_coprime (N - a₀) q₁).mpr hadm.2.2
  let x₁ : ZMod q₁ := (u_a1⁻¹ : (ZMod q₁)ˣ) * v₁
  have hx₁_unit : IsUnit x₁ := (u_a1⁻¹).isUnit.mul hv₁_unit
  have hmod1 : ∀ ℓ : ℕ, a * ℓ ≤ N →
      ((N - a * ℓ) ≡ a₀ [MOD q₁] ↔ (ℓ : ZMod q₁) = x₁) := by
    intro ℓ hle
    have hua : (u_a1 : ZMod q₁) = (a : ZMod q₁) := ZMod.coe_unitOfCoprime a haq1
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub hle, Nat.cast_mul]
    constructor
    · intro h
      have h1 : (a : ZMod q₁) * (ℓ : ZMod q₁) = v₁ := by
        dsimp [v₁]; linear_combination -h
      dsimp [x₁]
      rw [← h1, ← hua, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      dsimp [x₁] at h
      have h1 : (a : ZMod q₁) * (ℓ : ZMod q₁) = v₁ := by
        rw [h, ← hua, ← mul_assoc, Units.mul_inv, one_mul]
      dsimp [v₁] at h1
      linear_combination -h1
  -- Mod `q * r`: solve `a * ℓ ≡ N [MOD q * r]`.
  have ha_qr : Nat.Coprime a (q * r) := haq.mul_right har
  have hN_qr : Nat.Coprime N (q * r) := hqN.symm.mul_right hrN.symm
  let u_a2 : (ZMod (q * r))ˣ := ZMod.unitOfCoprime a ha_qr
  let u_N2 : (ZMod (q * r))ˣ := ZMod.unitOfCoprime N hN_qr
  let x₂ : ZMod (q * r) := (u_a2⁻¹ : (ZMod (q * r))ˣ) * (u_N2 : ZMod (q * r))
  have hx₂_unit : IsUnit x₂ := (u_a2⁻¹).isUnit.mul u_N2.isUnit
  have hmod2 : ∀ ℓ : ℕ, a * ℓ ≤ N →
      ((q * r) ∣ (N - a * ℓ) ↔ (ℓ : ZMod (q * r)) = x₂) := by
    intro ℓ hle
    have hua : (u_a2 : ZMod (q * r)) = (a : ZMod (q * r)) := ZMod.coe_unitOfCoprime a ha_qr
    have huN : (u_N2 : ZMod (q * r)) = (N : ZMod (q * r)) := ZMod.coe_unitOfCoprime N hN_qr
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_mul]
    constructor
    · intro h
      have h1 : (a : ZMod (q * r)) * (ℓ : ZMod (q * r)) = (N : ZMod (q * r)) := by
        linear_combination -h
      dsimp [x₂]
      rw [huN, ← h1, ← hua, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      dsimp [x₂] at h
      have h1 : (a : ZMod (q * r)) * (ℓ : ZMod (q * r)) = (N : ZMod (q * r)) := by
        rw [h, huN, ← hua, ← mul_assoc, Units.mul_inv, one_mul]
      linear_combination -h1
  -- Combine via CRT.
  let e := ZMod.chineseRemainder hcop_qr_q1
  let z₀ : ZMod ((q * r) * q₁) := e.symm (x₂, x₁)
  let b : ℕ := z₀.val
  have hb_cast : (b : ZMod ((q * r) * q₁)) = z₀ := ZMod.natCast_zmod_val z₀
  have hb_unit : IsUnit (b : ZMod ((q * r) * q₁)) := by
    rw [hb_cast]
    have hpair : IsUnit (x₂, x₁) := Prod.isUnit_iff.mpr ⟨hx₂_unit, hx₁_unit⟩
    exact hpair.map e.symm.toMonoidHom
  have hb_cop : Nat.Coprime b ((q * r) * q₁) :=
    (ZMod.isUnit_iff_coprime b ((q * r) * q₁)).mp hb_unit
  rw [mul_assoc] at hb_cop
  refine ⟨b, hb_cop, fun ℓ hle => ?_⟩
  rw [hmod1 ℓ hle, hmod2 ℓ hle, ← mul_assoc, ← ZMod.natCast_eq_natCast_iff, hb_cast]
  constructor
  · rintro ⟨h1, h2⟩
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · simpa [map_natCast] using h2
    · simpa [map_natCast] using h1
  · intro heq
    have hpair := congrArg e heq
    rw [e.apply_symm_apply] at hpair
    have h2 : (ℓ : ZMod (q * r)) = x₂ := by
      have := congrArg Prod.fst hpair; simpa [map_natCast] using this
    have h1 : (ℓ : ZMod q₁) = x₁ := by
      have := congrArg Prod.snd hpair; simpa [map_natCast] using this
    exact ⟨h1, h2⟩

/-- For any squarefree `r`, `Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1)`. -/
lemma totient_of_squarefree {r : ℕ} (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  suffices hmain : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr]
    exact hmain r.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert p S hpS ih =>
    intro hS
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hS' q hq)).mpr (fun heq => hpS (heq ▸ hq))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hS']

/-- Exact identity `∑ r ∣ primorial z, 1 / φ(r) = (sieveV z)⁻¹`. -/
lemma sum_divisors_primorial_inv_totient (z : ℕ) :
    ∑ r ∈ (primorial z).divisors, (1 : ℝ) / (Nat.totient r : ℝ) = (sieveV z)⁻¹ := by
  have hP := squarefree_primorial z
  rw [sum_divisors_eq_sum_powerset hP]
  have hterm : ∀ T ∈ (primorial z).primeFactors.powerset,
      (1 : ℝ) / (Nat.totient (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) := by
    intro T hT
    have hprops := prod_subset_primeFactors_props hP (Finset.mem_powerset.mp hT)
    rw [totient_of_squarefree hprops.2.1, hprops.2.2.1, Nat.cast_prod, one_div,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one, one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add, primeFactors_primorial]
  unfold sieveV
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
  ring

/-- Every divisor `r ∣ primorial z` with `ω(r) ≤ K` satisfies `1 ≤ r ≤ z ^ K`, hence the
count of such divisors is at most `z ^ K`. -/
lemma divisors_primorial_card_le_bound {z : ℕ} (hz : 1 ≤ z) (K : ℕ) :
    (∀ r ∈ (primorial z).divisors.filter (fun r => r.primeFactors.card ≤ K), 1 ≤ r ∧ r ≤ z ^ K) ∧
    (((primorial z).divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) ≤ (z : ℝ) ^ K := by
  have hP := squarefree_primorial z
  have hmem : ∀ r ∈ (primorial z).divisors.filter (fun r => r.primeFactors.card ≤ K),
      1 ≤ r ∧ r ≤ z ^ K := by
    intro r hr
    have hrP : r ∣ primorial z := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
    have hcard : r.primeFactors.card ≤ K := (Finset.mem_filter.mp hr).2
    have hsq : Squarefree r := hP.squarefree_of_dvd hrP
    refine ⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩
    calc r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      _ ≤ ∏ _p ∈ r.primeFactors, z := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hpP : p ∈ (primorial z).primeFactors := Nat.primeFactors_mono hrP hP.ne_zero hp
          rw [primeFactors_primorial] at hpP
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
      _ = z ^ r.primeFactors.card := by simp
      _ ≤ z ^ K := Nat.pow_le_pow_right hz hcard
  refine ⟨hmem, ?_⟩
  have hsub : (primorial z).divisors.filter (fun r => r.primeFactors.card ≤ K) ⊆ Finset.Icc 1 (z ^ K) :=
    fun r hr => Finset.mem_Icc.mpr (hmem r hr)
  have hcard : ((primorial z).divisors.filter (fun r => r.primeFactors.card ≤ K)).card ≤ z ^ K := by
    calc _ ≤ (Finset.Icc 1 (z ^ K)).card := Finset.card_le_card hsub
      _ = z ^ K := by simp
  exact_mod_cast hcard

/-- Elementary Bonferroni comparison inequality for `S_Gk`:
`|S_Gk(q, t) - (1 / q) * S_Gk(1, t)|` is bounded by the termwise divisor-sum differences
for `ω(r) ≤ 2m + 1` plus `(1 / q)` times the `ω(r) = 2m + 1` tail at `q = 1`. -/
private lemma S_Gk_bonferroni_bound {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z q m : ℕ)
    (hq : 0 < q) (η t : ℝ) :
    let P := primorial z
    let T_qr : ℕ → ℕ → ℝ := fun q' r =>
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j =>
          (η / 2) * (N : ℝ) < ((q' * j : ℕ) : ℝ) ∧ ((q' * j : ℕ) : ℝ) ≤ t ∧
          (q' * j) ≡ a₀ [MOD q₁] ∧ r ∣ j),
        (G_k cfg N (N - q' * j) : ℝ)
    |S_Gk cfg N q₁ a₀ z q η t - (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t| ≤
      (∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ 2 * m + 1),
          |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r|) +
      (1 / (q : ℝ)) * ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = 2 * m + 1),
          T_qr 1 r := by
  intro P T_qr
  have hP := squarefree_primorial z
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let U_sum : ℕ → ℕ → ℝ := fun q' R =>
    ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ R),
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) * T_qr q' r
  have hswap : ∀ (q' R : ℕ),
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j =>
          (η / 2) * (N : ℝ) < ((q' * j : ℕ) : ℝ) ∧ ((q' * j : ℕ) : ℝ) ≤ t ∧ (q' * j) ≡ a₀ [MOD q₁]),
        (∑ r ∈ P.divisors.filter (fun r => r ∣ j ∧ r.primeFactors.card ≤ R),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ)) * (G_k cfg N (N - q' * j) : ℝ) =
      U_sum q' R := by
    intro q' R
    let J := (Finset.Icc 1 N).filter (fun j =>
      (η / 2) * (N : ℝ) < ((q' * j : ℕ) : ℝ) ∧ ((q' * j : ℕ) : ℝ) ≤ t ∧ (q' * j) ≡ a₀ [MOD q₁])
    let D := P.divisors.filter (fun r => r.primeFactors.card ≤ R)
    calc ∑ j ∈ J, (∑ r ∈ P.divisors.filter (fun r => r ∣ j ∧ r.primeFactors.card ≤ R),
            ((ArithmeticFunction.moebius r : ℤ) : ℝ)) * (G_k cfg N (N - q' * j) : ℝ)
        = ∑ j ∈ J, ∑ r ∈ D,
            if r ∣ j then ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (G_k cfg N (N - q' * j) : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hfilt : P.divisors.filter (fun r => r ∣ j ∧ r.primeFactors.card ≤ R) = D.filter (fun r => r ∣ j) := by
            ext r; simp only [D, Finset.mem_filter]; tauto
          rw [hfilt, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = ∑ r ∈ D, ∑ j ∈ J,
            if r ∣ j then ((ArithmeticFunction.moebius r : ℤ) : ℝ) * (G_k cfg N (N - q' * j) : ℝ) else 0 :=
          Finset.sum_comm
      _ = U_sum q' R := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp only [J, Finset.mem_filter]; tauto
  have hbonf : ∀ q' : ℕ, U_sum q' (2 * m + 1) ≤ S_Gk cfg N q₁ a₀ z q' η t ∧
      S_Gk cfg N q₁ a₀ z q' η t ≤ U_sum q' (2 * m) := by
    intro q'
    constructor
    · rw [← hswap q' (2 * m + 1)]
      unfold S_Gk
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hrough : roughInd z j = if Nat.Coprime j P then 1 else 0 := by
        unfold roughInd; simp [P, isRough_iff_coprime_primorial hj1]
      rw [hrough]
      exact mul_le_mul_of_nonneg_right (moebius_bonferroni_lower hP j m) (Nat.cast_nonneg _)
    · rw [← hswap q' (2 * m)]
      unfold S_Gk
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
      have hrough : roughInd z j = if Nat.Coprime j P then 1 else 0 := by
        unfold roughInd; simp [P, isRough_iff_coprime_primorial hj1]
      rw [hrough]
      exact mul_le_mul_of_nonneg_right (moebius_bonferroni_upper hP j m) (Nat.cast_nonneg _)
  have hgap1 : U_sum 1 (2 * m) - U_sum 1 (2 * m + 1) =
      ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = 2 * m + 1), T_qr 1 r := by
    let D0 := P.divisors.filter (fun r => r.primeFactors.card ≤ 2 * m)
    let D1 := P.divisors.filter (fun r => r.primeFactors.card ≤ 2 * m + 1)
    let D_eq := P.divisors.filter (fun r => r.primeFactors.card = 2 * m + 1)
    have hdisj : Disjoint D0 D_eq := by
      rw [Finset.disjoint_left]
      intro r hr0 hreq
      have h1 := (Finset.mem_filter.mp hr0).2
      have h2 := (Finset.mem_filter.mp hreq).2
      omega
    have hunion : D1 = D0 ∪ D_eq := by
      ext r
      simp only [D1, D0, D_eq, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_eq_of_le h2 with hlt | heq
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, heq⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    have hsplit : U_sum 1 (2 * m + 1) = U_sum 1 (2 * m) +
        ∑ r ∈ D_eq, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * T_qr 1 r := by
      change ∑ r ∈ D1, _ = (∑ r ∈ D0, _) + ∑ r ∈ D_eq, _
      rw [hunion, Finset.sum_union hdisj]
    have hneg : ∑ r ∈ D_eq, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * T_qr 1 r =
        - ∑ r ∈ D_eq, T_qr 1 r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrP : r ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
      have hcard : r.primeFactors.card = 2 * m + 1 := (Finset.mem_filter.mp hr).2
      have hsq : Squarefree r := hP.squarefree_of_dvd hrP
      have hmob : ((ArithmeticFunction.moebius r : ℤ) : ℝ) = -1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, cardFactors_of_squarefree hsq, hcard]
        push_cast; rw [pow_succ, pow_mul]; norm_num
      rw [hmob]; ring
    linarith only [hsplit, hneg]
  have hdiff_le : ∀ R : ℕ, R ≤ 2 * m + 1 →
      |U_sum q R - (1 / (q : ℝ)) * U_sum 1 R| ≤
        ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ 2 * m + 1),
          |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| := by
    intro R hR
    dsimp only [U_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ R),
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) * T_qr q r -
              (1 / (q : ℝ)) * (((ArithmeticFunction.moebius r : ℤ) : ℝ) * T_qr 1 r))|
        ≤ ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ R),
            |((ArithmeticFunction.moebius r : ℤ) : ℝ) * (T_qr q r - (1 / (q : ℝ)) * T_qr 1 r)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun r _ => by ring_nf
      _ ≤ ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ R),
            |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          calc |((ArithmeticFunction.moebius r : ℤ) : ℝ)| * |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r|
              ≤ 1 * |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| :=
                mul_le_mul_of_nonneg_right (abs_moebius_real_le_one r) (abs_nonneg _)
            _ = |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| := one_mul _
      _ ≤ ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ 2 * m + 1),
            |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.trans hR⟩)
            fun _ _ _ => abs_nonneg _
  have ⟨hLq, hUq⟩ := hbonf q
  have ⟨hL1, hU1⟩ := hbonf 1
  have h1 := hdiff_le (2 * m) (Nat.le_succ _)
  have h2 := hdiff_le (2 * m + 1) le_rfl
  rw [abs_sub_le_iff] at h1 h2 ⊢
  constructor
  · have hstep : S_Gk cfg N q₁ a₀ z q η t - (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t ≤
        (U_sum q (2 * m) - (1 / (q : ℝ)) * U_sum 1 (2 * m)) +
        (1 / (q : ℝ)) * (U_sum 1 (2 * m) - U_sum 1 (2 * m + 1)) := by
      have hmul : (1 / (q : ℝ)) * U_sum 1 (2 * m + 1) ≤ (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      linarith only [hUq, hmul]
    rw [hgap1] at hstep
    linarith only [hstep, h1.1]
  · have hstep : (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t - S_Gk cfg N q₁ a₀ z q η t ≤
        ((1 / (q : ℝ)) * U_sum 1 (2 * m + 1) - U_sum q (2 * m + 1)) +
        (1 / (q : ℝ)) * (U_sum 1 (2 * m) - U_sum 1 (2 * m + 1)) := by
      have hmul : (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t ≤ (1 / (q : ℝ)) * U_sum 1 (2 * m) :=
        mul_le_mul_of_nonneg_left hU1 (by positivity)
      linarith only [hLq, hmul]
    rw [hgap1] at hstep
    linarith only [hstep, h2.2]

/-- Exact bijection rewriting `T_qr(q', r)` as a sum over `a ∈ cfg.activeProducts N` of prime
counts in `Ioc A_a B_a` satisfying `(N - a * ℓ) ≡ a₀ [MOD q₁]` and `(q' * r) ∣ (N - a * ℓ)`. -/
private lemma T_qr_eq_sum_activeProducts {k : ℕ} (cfg : WindowConfig k)
    {N q₁ a₀ q' r : ℕ} {η t : ℝ} (hq' : 0 < q') (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (ht_hi : t ≤ (1 - η / 2) * (N : ℝ))
    (hN_pos : 0 < N)
    (hscale : ∀ a ∈ cfg.activeProducts N, 0 < a ∧ (a : ℝ) < (η / 2) * (N : ℝ)) :
    (∑ j ∈ (Finset.Icc 1 N).filter (fun j =>
          (η / 2) * (N : ℝ) < ((q' * j : ℕ) : ℝ) ∧ ((q' * j : ℕ) : ℝ) ≤ t ∧
          (q' * j) ≡ a₀ [MOD q₁] ∧ r ∣ j),
        (G_k cfg N (N - q' * j) : ℝ)) =
      ∑ a ∈ cfg.activeProducts N,
        (((Finset.Ioc (⌈((N : ℝ) - t) / (a : ℝ)⌉₊ - 1)
            (⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ - 1)).filter
          (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q' * r) ∣ (N - a * ℓ))).card : ℝ) := by
  let J := (Finset.Icc 1 N).filter (fun j =>
    (η / 2) * (N : ℝ) < ((q' * j : ℕ) : ℝ) ∧ ((q' * j : ℕ) : ℝ) ≤ t ∧
    (q' * j) ≡ a₀ [MOD q₁] ∧ r ∣ j)
  have hexpand : ∑ j ∈ J, (G_k cfg N (N - q' * j) : ℝ) =
      ∑ a ∈ cfg.activeProducts N,
        ((J.filter (fun j => a ∣ (N - q' * j) ∧ ((N - q' * j) / a).Prime)).card : ℝ) := by
    have h1 : ∀ j ∈ J, (G_k cfg N (N - q' * j) : ℝ) =
        ∑ a ∈ cfg.activeProducts N,
          if a ∣ (N - q' * j) ∧ ((N - q' * j) / a).Prime then (1 : ℝ) else 0 := by
      intro j _
      unfold G_k
      rw [Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by
        by_cases h1 : a ∣ (N - q' * j) <;> by_cases h2 : ((N - q' * j) / a).Prime <;> simp [h1, h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hexpand]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha_pos, ha_lt⟩ := hscale a ha
  have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  set A_a : ℕ := ⌈((N : ℝ) - t) / (a : ℝ)⌉₊ - 1
  set B_a : ℕ := ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ - 1
  have hNt_ge : (η / 2) * (N : ℝ) ≤ (N : ℝ) - t := by linarith only [ht_hi]
  have hceilA_pos : 1 ≤ ⌈((N : ℝ) - t) / (a : ℝ)⌉₊ := by
    have hgt : 1 < ((N : ℝ) - t) / (a : ℝ) := by
      rw [one_lt_div haR_pos]; linarith only [ha_lt, hNt_ge]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hceilB_pos : 1 ≤ ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ := by
    have hgt : 0 < (1 - η / 2) * (N : ℝ) / (a : ℝ) :=
      div_pos (by nlinarith only [hη1, hNR_pos]) haR_pos
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
  have hA_iff : ∀ ℓ : ℕ, A_a < ℓ ↔ (N : ℝ) - t ≤ (a : ℝ) * (ℓ : ℝ) := by
    intro ℓ
    have h1 : A_a < ℓ ↔ ⌈((N : ℝ) - t) / (a : ℝ)⌉₊ ≤ ℓ := by dsimp [A_a]; omega
    rw [h1, Nat.ceil_le, div_le_iff₀ haR_pos, mul_comm]
  have hB_iff : ∀ ℓ : ℕ, ℓ ≤ B_a ↔ (a : ℝ) * (ℓ : ℝ) < (1 - η / 2) * (N : ℝ) := by
    intro ℓ
    have h1 : ℓ ≤ B_a ↔ ℓ < ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ := by dsimp [B_a]; omega
    rw [h1, Nat.lt_ceil, lt_div_iff₀ haR_pos, mul_comm]
  congr 1
  refine Finset.card_bij (fun j _ => (N - q' * j) / a) ?_ ?_ ?_
  · intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨⟨_, _⟩, hlo, hhi, hmod, hrj⟩, ha_dvd, hprime⟩ := hj
    have hqj_lt : q' * j < N := by
      have h1 : ((q' * j : ℕ) : ℝ) < (N : ℝ) := by nlinarith only [hhi, ht_hi, hη0, hNR_pos]
      exact_mod_cast h1
    have hmul_eq : a * ((N - q' * j) / a) = N - q' * j := Nat.mul_div_cancel' ha_dvd
    have hsub_eq : N - a * ((N - q' * j) / a) = q' * j := by omega
    have haℓR : (a : ℝ) * (((N - q' * j) / a : ℕ) : ℝ) = (N : ℝ) - ((q' * j : ℕ) : ℝ) := by
      have : ((a * ((N - q' * j) / a) : ℕ) : ℝ) = ((N - q' * j : ℕ) : ℝ) := by exact_mod_cast hmul_eq
      rw [Nat.cast_mul, Nat.cast_sub hqj_lt.le] at this
      exact this
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨(hA_iff _).mpr (by linarith only [haℓR, hhi]),
      (hB_iff _).mpr (by linarith only [haℓR, hlo])⟩, hprime, by rwa [hsub_eq], ?_⟩
    rw [hsub_eq]
    obtain ⟨m, rfl⟩ := hrj
    exact ⟨m, by ring⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [J, Finset.mem_filter] at hj₁ hj₂
    have h1 : q' * j₁ < N := by
      have : ((q' * j₁ : ℕ) : ℝ) < (N : ℝ) := by nlinarith only [hj₁.1.2.2.1, ht_hi, hη0, hNR_pos]
      exact_mod_cast this
    have h2 : q' * j₂ < N := by
      have : ((q' * j₂ : ℕ) : ℝ) < (N : ℝ) := by nlinarith only [hj₂.1.2.2.1, ht_hi, hη0, hNR_pos]
      exact_mod_cast this
    have hsub : N - q' * j₁ = N - q' * j₂ := by
      rw [← Nat.mul_div_cancel' hj₁.2.1, ← Nat.mul_div_cancel' hj₂.2.1, heq]
    have hmul : q' * j₁ = q' * j₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq' hmul
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hℓ
    obtain ⟨⟨hA, hB⟩, hprime, hmod, hqr_dvd⟩ := hℓ
    have hle_t : (N : ℝ) - t ≤ (a : ℝ) * (ℓ : ℝ) := (hA_iff ℓ).mp hA
    have hlt_hi : (a : ℝ) * (ℓ : ℝ) < (1 - η / 2) * (N : ℝ) := (hB_iff ℓ).mp hB
    have haℓ_lt : a * ℓ < N := by
      have : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by
        rw [Nat.cast_mul]; nlinarith only [hlt_hi, hη0, hNR_pos]
      exact_mod_cast this
    have hq_dvd : q' ∣ N - a * ℓ := dvd_trans (dvd_mul_right q' r) hqr_dvd
    let j : ℕ := (N - a * ℓ) / q'
    have hqj_eq : q' * j = N - a * ℓ := Nat.mul_div_cancel' hq_dvd
    have hqjR : ((q' * j : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) * (ℓ : ℝ) := by
      rw [hqj_eq, Nat.cast_sub haℓ_lt.le, Nat.cast_mul]
    have hqj_pos : 0 < q' * j := by rw [hqj_eq]; omega
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
      rw [hj0, mul_zero] at hqj_pos; omega
    have hj_le : j ≤ N := by
      have : j ≤ q' * j := Nat.le_mul_of_pos_left j hq'
      exact this.trans (hqj_eq.symm ▸ Nat.sub_le N (a * ℓ))
    have hrj : r ∣ j := by
      obtain ⟨m, hm⟩ := hqr_dvd
      refine ⟨m, Nat.eq_of_mul_eq_mul_left hq' ?_⟩
      calc q' * j = N - a * ℓ := hqj_eq
        _ = q' * r * m := hm
        _ = q' * (r * m) := by ring
    have hsub_eq : N - q' * j = a * ℓ := by omega
    refine ⟨j, ?_, ?_⟩
    · simp only [J, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨hj_pos, hj_le⟩, by linarith only [hqjR, hlt_hi], by linarith only [hqjR, hle_t],
        by rwa [hqj_eq], hrj⟩, ?_, ?_⟩
      · rw [hsub_eq]; exact dvd_mul_right a ℓ
      · rw [hsub_eq, Nat.mul_div_cancel_left ℓ ha_pos]; exact hprime
    · rw [hsub_eq, Nat.mul_div_cancel_left ℓ ha_pos]

/-- Helper: eventual bound `z_N ^ (2 * ⌈A' * (log L + 3)⌉₊ + 1) ≤ N ^ δ₁`. -/
lemma eventually_zN_pow_K_le_rpow {ζ δ₁ : ℝ} (hζ1 : ζ < 1) (hδ₁ : 0 < δ₁) (A' : ℝ)
    (hA' : 0 < A') :
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ ζ)⌋₊
    ∀ᶠ N : ℕ in atTop,
      ((z_N N : ℝ)) ^ (2 * ⌈A' * (Real.log (Real.log (N : ℝ)) + 3)⌉₊ + 1) ≤ (N : ℝ) ^ δ₁ := by
  intro z_N
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hlittle := (isLittleO_log_rpow_atTop hdiff).comp_tendsto hlog_top
  have hrat : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 - ζ))
      atTop (𝓝 0) := by simpa [Function.comp_def] using hlittle.tendsto_div_nhds_zero
  have htop := (tendsto_rpow_atTop hdiff).comp hlog_top
  have hc_pos : 0 < δ₁ / (16 * (A' + 1)) := by positivity
  filter_upwards [hlog_top.eventually (eventually_gt_atTop 4),
      hrat.eventually (Iio_mem_nhds hc_pos),
      htop.eventually (eventually_gt_atTop (16 * (A' + 1) / δ₁)),
      eventually_gt_atTop (4 : ℕ)] with N hL4 hrt hgt hN4
  set L : ℝ := Real.log (N : ℝ)
  set K : ℕ := 2 * ⌈A' * (Real.log L + 3)⌉₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_pos : 0 < L := by linarith only [hL4]
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL4])
  have hK_le : (K : ℝ) ≤ 2 * (A' * (Real.log L + 3) + 1) + 1 := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ A' * (Real.log L + 3))
    dsimp [K]; push_cast; linarith only [hceil]
  have hK_le2 : (K : ℝ) ≤ 8 * (A' + 1) * (Real.log L + 1) := by
    nlinarith only [hK_le, hlogL_pos, hA']
  have hpow_pos : 0 < L ^ (1 - ζ) := Real.rpow_pos_of_pos hL_pos _
  have h1 : Real.log L < (δ₁ / (16 * (A' + 1))) * L ^ (1 - ζ) := (div_lt_iff₀ hpow_pos).mp hrt
  have h2 : (1 : ℝ) < (δ₁ / (16 * (A' + 1))) * L ^ (1 - ζ) := by
    dsimp only [Function.comp_def] at hgt
    have := mul_lt_mul_of_pos_left hgt hc_pos
    have hsimp : (δ₁ / (16 * (A' + 1))) * (16 * (A' + 1) / δ₁) = 1 := by
      have hne1 : δ₁ ≠ 0 := hδ₁.ne'
      have hne2 : (A' + 1) ≠ 0 := by linarith only [hA']
      field_simp [hne1, hne2]
    linarith only [this, hsimp]
  have hKLζ : (K : ℝ) * L ^ ζ ≤ δ₁ * L := by
    have hsum : Real.log L + 1 ≤ (δ₁ / (8 * (A' + 1))) * L ^ (1 - ζ) := by
      have hadd : δ₁ / (16 * (A' + 1)) + δ₁ / (16 * (A' + 1)) = δ₁ / (8 * (A' + 1)) := by
        have hne : (A' + 1) ≠ 0 := by linarith only [hA']
        field_simp [hne]; ring
      calc Real.log L + 1
          ≤ (δ₁ / (16 * (A' + 1))) * L ^ (1 - ζ) + (δ₁ / (16 * (A' + 1))) * L ^ (1 - ζ) := by
            linarith only [h1, h2]
        _ = (δ₁ / (16 * (A' + 1)) + δ₁ / (16 * (A' + 1))) * L ^ (1 - ζ) := by ring
        _ = (δ₁ / (8 * (A' + 1))) * L ^ (1 - ζ) := by rw [hadd]
    have hKmul : (K : ℝ) ≤ δ₁ * L ^ (1 - ζ) := by
      calc (K : ℝ) ≤ 8 * (A' + 1) * (Real.log L + 1) := hK_le2
        _ ≤ 8 * (A' + 1) * ((δ₁ / (8 * (A' + 1))) * L ^ (1 - ζ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = δ₁ * L ^ (1 - ζ) := by
            have hne : (A' + 1) ≠ 0 := by linarith only [hA']
            field_simp [hne]
    calc (K : ℝ) * L ^ ζ ≤ (δ₁ * L ^ (1 - ζ)) * L ^ ζ :=
          mul_le_mul_of_nonneg_right hKmul (Real.rpow_nonneg hL_pos.le _)
      _ = δ₁ * (L ^ (1 - ζ) * L ^ ζ) := by ring
      _ = δ₁ * L := by rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
  have hz_le : (z_N N : ℝ) ≤ Real.exp (L ^ ζ) := Nat.floor_le (Real.exp_pos _).le
  calc (z_N N : ℝ) ^ K ≤ (Real.exp (L ^ ζ)) ^ K := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le K
    _ = Real.exp ((K : ℝ) * L ^ ζ) := (Real.exp_nat_mul _ K).symm
    _ ≤ Real.exp (δ₁ * L) := Real.exp_le_exp.mpr hKLζ
    _ = (N : ℝ) ^ δ₁ := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]

/-- Helper: tail bound `∑_{r ∣ primorial z, ω(r) = K} 1 / φ(r) ≤ L ^ (-A - 1)` when
`K = 2 * ⌈A' * (log L + 3)⌉₊ + 1` with `A' = max A 0 + 12`, `4 < L`, `3 ≤ z ≤ N`. -/
private lemma primorial_inv_totient_tail_le {z N : ℕ} {A : ℝ}
    (hz : 3 ≤ z) (hzN : z ≤ N) (hL4 : 4 < Real.log (N : ℝ)) :
    let L := Real.log (N : ℝ)
    let K := 2 * ⌈(max A 0 + 12) * (Real.log L + 3)⌉₊ + 1
    ∑ r ∈ (primorial z).divisors.filter (fun r => r.primeFactors.card = K),
      (1 : ℝ) / (Nat.totient r : ℝ) ≤ L ^ (-A - 1) := by
  intro L K
  set A' : ℝ := max A 0 + 12
  set P : ℕ := primorial z
  have hP_sq : Squarefree P := squarefree_primorial z
  have hL_pos : 0 < L := by linarith only [hL4]
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith only [hL4])
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  set S_p : ℝ := ∑ p ∈ P.primeFactors, (1 : ℝ) / ((p : ℝ) - 1)
  have hS_p_nn : 0 ≤ S_p := Finset.sum_nonneg fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact one_div_nonneg.mpr (by linarith only [hp2])
  have hS_p_le : S_p ≤ 2 * (Real.log L + 2) := by
    have h1 : S_p ≤ 2 * ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      dsimp only [S_p]; rw [primeFactors_primorial, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h2 := sum_prime_inv_le (show 2 ≤ z by omega)
    have hlogz : Real.log (z : ℝ) ≤ L := Real.log_le_log hz_pos (by exact_mod_cast hzN)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hll : Real.log (Real.log (z : ℝ)) ≤ Real.log L := Real.log_le_log hlogz_pos hlogz
    linarith only [h1, h2, hll]
  have hpow_eq : ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K),
        (1 : ℝ) / (Nat.totient r : ℝ) =
      ∑ T ∈ P.primeFactors.powersetCard K, ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hP_sq, ← Finset.sum_filter]
    have hfilt : P.primeFactors.powerset.filter (fun T => (∏ p ∈ T, p).primeFactors.card = K) =
        P.primeFactors.powersetCard K := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hc⟩; rw [(prod_subset_primeFactors_props hP_sq hsub).2.2.1] at hc; exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩; refine ⟨hsub, ?_⟩
        rw [(prod_subset_primeFactors_props hP_sq hsub).2.2.1]; exact hc
    rw [hfilt]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsub := (Finset.mem_powersetCard.mp hT).1
    have hprops := prod_subset_primeFactors_props hP_sq hsub
    rw [totient_of_squarefree hprops.2.1, hprops.2.2.1, Nat.cast_prod, one_div,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
    rw [Nat.cast_sub (by omega), Nat.cast_one, one_div]
  have hK_ge : 2 * A' * (Real.log L + 3) ≤ (K : ℝ) := by
    have hceil := Nat.le_ceil (A' * (Real.log L + 3))
    dsimp [K, A']; push_cast; linarith only [hceil]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hratio : Real.exp 1 * S_p / (K : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hK_pos]
    have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hA'12 : (12 : ℝ) ≤ A' := by dsimp [A']; linarith only [le_max_right A 0]
    have h1 : Real.exp 1 * S_p ≤ 6 * (Real.log L + 2) := by
      calc Real.exp 1 * S_p ≤ 3 * (2 * (Real.log L + 2)) :=
            mul_le_mul he3 hS_p_le hS_p_nn (by norm_num)
        _ = 6 * (Real.log L + 2) := by ring
    nlinarith only [h1, hK_ge, hA'12, hlogL_pos]
  have hstep1 : S_p ^ K / (K.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ K := by
    have hfac := pow_div_factorial_le_exp K
    have hrew : S_p ^ K / (K.factorial : ℝ) =
        (S_p / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) := by
      rw [div_pow]; field_simp [pow_ne_zero K hK_pos.ne']
    rw [hrew]
    calc (S_p / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ))
        ≤ (S_p / (K : ℝ)) ^ K * Real.exp (K : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (pow_nonneg (div_nonneg hS_p_nn hK_pos.le) K)
      _ = (S_p / (K : ℝ)) ^ K * (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ = (Real.exp 1 * S_p / (K : ℝ)) ^ K := by rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) hratio K
  have hstep2 : (1 / 2 : ℝ) ^ K ≤ L ^ (-A - 1) := by
    have hhalf : (1 / 2 : ℝ) ^ K = Real.exp (-(K : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    rw [hhalf, Real.rpow_def_of_pos hL_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hA'_ge : A + 1 ≤ A' := by dsimp [A']; linarith only [le_max_left A 0]
    have hA'_nn : 0 ≤ A' := by dsimp [A']; linarith only [le_max_right A 0]
    nlinarith only [hK_ge, hlog2, hA'_ge, hA'_nn, hlogL_pos]
  calc ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), (1 : ℝ) / (Nat.totient r : ℝ)
      = ∑ T ∈ P.primeFactors.powersetCard K, ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) := hpow_eq
    _ ≤ S_p ^ K / (K.factorial : ℝ) :=
        sum_powersetCard_prod_le P.primeFactors (fun p => (1 : ℝ) / ((p : ℝ) - 1))
          (fun p hp => one_div_nonneg.mpr (by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            linarith only [hp2])) K
    _ ≤ L ^ (-A - 1) := hstep1.trans hstep2

/-- Single-`(q', r, a)` prime count approximation via CRT and `qrh_prime_ap_sum`. -/
private lemma typeI_cnt_ap_bound {N q₁ a₀ z q' r a A_a B_a : ℕ}
    {σ₀ δ₁ η C_π : ℝ}
    (hN4 : 4 < N) (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hσ₁_pos : 0 < (1 + σ₀) / 2) (h4δ_le1 : 4 * δ₁ ≤ 1) (hC_π_pos : 0 < C_π)
    (hadm : AdmissibleResidue N q₁ a₀)
    (hq'_rough : isRough z q') (hq'_le : (q' : ℝ) ≤ (N : ℝ) ^ (2 * δ₁)) (hq'N : Nat.Coprime q' N)
    (hrP : r ∣ primorial z) (hr1 : 1 ≤ r) (hrR : (r : ℝ) ≤ (N : ℝ) ^ δ₁)
    (hq1N : (q₁ : ℝ) ≤ (N : ℝ) ^ δ₁) (hq1_z : q₁ < z)
    (ha_pos : 0 < a) (ha_q1 : Nat.Coprime a q₁) (haN : Nat.Coprime a N) (ha_le_z : a ≤ z)
    (hA_gt_z : z < A_a) (hA_ge2 : 2 ≤ A_a) (hAB : A_a ≤ B_a)
    (hB_le : (B_a : ℝ) ≤ (N : ℝ) / (a : ℝ))
    (hB_lt : (B_a : ℝ) < (1 - η / 2) * (N : ℝ) / (a : ℝ))
    (hC_π : ∀ (Q : ℕ) [NeZero Q] (b : ℕ), Nat.Coprime b Q → ∀ x : ℝ, 2 ≤ x →
      |(∑ _p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
        (1 / (Nat.totient Q : ℝ)) * (∫ u in (2 : ℝ)..x, 1 / Real.log u)| ≤
        C_π * x ^ ((1 + σ₀) / 2) * (Real.log ((Q : ℝ) * x + 2)) ^ 2) :
    |((((Finset.Ioc A_a B_a).filter
          (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q' * r) ∣ (N - a * ℓ))).card : ℝ)) -
      (if Nat.Coprime r N ∧ Nat.Coprime r a ∧ Nat.Coprime r q₁ then
        (1 / (Nat.totient (q' * (r * q₁)) : ℝ)) * (∫ u in (A_a : ℝ)..(B_a : ℝ), 1 / Real.log u) else 0)| ≤
      32 * C_π * (N : ℝ) ^ ((1 + σ₀) / 2) * (Real.log (N : ℝ)) ^ 2 := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  set L : ℝ := Real.log (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hq'_pos : 0 < q' := hq'_rough.1
  split_ifs with hcop
  · have hq'_q1 : Nat.Coprime q' q₁ := isRough_coprime_of_le hq'_rough hq₁ hq1_z.le
    have hq'_r : Nat.Coprime q' r := isRough_coprime_dvd_primorial hq'_rough hrP
    have hq'_a : Nat.Coprime q' a := isRough_coprime_of_le hq'_rough ha_pos ha_le_z
    obtain ⟨b, hb_cop, hb_iff⟩ := exists_coprime_residue_crt hadm hq'_pos hr1
      hq'_q1 hq'_r hcop.2.2 hq'N hcop.1 hq'_a.symm hcop.2.1.symm ha_q1
    set Q : ℕ := q' * (r * q₁)
    have hQ_pos : 0 < Q := Nat.mul_pos hq'_pos (Nat.mul_pos hr1 hq₁)
    have : NeZero Q := ⟨hQ_pos.ne'⟩
    have hcnt_eq : ((((Finset.Ioc A_a B_a).filter
          (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q' * r) ∣ (N - a * ℓ))).card : ℝ)) =
        (∑ _p ∈ (Finset.Icc 2 B_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
        (∑ _p ∈ (Finset.Icc 2 A_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) := by
      have hfilt_eq : (Finset.Ioc A_a B_a).filter
            (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q' * r) ∣ (N - a * ℓ)) =
          (Finset.Ioc A_a B_a).filter (fun ℓ => ℓ.Prime ∧ ℓ ≡ b [MOD Q]) := by
        refine Finset.filter_congr fun ℓ hℓ => ?_
        have hℓ_le : ℓ ≤ B_a := (Finset.mem_Ioc.mp hℓ).2
        have haℓ_le : a * ℓ ≤ N := by
          have h1 : (a : ℝ) * (ℓ : ℝ) ≤ (N : ℝ) := by
            calc (a : ℝ) * (ℓ : ℝ) ≤ (a : ℝ) * (B_a : ℝ) :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ_le) (Nat.cast_nonneg a)
              _ ≤ (a : ℝ) * ((N : ℝ) / (a : ℝ)) :=
                  mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg a)
              _ = (N : ℝ) := mul_div_cancel₀ _ (by exact_mod_cast ha_pos.ne')
          exact_mod_cast h1
        exact and_congr_right fun _ => hb_iff ℓ haℓ_le
      rw [hfilt_eq]
      have hdisj : Disjoint ((Finset.Icc 2 A_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]))
          ((Finset.Ioc A_a B_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q])) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      have hunion : (Finset.Icc 2 B_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]) =
          (Finset.Icc 2 A_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]) ∪
          (Finset.Ioc A_a B_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
        constructor
        · rintro ⟨⟨hp2, hpB⟩, hpr⟩
          by_cases hpA : p ≤ A_a
          · exact Or.inl ⟨⟨hp2, hpA⟩, hpr⟩
          · exact Or.inr ⟨⟨by omega, hpB⟩, hpr⟩
        · rintro (⟨⟨hp2, hpA⟩, hpr⟩ | ⟨⟨hpA, hpB⟩, hpr⟩)
          · exact ⟨⟨hp2, hpA.trans hAB⟩, hpr⟩
          · exact ⟨⟨by omega, hpB⟩, hpr⟩
      rw [hunion, Finset.sum_union hdisj]; simp
    have hli_split : (∫ u in (A_a : ℝ)..(B_a : ℝ), 1 / Real.log u) =
        (∫ u in (2 : ℝ)..(B_a : ℝ), 1 / Real.log u) - (∫ u in (2 : ℝ)..(A_a : ℝ), 1 / Real.log u) := by
      have hint : ∀ x : ℝ, 2 ≤ x → IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume 2 x := by
        intro x hx
        refine ContinuousOn.intervalIntegrable_of_Icc hx fun u hu => ?_
        have hu0 : u ≠ 0 := by linarith [hu.1]
        have hlog0 : Real.log u ≠ 0 := (Real.log_pos (by linarith [hu.1])).ne'
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
      have hintAB : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) volume (A_a : ℝ) (B_a : ℝ) := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hAB) fun u hu => ?_
        have hu2 : (2 : ℝ) ≤ u := (by exact_mod_cast hA_ge2 : (2 : ℝ) ≤ (A_a : ℝ)).trans hu.1
        have hu0 : u ≠ 0 := by linarith
        have hlog0 : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint (A_a : ℝ) (by exact_mod_cast hA_ge2)) hintAB
      linarith only [hadd]
    have hB_ap := hC_π Q b hb_cop (B_a : ℝ) (by exact_mod_cast (hA_ge2.trans hAB))
    have hA_ap := hC_π Q b hb_cop (A_a : ℝ) (by exact_mod_cast hA_ge2)
    rw [Nat.floor_natCast] at hB_ap hA_ap
    have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (4 * δ₁) := by
      calc (Q : ℝ) = (q' : ℝ) * ((r : ℝ) * (q₁ : ℝ)) := by dsimp [Q]; push_cast; ring
        _ ≤ (N : ℝ) ^ (2 * δ₁) * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ δ₁) :=
            mul_le_mul hq'_le (mul_le_mul hrR hq1N (Nat.cast_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = (N : ℝ) ^ (4 * δ₁) := by
            rw [← Real.rpow_add hNR_pos, ← Real.rpow_add hNR_pos]; congr 1; ring
    have hB_le_N : (B_a : ℝ) ≤ (N : ℝ) :=
      hB_le.trans (div_le_self hNR_pos.le (by exact_mod_cast ha_pos))
    have hA_le_N : (A_a : ℝ) ≤ (N : ℝ) := (by exact_mod_cast hAB : (A_a : ℝ) ≤ (B_a : ℝ)).trans hB_le_N
    have hlog_bd : ∀ x : ℝ, 2 ≤ x → x ≤ (N : ℝ) → Real.log ((Q : ℝ) * x + 2) ≤ 4 * L := by
      intro x _ hxN
      have hQN : (Q : ℝ) ≤ (N : ℝ) := hQ_le.trans
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) h4δ_le1).trans_eq
          (Real.rpow_one _))
      have hle : (Q : ℝ) * x + 2 ≤ (N : ℝ) ^ 4 := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
        have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN2]
        have h1 : (Q : ℝ) * x ≤ (N : ℝ) * (N : ℝ) := mul_le_mul hQN hxN (by linarith) hNR_pos.le
        have h2 : (N : ℝ) * (N : ℝ) + 2 ≤ (N : ℝ) ^ 2 + (N : ℝ) ^ 2 := by nlinarith only [hN2]
        have h3 : (N : ℝ) ^ 2 + (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by nlinarith only [hNsq]
        linarith only [h1, h2, h3]
      calc Real.log ((Q : ℝ) * x + 2) ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) hle
        _ = 4 * L := by rw [Real.log_pow]; push_cast; rfl
    have hB_err : C_π * (B_a : ℝ) ^ σ₁ * (Real.log ((Q : ℝ) * (B_a : ℝ) + 2)) ^ 2 ≤
        16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
      have h1 : (B_a : ℝ) ^ σ₁ ≤ (N : ℝ) ^ σ₁ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le_N hσ₁_pos.le
      have h2 : (Real.log ((Q : ℝ) * (B_a : ℝ) + 2)) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) * (B_a : ℝ) by positivity]))
          (hlog_bd _ (by exact_mod_cast (hA_ge2.trans hAB)) hB_le_N) 2
      calc C_π * (B_a : ℝ) ^ σ₁ * (Real.log ((Q : ℝ) * (B_a : ℝ) + 2)) ^ 2
          ≤ C_π * (N : ℝ) ^ σ₁ * (4 * L) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_π_pos.le) h2 (sq_nonneg _) (by positivity)
        _ = 16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by ring
    have hA_err : C_π * (A_a : ℝ) ^ σ₁ * (Real.log ((Q : ℝ) * (A_a : ℝ) + 2)) ^ 2 ≤
        16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
      have h1 : (A_a : ℝ) ^ σ₁ ≤ (N : ℝ) ^ σ₁ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_N hσ₁_pos.le
      have h2 : (Real.log ((Q : ℝ) * (A_a : ℝ) + 2)) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) * (A_a : ℝ) by positivity]))
          (hlog_bd _ (by exact_mod_cast hA_ge2) hA_le_N) 2
      calc C_π * (A_a : ℝ) ^ σ₁ * (Real.log ((Q : ℝ) * (A_a : ℝ) + 2)) ^ 2
          ≤ C_π * (N : ℝ) ^ σ₁ * (4 * L) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_π_pos.le) h2 (sq_nonneg _) (by positivity)
        _ = 16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by ring
    rw [hcnt_eq, hli_split]
    set E_B : ℝ := (∑ _p ∈ (Finset.Icc 2 B_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
      (1 / (Nat.totient Q : ℝ)) * (∫ u in (2 : ℝ)..(B_a : ℝ), 1 / Real.log u)
    set E_A : ℝ := (∑ _p ∈ (Finset.Icc 2 A_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
      (1 / (Nat.totient Q : ℝ)) * (∫ u in (2 : ℝ)..(A_a : ℝ), 1 / Real.log u)
    have hsub_eq :
        ((∑ _p ∈ (Finset.Icc 2 B_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ)) -
          (∑ _p ∈ (Finset.Icc 2 A_a).filter (fun p => p.Prime ∧ p ≡ b [MOD Q]), (1 : ℝ))) -
        (1 / (Nat.totient Q : ℝ)) *
          ((∫ u in (2 : ℝ)..(B_a : ℝ), 1 / Real.log u) - (∫ u in (2 : ℝ)..(A_a : ℝ), 1 / Real.log u)) =
        E_B - E_A := by dsimp [E_B, E_A]; ring
    rw [hsub_eq]
    calc |E_B - E_A| ≤ |E_B| + |E_A| := abs_sub E_B E_A
      _ ≤ 16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 + 16 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 :=
          add_le_add (hB_ap.trans hB_err) (hA_ap.trans hA_err)
      _ = 32 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by ring
  · rw [sub_zero]
    have hempty : (Finset.Ioc A_a B_a).filter
        (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q' * r) ∣ (N - a * ℓ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ℓ hℓ ⟨hℓp, hmod, hqr⟩
      have hℓz : z < ℓ := lt_trans hA_gt_z (Finset.mem_Ioc.mp hℓ).1
      have hℓ_le : ℓ ≤ B_a := (Finset.mem_Ioc.mp hℓ).2
      have haℓ_lt : a * ℓ < N := by
        have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
        have h1 : (a : ℝ) * (ℓ : ℝ) < (1 - η / 2) * (N : ℝ) := by
          have hℓB : (ℓ : ℝ) ≤ (B_a : ℝ) := by exact_mod_cast hℓ_le
          have h2 : (ℓ : ℝ) < (1 - η / 2) * (N : ℝ) / (a : ℝ) := lt_of_le_of_lt hℓB hB_lt
          have h3 := (lt_div_iff₀ haR_pos).mp h2
          linarith only [h3]
        have h2 : ((a * ℓ : ℕ) : ℝ) < (N : ℝ) := by rw [Nat.cast_mul]; nlinarith only [h1, hη0, hNR_pos]
        exact_mod_cast h2
      exact hcop (coprime_of_prime_sol_dvd hadm haN hrP hℓp hℓz haℓ_lt hmod
        (dvd_trans (dvd_mul_left r q') hqr))
    rw [hempty, Finset.card_empty, Nat.cast_zero, abs_zero]
    positivity

/-- **Type I Comparison Lemma (Section 5.2)**:
Under `QRH σ₀`, for fixed `p : ParamSet`, `cfg : WindowConfig p.k` (with `∀ i, cfg.α i ≤ p.β`),
fixed `q₁ ≥ 1`, `η ∈ (0, 1/10]`, `δ₁ = (1 - (1 + σ₀) / 2) / 20`, and any `A : ℝ`:
eventually for all `N`, all admissible residues `a₀ [MOD q₁]`, all `z`-rough `q ≤ N^(2δ₁)`
coprime to `N`, and all `t ∈ [(η/2)N, (1 - η/2)N]`:
`|S_Gk cfg N q₁ a₀ z q η t - (1 / q) * S_Gk cfg N q₁ a₀ z 1 η t| ≤ C * (N / q) * (log N)^(-A)`. -/
theorem typeI_comparison_lemma {σ₀ η : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k) (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ))
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (A : ℝ) :
    let δ₁ : ℝ := (1 - (1 + σ₀) / 2) / 20
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
    ∃ C > 0, ∀ᶠ N : ℕ in atTop,
      ∀ (a₀ q : ℕ), AdmissibleResidue N q₁ a₀ →
        (q : ℝ) ≤ (N : ℝ) ^ (2 * δ₁) → isRough (z_N N) q → Nat.Coprime q N →
        ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
          |S_Gk cfg N q₁ a₀ (z_N N) q η t -
            (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ (z_N N) 1 η t| ≤
            C * ((N : ℝ) / (q : ℝ)) * (Real.log (N : ℝ)) ^ (-A) := by
  intro δ₁ z_N
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; linarith [hQRH.1]
  have hσ₁_lt : σ₁ < 1 := by dsimp [σ₁]; linarith [hQRH.2.1]
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [hQRH.2.1]
  have hζ_pos : (0 : ℝ) < (p.ζ : ℝ) :=
    lt_trans (by exact_mod_cast p.β_pos : (0 : ℝ) < (p.β : ℝ))
      (by exact_mod_cast p.hβ_lt_ζ : (p.β : ℝ) < (p.ζ : ℝ))
  have hζ_lt1 : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  obtain ⟨C_π, hC_π_pos, hC_π⟩ := qrh_prime_ap_sum hQRH
  obtain ⟨_, _, hscales⟩ := eventually_window_scales_TypeI p cfg hcfg_α hq₁ hη0 hδ₁_pos
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set A' : ℝ := max A 0 + 12
  have hA'_pos : 0 < A' := by dsimp [A']; linarith [le_max_right A 0]
  have hpow_zK := eventually_zN_pow_K_le_rpow hζ_lt1 hδ₁_pos A' hA'_pos
  have hdec_z : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(Real.log (N : ℝ)) ^ (p.ζ : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-A') := by
    simpa using eventually_exp_neg_rpow_le_log_rpow zero_lt_one hζ_pos A'
  have hdec_err : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(10 * δ₁)) ≤ (Real.log (N : ℝ)) ^ (-A') :=
    eventually_rpow_neg_le_log_rpow (by positivity) A'
  have hN_big : ∀ᶠ N : ℕ in atTop, (q₁ : ℝ) ≤ (N : ℝ) ^ δ₁ := by
    have htop := (tendsto_rpow_atTop hδ₁_pos).comp tendsto_natCast_atTop_atTop
    exact htop.eventually (eventually_ge_atTop (q₁ : ℝ))
  set C : ℝ := 512 * C_π + 512
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hscales, hpow_zK, hdec_z, hdec_err, hN_big,
      hlog_top.eventually (eventually_gt_atTop 4), eventually_gt_atTop (4 : ℕ)]
    with N hsc hzk hdz hde hq1N hL4 hN4
  obtain ⟨_, _, hscale_lt_z, hscale_δ, hlam_q1, _, hsz_lt, _, hq1_lt_z, hz_ge3⟩ := hsc
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := z_N N
  have hz3 : 3 ≤ z := hz_ge3
  have hq1_z : q₁ < z := hq1_lt_z
  set P : ℕ := primorial z
  set m : ℕ := ⌈A' * (Real.log L + 3)⌉₊
  set K : ℕ := 2 * m + 1
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hz_le_N : z ≤ N := by
    have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ (p.ζ : ℝ)) := Nat.floor_le (Real.exp_pos _).le
    have hLζ : L ^ (p.ζ : ℝ) ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 hζ_lt1.le).trans_eq (Real.rpow_one L)
    exact_mod_cast hz_le_exp.trans ((Real.exp_le_exp.mpr hLζ).trans_eq (Real.exp_log hNR_pos))
  have hinv_z : (1 : ℝ) / (z : ℝ) ≤ 2 * L ^ (-A') := by
    have hz_ge_half : Real.exp (L ^ (p.ζ : ℝ)) / 2 ≤ (z : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Real.exp (L ^ (p.ζ : ℝ)))
      have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      linarith only [h1, hzR]
    calc (1 : ℝ) / (z : ℝ) ≤ (1 : ℝ) / (Real.exp (L ^ (p.ζ : ℝ)) / 2) :=
          one_div_le_one_div_of_le (by positivity) hz_ge_half
      _ = 2 * Real.exp (-(L ^ (p.ζ : ℝ))) := by rw [Real.exp_neg]; field_simp
      _ ≤ 2 * L ^ (-A') := mul_le_mul_of_nonneg_left hdz (by norm_num)
  have h2L_div_z : 2 * L / (z : ℝ) ≤ 1 / 2 := by
    have h1 : L * L ^ (-A') ≤ L ^ (-(11 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      dsimp [A']; linarith only [le_max_right A 0]
    have h2 : L ^ (-(11 : ℝ)) ≤ (1 / 8 : ℝ) := by
      calc L ^ (-(11 : ℝ)) ≤ (4 : ℝ) ^ (-(11 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hL4.le (by norm_num)
        _ = ((4 : ℝ) ^ (11 : ℕ))⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_cast
        _ ≤ 1 / 8 := by norm_num
    calc 2 * L / (z : ℝ) = 2 * L * ((1 : ℝ) / (z : ℝ)) := by ring
      _ ≤ 2 * L * (2 * L ^ (-A')) := mul_le_mul_of_nonneg_left hinv_z (by positivity)
      _ = 4 * (L * L ^ (-A')) := by ring
      _ ≤ 4 * (1 / 8) := by linarith only [h1, h2]
      _ = 1 / 2 := by norm_num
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
  have hsum_A_inv : ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ) ≤ 2 * L := by
    have hsub : cfg.activeProducts N ⊆ Finset.Icc 1 z := by
      intro a ha
      have ha_pos := (activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1).1
      have ha_le : (a : ℝ) ≤ (z : ℝ) := (WindowConfig.activeProduct_le_scaleUpper ha).trans hscale_lt_z.le
      exact Finset.mem_Icc.mpr ⟨ha_pos, by exact_mod_cast ha_le⟩
    calc ∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log (z : ℝ) := harmonic_sum_le_one_add_log (by omega)
      _ ≤ 1 + L := by linarith only [Real.log_le_log hz_pos (by exact_mod_cast hz_le_N : (z : ℝ) ≤ (N : ℝ))]
      _ ≤ 2 * L := by linarith only [hL4]
  have hdiv_bd := divisors_primorial_card_le_bound (show 1 ≤ z by omega) K
  have hcard_D : ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) ≤ (N : ℝ) ^ δ₁ :=
    hdiv_bd.2.trans hzk
  have hsum_inv_phi : ∑ r ∈ P.divisors, (1 : ℝ) / (Nat.totient r : ℝ) ≤ 8 * L := by
    rw [sum_divisors_primorial_inv_totient]
    have h1 := V_z_inv_le (show 1 ≤ z by omega)
    have hlog2z : Real.log (2 * (z : ℝ)) ≤ 2 * L := by
      rw [Real.log_mul (by norm_num) hz_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      linarith only [hlog2, Real.log_le_log hz_pos (by exact_mod_cast hz_le_N : (z : ℝ) ≤ (N : ℝ)), hL4]
    linarith only [h1, hlog2z]
  have htail_phi :
      ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), (1 : ℝ) / (Nat.totient r : ℝ) ≤
        L ^ (-A - 1) := primorial_inv_totient_tail_le hz_ge3 hz_le_N hL4
  intro a₀ q hadm hq_le hq_rough hqN t ht
  have hq_pos : 0 < q := hq_rough.1
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_le_N : q ≤ N := by
    have h2δ_lt1 : 2 * δ₁ ≤ 1 := by dsimp [δ₁]; linarith [hQRH.1]
    exact_mod_cast hq_le.trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) h2δ_lt1).trans_eq
        (Real.rpow_one _))
  have htot_diff := totient_inv_sub_inv_le hz_ge3 (show 2 ≤ N by omega) hq_rough hq_le_N h2L_div_z
  have hbonf := S_Gk_bonferroni_bound cfg N q₁ a₀ z q m hq_pos η t
  dsimp only at hbonf
  set T_qr : ℕ → ℕ → ℝ := fun q' r =>
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j =>
        (η / 2) * (N : ℝ) < ((q' * j : ℕ) : ℝ) ∧ ((q' * j : ℕ) : ℝ) ≤ t ∧
        (q' * j) ≡ a₀ [MOD q₁] ∧ r ∣ j),
      (G_k cfg N (N - q' * j) : ℝ)
  have hscale_a : ∀ a ∈ cfg.activeProducts N, 0 < a ∧ (a : ℝ) < (η / 2) * (N : ℝ) := by
    intro a ha
    refine ⟨(activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1).1, ?_⟩
    have ha_le : (a : ℝ) ≤ cfg.activeScaleUpper N := WindowConfig.activeProduct_le_scaleUpper ha
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have h1 : cfg.activeScaleUpper N ≤ cfg.activeScaleUpper N * (z : ℝ) :=
      le_mul_of_one_le_right (by linarith only [ha_le, Nat.cast_nonneg (α := ℝ) a]) hz1
    linarith only [ha_le, h1, hsz_lt, hη0, hNR_pos]
  let A_a : ℕ → ℕ := fun a => ⌈((N : ℝ) - t) / (a : ℝ)⌉₊ - 1
  let B_a : ℕ → ℕ := fun a => ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ - 1
  let li_int : ℕ → ℝ := fun a => ∫ u in ((A_a a : ℝ))..((B_a a : ℝ)), 1 / Real.log u
  have hAB_props : ∀ a ∈ cfg.activeProducts N,
      z < A_a a ∧ 2 ≤ A_a a ∧ A_a a ≤ B_a a ∧ (B_a a : ℝ) ≤ (N : ℝ) / (a : ℝ) ∧
      0 ≤ li_int a ∧ li_int a ≤ 2 * (N : ℝ) / (a : ℝ) := by
    intro a ha
    have ha_pos := (hscale_a a ha).1
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have ha_le : (a : ℝ) ≤ cfg.activeScaleUpper N := WindowConfig.activeProduct_le_scaleUpper ha
    have hNt_ge : (η / 2) * (N : ℝ) ≤ (N : ℝ) - t := by linarith only [ht.2]
    have haz_lt : (a : ℝ) * (z : ℝ) < (η / 16) * (N : ℝ) :=
      (mul_le_mul_of_nonneg_right ha_le hz_pos.le).trans_lt hsz_lt
    have hgt : (z : ℝ) + 2 < ((N : ℝ) - t) / (a : ℝ) := by
      rw [lt_div_iff₀ haR_pos]
      have hz_ge3R : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge3
      nlinarith only [haz_lt, hNt_ge, hz_ge3R, haR_pos]
    have hA_gt_z : z < A_a a := by
      have hceil : z + 2 ≤ ⌈((N : ℝ) - t) / (a : ℝ)⌉₊ := by
        have hlt : ((z + 2 : ℕ) : ℝ) < ((N : ℝ) - t) / (a : ℝ) := by push_cast; exact hgt
        exact_mod_cast (hlt.trans_le (Nat.le_ceil _)).le
      dsimp [A_a]; omega
    have hA_ge2 : 2 ≤ A_a a := by omega
    have hAB : A_a a ≤ B_a a :=
      Nat.sub_le_sub_right (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith only [ht.1]) haR_pos.le)) 1
    have hB_le : (B_a a : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
      have hceil_pos : 1 ≤ ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (by nlinarith only [hη1, hNR_pos]) haR_pos)).ne'
      have hlt : B_a a < ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ := by dsimp [B_a]; omega
      have h1 : (B_a a : ℝ) < (1 - η / 2) * (N : ℝ) / (a : ℝ) := Nat.lt_ceil.mp hlt
      have h2 : (1 - η / 2) * (N : ℝ) / (a : ℝ) ≤ (N : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hη0, hNR_pos]) haR_pos.le
      linarith only [h1, h2]
    have hAR_ge2 : (2 : ℝ) ≤ (A_a a : ℝ) := by exact_mod_cast hA_ge2
    have hABR : (A_a a : ℝ) ≤ (B_a a : ℝ) := by exact_mod_cast hAB
    have hli_nn : 0 ≤ li_int a :=
      intervalIntegral.integral_nonneg hABR fun u hu =>
        one_div_nonneg.mpr (Real.log_nonneg (by linarith only [hAR_ge2, hu.1]))
    have hli_le : li_int a ≤ 2 * (N : ℝ) / (a : ℝ) := by
      have hpt : ∀ u ∈ Set.uIoc (A_a a : ℝ) (B_a a : ℝ), ‖(1 : ℝ) / Real.log u‖ ≤ 2 := by
        intro u hu
        rw [Set.uIoc_of_le hABR] at hu
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hlogu : (1 / 2 : ℝ) < Real.log u :=
          hlog2.trans_le (Real.log_le_log (by norm_num) (by linarith only [hAR_ge2, hu.1]))
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (by linarith only [hlogu]))]
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlogu.le
        linarith only [this]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, abs_of_nonneg hli_nn, abs_of_nonneg (sub_nonneg.mpr hABR)] at hbd
      have hdiff : (B_a a : ℝ) - (A_a a : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
        linarith only [hB_le, Nat.cast_nonneg (α := ℝ) (A_a a)]
      rw [mul_div_assoc]; linarith only [hbd, hdiff]
    exact ⟨hA_gt_z, hA_ge2, hAB, hB_le, hli_nn, hli_le⟩
  let cnt : ℕ → ℕ → ℕ → ℝ := fun q' r a =>
    (((Finset.Ioc (A_a a) (B_a a)).filter
      (fun ℓ => ℓ.Prime ∧ (N - a * ℓ) ≡ a₀ [MOD q₁] ∧ (q' * r) ∣ (N - a * ℓ))).card : ℝ)
  have hcnt_bound : ∀ (q' r a : ℕ),
      isRough z q' → (q' : ℝ) ≤ (N : ℝ) ^ (2 * δ₁) → Nat.Coprime q' N →
      r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K) →
      a ∈ cfg.activeProducts N →
      |cnt q' r a -
        (if Nat.Coprime r N ∧ Nat.Coprime r a ∧ Nat.Coprime r q₁ then
          (1 / (Nat.totient (q' * (r * q₁)) : ℝ)) * li_int a else 0)| ≤
      32 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
    intro q' r a hq'_rough hq'_le hq'N hr ha
    have hrP : r ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
    have ⟨hr1, hr_le⟩ := hdiv_bd.1 r hr
    have ⟨hA_gt_z, hA_ge2, hAB, hB_le, _, _⟩ := hAB_props a ha
    have ⟨ha_pos, ha_q1⟩ := activeProduct_pos_and_coprime_q1 hq₁ ha hlam_q1
    have haN : Nat.Coprime a N := WindowConfig.activeProduct_coprime_N ha
    have ha_le_z : a ≤ z := by
      exact_mod_cast (WindowConfig.activeProduct_le_scaleUpper ha).trans hscale_lt_z.le
    have h4δ_le1 : 4 * δ₁ ≤ 1 := by dsimp [δ₁]; linarith [hQRH.1]
    have hrR : (r : ℝ) ≤ (N : ℝ) ^ δ₁ := (by exact_mod_cast hr_le : (r : ℝ) ≤ (z : ℝ) ^ K).trans hzk
    have hB_lt : (B_a a : ℝ) < (1 - η / 2) * (N : ℝ) / (a : ℝ) := by
      have hceil_pos : 1 ≤ ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
          (div_pos (by nlinarith only [hη1, hNR_pos]) (by exact_mod_cast ha_pos))).ne'
      exact Nat.lt_ceil.mp (show B_a a < ⌈(1 - η / 2) * (N : ℝ) / (a : ℝ)⌉₊ by dsimp [B_a]; omega)
    exact typeI_cnt_ap_bound hN4 hq₁ hη0 hη1 hσ₁_pos h4δ_le1 hC_π_pos hadm
      hq'_rough hq'_le hq'N hrP hr1 hrR hq1N hq1_z ha_pos ha_q1 haN ha_le_z
      hA_gt_z hA_ge2 hAB hB_le hB_lt hC_π
  have herr_total : ((cfg.activeProducts N).card : ℝ) *
        ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
        (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) ≤
      64 * C_π * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
    have hpow_comb : (N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (N : ℝ) ^ σ₁ ≤
        ((N : ℝ) / (q : ℝ)) * (N : ℝ) ^ (-(10 * δ₁)) := by
      have hq_inv : (N : ℝ) ^ (1 - 2 * δ₁) ≤ (N : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqR_pos]
        calc (N : ℝ) ^ (1 - 2 * δ₁) * (q : ℝ)
            ≤ (N : ℝ) ^ (1 - 2 * δ₁) * (N : ℝ) ^ (2 * δ₁) :=
              mul_le_mul_of_nonneg_left hq_le (Real.rpow_nonneg hNR_pos.le _)
          _ = (N : ℝ) := by rw [← Real.rpow_add hNR_pos, sub_add_cancel, Real.rpow_one]
      calc (N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (N : ℝ) ^ σ₁
          = (N : ℝ) ^ (δ₁ / 4 + δ₁ + σ₁) := by rw [← Real.rpow_add hNR_pos, ← Real.rpow_add hNR_pos]
        _ ≤ (N : ℝ) ^ (1 - 12 * δ₁) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
              (by dsimp [δ₁, σ₁]; linarith [hQRH.2.1])
        _ = (N : ℝ) ^ (1 - 2 * δ₁) * (N : ℝ) ^ (-(10 * δ₁)) := by
            rw [← Real.rpow_add hNR_pos]; congr 1; ring
        _ ≤ ((N : ℝ) / (q : ℝ)) * (N : ℝ) ^ (-(10 * δ₁)) :=
            mul_le_mul_of_nonneg_right hq_inv (Real.rpow_nonneg hNR_pos.le _)
    have hL2_abs : L ^ 2 * L ^ (-A') ≤ L ^ (-A) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      dsimp [A']; linarith only [le_max_left A 0]
    calc ((cfg.activeProducts N).card : ℝ) *
          ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
          (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)
        ≤ (N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcard_A hcard_D (Nat.cast_nonneg _) (by positivity))
            (by positivity)
      _ = 64 * C_π * ((N : ℝ) ^ (δ₁ / 4) * (N : ℝ) ^ δ₁ * (N : ℝ) ^ σ₁) * L ^ 2 := by ring
      _ ≤ 64 * C_π * (((N : ℝ) / (q : ℝ)) * (N : ℝ) ^ (-(10 * δ₁))) * L ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_comb (by positivity)) (sq_nonneg _)
      _ ≤ 64 * C_π * (((N : ℝ) / (q : ℝ)) * L ^ (-A')) * L ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hde (by positivity)) (by positivity))
            (sq_nonneg _)
      _ = 64 * C_π * ((N : ℝ) / (q : ℝ)) * (L ^ 2 * L ^ (-A')) := by ring
      _ ≤ 64 * C_π * ((N : ℝ) / (q : ℝ)) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hL2_abs (by positivity)
  have htermwise_sum :
      ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K),
        |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| ≤
      (64 * C_π + 256) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
    have hpt_r : ∀ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K),
        |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r| ≤
          ((1 / (Nat.totient r : ℝ)) * (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ))) *
            (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
          ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
      intro r hr
      have hrP : r ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
      have hq_q1 : Nat.Coprime q q₁ := isRough_coprime_of_le hq_rough hq₁ hq1_z.le
      have hq_r : Nat.Coprime q r := isRough_coprime_dvd_primorial hq_rough hrP
      have hq_rq1 : Nat.Coprime q (r * q₁) := hq_r.mul_right hq_q1
      dsimp only [T_qr]
      rw [T_qr_eq_sum_activeProducts cfg hq_pos hη0 hη1 ht.2 hN_pos hscale_a,
        T_qr_eq_sum_activeProducts cfg Nat.one_pos hη0 hη1 ht.2 hN_pos hscale_a,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ a ∈ cfg.activeProducts N, (cnt q r a - (1 / (q : ℝ)) * cnt 1 r a)|
          ≤ ∑ a ∈ cfg.activeProducts N, |cnt q r a - (1 / (q : ℝ)) * cnt 1 r a| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ cfg.activeProducts N,
              (((1 / (Nat.totient r : ℝ)) * (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ))) * ((1 : ℝ) / (a : ℝ)) +
                64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hbq := hcnt_bound q r a hq_rough hq_le hqN hr ha
            have hb1 := hcnt_bound 1 r a (isRough_one z)
              (by simpa using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity))
              (Nat.coprime_one_left N) hr ha
            set Mq : ℝ := if Nat.Coprime r N ∧ Nat.Coprime r a ∧ Nat.Coprime r q₁ then
              (1 / (Nat.totient (q * (r * q₁)) : ℝ)) * li_int a else 0
            set M1 : ℝ := if Nat.Coprime r N ∧ Nat.Coprime r a ∧ Nat.Coprime r q₁ then
              (1 / (Nat.totient (1 * (r * q₁)) : ℝ)) * li_int a else 0
            have hsplit : cnt q r a - (1 / (q : ℝ)) * cnt 1 r a =
                (cnt q r a - Mq) - (1 / (q : ℝ)) * (cnt 1 r a - M1) + (Mq - (1 / (q : ℝ)) * M1) := by ring
            have hMdiff : |Mq - (1 / (q : ℝ)) * M1| ≤
                ((1 / (Nat.totient r : ℝ)) * (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ))) *
                  ((1 : ℝ) / (a : ℝ)) := by
              dsimp only [Mq, M1]
              split_ifs with hcop
              · rw [one_mul, Nat.totient_mul hq_rq1, Nat.totient_mul hcop.2.2, Nat.cast_mul, Nat.cast_mul]
                have hfac : 1 / ((Nat.totient q : ℝ) * ((Nat.totient r : ℝ) * (Nat.totient q₁ : ℝ))) * li_int a -
                    1 / (q : ℝ) * (1 / ((Nat.totient r : ℝ) * (Nat.totient q₁ : ℝ)) * li_int a) =
                    (1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient q₁ : ℝ)) *
                      (1 / (Nat.totient q : ℝ) - 1 / (q : ℝ)) * li_int a := by ring
                rw [hfac, abs_mul, abs_mul, abs_mul,
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient r : ℝ)),
                  abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient q₁ : ℝ)),
                  abs_of_nonneg htot_diff.1, abs_of_nonneg (hAB_props a ha).2.2.2.2.1]
                have hφq1_ge1 : (1 : ℝ) ≤ (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
                have hinv_q1 : (1 : ℝ) / (Nat.totient q₁ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hφq1_ge1
                calc (1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient q₁ : ℝ)) *
                      (1 / (Nat.totient q : ℝ) - 1 / (q : ℝ)) * li_int a
                    ≤ (1 / (Nat.totient r : ℝ)) * 1 *
                        (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ) / (a : ℝ)) := by
                      have h1 : (1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient q₁ : ℝ)) ≤
                          (1 / (Nat.totient r : ℝ)) * 1 :=
                        mul_le_mul_of_nonneg_left hinv_q1 (by positivity)
                      exact mul_le_mul (mul_le_mul h1 htot_diff.2 htot_diff.1 (by positivity))
                        (hAB_props a ha).2.2.2.2.2 (hAB_props a ha).2.2.2.2.1 (by positivity)
                  _ = ((1 / (Nat.totient r : ℝ)) * (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ))) *
                        ((1 : ℝ) / (a : ℝ)) := by ring
              · simp; positivity
            have hq_inv_le1 : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR_pos).mpr (by exact_mod_cast hq_pos)
            rw [hsplit]
            have htri1 := abs_add_le ((cnt q r a - Mq) - (1 / (q : ℝ)) * (cnt 1 r a - M1))
              (Mq - (1 / (q : ℝ)) * M1)
            have htri2 := abs_sub (cnt q r a - Mq) ((1 / (q : ℝ)) * (cnt 1 r a - M1))
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hqR_pos)] at htri2
            have h1_scaled : (1 / (q : ℝ)) * |cnt 1 r a - M1| ≤ 32 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
              calc (1 / (q : ℝ)) * |cnt 1 r a - M1| ≤ 1 * (32 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) :=
                    mul_le_mul hq_inv_le1 hb1 (abs_nonneg _) zero_le_one
                _ = 32 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := one_mul _
            linarith only [htri1, htri2, hbq, h1_scaled, hMdiff]
        _ = ((1 / (Nat.totient r : ℝ)) * (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ))) *
              (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
            ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hL3_abs : L ^ 3 * L ^ (-A') ≤ L ^ (-A) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      dsimp [A']; linarith only [le_max_left A 0]
    have hmain_part :
        (∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K), (1 : ℝ) / (Nat.totient r : ℝ)) *
          ((4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ)) *
            (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ))) ≤
        256 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
      have hr_le : ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K), (1 : ℝ) / (Nat.totient r : ℝ) ≤
          8 * L :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
          hsum_inv_phi
      have hfactor : (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ)) *
            (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) ≤
          32 * ((N : ℝ) / (q : ℝ)) * L ^ 2 * L ^ (-A') := by
        calc (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ)) *
              (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ))
            = 8 * ((N : ℝ) / (q : ℝ)) * L * ((1 : ℝ) / (z : ℝ)) *
                (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) := by ring
          _ ≤ 8 * ((N : ℝ) / (q : ℝ)) * L * (2 * L ^ (-A')) * (2 * L) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_z (by positivity)) hsum_A_inv
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 32 * ((N : ℝ) / (q : ℝ)) * L ^ 2 * L ^ (-A') := by ring
      calc _ ≤ (8 * L) * (32 * ((N : ℝ) / (q : ℝ)) * L ^ 2 * L ^ (-A')) :=
            mul_le_mul hr_le hfactor
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
        _ = 256 * ((N : ℝ) / (q : ℝ)) * (L ^ 3 * L ^ (-A')) := by ring
        _ ≤ 256 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) :=
            mul_le_mul_of_nonneg_left hL3_abs (by positivity)
    calc ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K),
            |T_qr q r - (1 / (q : ℝ)) * T_qr 1 r|
        ≤ ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K),
            (((1 / (Nat.totient r : ℝ)) * (4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ))) *
              (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
            ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) :=
          Finset.sum_le_sum hpt_r
      _ = (∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K), (1 : ℝ) / (Nat.totient r : ℝ)) *
            ((4 * L / ((q : ℝ) * (z : ℝ))) * (2 * (N : ℝ)) *
              (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ))) +
          ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
            (((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ 256 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) + 64 * C_π * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
          have hcomm : ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
                (((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) =
              ((cfg.activeProducts N).card : ℝ) *
                ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
                (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by ring
          rw [hcomm]; exact add_le_add hmain_part herr_total
      _ = (64 * C_π + 256) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by ring
  have htail_sum :
      (1 / (q : ℝ)) * ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), T_qr 1 r ≤
        (64 * C_π + 64) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
    have hpt_r : ∀ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K),
        T_qr 1 r ≤ (1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ)) *
            (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
          ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
      intro r hr
      have hrK : r ∈ P.divisors.filter (fun r => r.primeFactors.card ≤ K) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.le⟩
      dsimp only [T_qr]
      rw [T_qr_eq_sum_activeProducts cfg Nat.one_pos hη0 hη1 ht.2 hN_pos hscale_a]
      calc ∑ a ∈ cfg.activeProducts N, cnt 1 r a
          ≤ ∑ a ∈ cfg.activeProducts N,
              ((1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ)) * ((1 : ℝ) / (a : ℝ)) +
                64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hb1 := hcnt_bound 1 r a (isRough_one z)
              (by simpa using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity))
              (Nat.coprime_one_left N) hrK ha
            have hmain_le : (if Nat.Coprime r N ∧ Nat.Coprime r a ∧ Nat.Coprime r q₁ then
                  (1 / (Nat.totient (1 * (r * q₁)) : ℝ)) * li_int a else 0) ≤
                (1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
              split_ifs with hcop
              · rw [one_mul, Nat.totient_mul hcop.2.2, Nat.cast_mul]
                have hφq1_ge1 : (1 : ℝ) ≤ (Nat.totient q₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₁
                have hinv_le : (1 : ℝ) / ((Nat.totient r : ℝ) * (Nat.totient q₁ : ℝ)) ≤
                    1 / (Nat.totient r : ℝ) := by
                  have h1 : (1 : ℝ) / (Nat.totient q₁ : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hφq1_ge1
                  calc (1 : ℝ) / ((Nat.totient r : ℝ) * (Nat.totient q₁ : ℝ))
                      = (1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient q₁ : ℝ)) := by ring
                    _ ≤ (1 / (Nat.totient r : ℝ)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = 1 / (Nat.totient r : ℝ) := mul_one _
                calc _ ≤ (1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ) / (a : ℝ)) :=
                      mul_le_mul hinv_le (hAB_props a ha).2.2.2.2.2 (hAB_props a ha).2.2.2.2.1 (by positivity)
                  _ = (1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by ring
              · positivity
            have hle := (abs_sub_le_iff.mp hb1).1
            have h32 : 32 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 ≤ 64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by
              have : 0 ≤ C_π * (N : ℝ) ^ σ₁ * L ^ 2 := by positivity
              linarith only [this]
            linarith only [hle, hmain_le, h32]
        _ = (1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ)) * (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
            ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq_le : ((P.divisors.filter (fun r => r.primeFactors.card = K)).card : ℝ) ≤
        ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun r hr => by
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, hr.2.le⟩)
    have hsum_le : ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), T_qr 1 r ≤
        4 * (N : ℝ) * L ^ (-A) +
        ((cfg.activeProducts N).card : ℝ) *
          ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
          (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
      calc ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), T_qr 1 r
          ≤ ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K),
              ((1 / (Nat.totient r : ℝ)) * (2 * (N : ℝ)) *
                (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ)) +
              ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) :=
            Finset.sum_le_sum hpt_r
        _ = (∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), (1 : ℝ) / (Nat.totient r : ℝ)) *
              (2 * (N : ℝ) * (∑ a ∈ cfg.activeProducts N, (1 : ℝ) / (a : ℝ))) +
            ((P.divisors.filter (fun r => r.primeFactors.card = K)).card : ℝ) *
              (((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ L ^ (-A - 1) * (2 * (N : ℝ) * (2 * L)) +
            ((cfg.activeProducts N).card : ℝ) *
              ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
              (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
            have h1 : _ ≤ L ^ (-A - 1) * (2 * (N : ℝ) * (2 * L)) :=
              mul_le_mul htail_phi (mul_le_mul_of_nonneg_left hsum_A_inv (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
                (Real.rpow_nonneg hL_pos.le _)
            have h2 : ((P.divisors.filter (fun r => r.primeFactors.card = K)).card : ℝ) *
                  (((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2)) ≤
                ((cfg.activeProducts N).card : ℝ) *
                  ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
                  (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
              have hle := mul_le_mul_of_nonneg_right hcard_eq_le
                (by positivity : 0 ≤ ((cfg.activeProducts N).card : ℝ) * (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2))
              linarith only [hle]
            exact add_le_add h1 h2
        _ = 4 * (N : ℝ) * L ^ (-A) +
            ((cfg.activeProducts N).card : ℝ) *
              ((P.divisors.filter (fun r => r.primeFactors.card ≤ K)).card : ℝ) *
              (64 * C_π * (N : ℝ) ^ σ₁ * L ^ 2) := by
            congr 1
            have hpow : L ^ (-A - 1) * L = L ^ (-A) := by
              conv_lhs => arg 2; rw [← Real.rpow_one L]
              rw [← Real.rpow_add hL_pos, sub_add_cancel]
            calc L ^ (-A - 1) * (2 * (N : ℝ) * (2 * L)) = 4 * (N : ℝ) * (L ^ (-A - 1) * L) := by ring
              _ = 4 * (N : ℝ) * L ^ (-A) := by rw [hpow]
    have hq_inv_le1 : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR_pos).mpr (by exact_mod_cast hq_pos)
    calc (1 / (q : ℝ)) * ∑ r ∈ P.divisors.filter (fun r => r.primeFactors.card = K), T_qr 1 r
        ≤ (1 / (q : ℝ)) * (4 * (N : ℝ) * L ^ (-A) + 64 * C_π * ((N : ℝ) / (q : ℝ)) * L ^ (-A)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans (add_le_add le_rfl herr_total)) (by positivity)
      _ = 4 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) +
            (1 / (q : ℝ)) * (64 * C_π * ((N : ℝ) / (q : ℝ)) * L ^ (-A)) := by ring
      _ ≤ 64 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) +
            1 * (64 * C_π * ((N : ℝ) / (q : ℝ)) * L ^ (-A)) := by
          have h1 : 4 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) ≤ 64 * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
            have : 0 ≤ ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by positivity
            linarith only [this]
          exact add_le_add h1 (mul_le_mul_of_nonneg_right hq_inv_le1 (by positivity))
      _ = (64 * C_π + 64) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by ring
  calc |S_Gk cfg N q₁ a₀ z q η t - (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t|
      ≤ (64 * C_π + 256) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) +
          (64 * C_π + 64) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) :=
        hbonf.trans (add_le_add htermwise_sum htail_sum)
    _ = (128 * C_π + 320) * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by ring
    _ ≤ C * ((N : ℝ) / (q : ℝ)) * L ^ (-A) := by
        have hle : 128 * C_π + 320 ≤ C := by dsimp [C]; linarith only [hC_π_pos]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
          (Real.rpow_nonneg hL_pos.le _)

/-- Abel summation identity expressing a smooth-weighted `S_Gk` sum as a pure boundary-free
integral `- ∫_{(η/2)N}^{(1 - η/2)N} S_Gk(q, t) * g'(t) dt`. -/
private lemma sum_S_Gk_mul_eq_neg_integral {k : ℕ} (cfg : WindowConfig k)
    {N q₁ a₀ z q : ℕ} {η : ℝ} {g g' : ℝ → ℝ}
    (hq : 0 < q) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hq_le : (q : ℝ) ≤ (η / 4) * (N : ℝ))
    (hg : ∀ t ∈ Set.Icc ((η / 4) * (N : ℝ)) (N : ℝ), HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc ((η / 4) * (N : ℝ)) (N : ℝ)))
    (hvan : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t → g t = 0 ∧ g' t = 0) :
    ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
        (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
        (q * m) ≡ a₀ [MOD q₁]),
      g ((q * m : ℕ) : ℝ) * roughInd z m * (G_k cfg N (N - q * m) : ℝ) =
    - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
        S_Gk cfg N q₁ a₀ z q η t * g' t := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by nlinarith only [hq_le, hqR_pos, hη0]
  set K_lo : ℕ := ⌊(η / 2) * (N : ℝ) / (q : ℝ)⌋₊
  set K_hi : ℕ := ⌈(1 - η / 2) * (N : ℝ) / (q : ℝ)⌉₊
  have hK_le : K_lo ≤ K_hi := by
    have h1 : (η / 2) * (N : ℝ) / (q : ℝ) ≤ (1 - η / 2) * (N : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith only [hη1, hNR_pos]) hqR_pos.le
    exact (Nat.floor_le_ceil _).trans (Nat.ceil_mono h1)
  have hqK_lo_ge : (η / 4) * (N : ℝ) ≤ (q : ℝ) * (K_lo : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((η / 2) * (N : ℝ) / (q : ℝ))
    have h2 : (η / 2) * (N : ℝ) - (q : ℝ) < (q : ℝ) * (K_lo : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 hqR_pos
      have hsimp : (q : ℝ) * ((η / 2) * (N : ℝ) / (q : ℝ)) = (η / 2) * (N : ℝ) :=
        mul_div_cancel₀ _ hqR_pos.ne'
      linarith only [this, hsimp]
    linarith only [h2, hq_le]
  have hqK_lo_le : (q : ℝ) * (K_lo : ℝ) ≤ (η / 2) * (N : ℝ) := by
    have h1 := Nat.floor_le (div_nonneg (by positivity) hqR_pos.le : 0 ≤ (η / 2) * (N : ℝ) / (q : ℝ))
    have := mul_le_mul_of_nonneg_left h1 hqR_pos.le
    rwa [mul_div_cancel₀ _ hqR_pos.ne'] at this
  have hqK_hi_ge : (1 - η / 2) * (N : ℝ) ≤ (q : ℝ) * (K_hi : ℝ) := by
    have h1 := Nat.le_ceil ((1 - η / 2) * (N : ℝ) / (q : ℝ))
    have := mul_le_mul_of_nonneg_left h1 hqR_pos.le
    rwa [mul_div_cancel₀ _ hqR_pos.ne'] at this
  have hqK_hi_le : (q : ℝ) * (K_hi : ℝ) ≤ (N : ℝ) := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (by nlinarith only [hη1, hNR_pos]) hqR_pos.le :
      0 ≤ (1 - η / 2) * (N : ℝ) / (q : ℝ))
    have := mul_lt_mul_of_pos_left h1 hqR_pos
    rw [mul_add, mul_div_cancel₀ _ hqR_pos.ne', mul_one] at this
    linarith only [this, hq_le]
  let a_seq : ℕ → ℝ := fun m =>
    if (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ (q * m) ≡ a₀ [MOD q₁] then
      roughInd z m * (G_k cfg N (N - q * m) : ℝ)
    else 0
  let S_seq : ℕ → ℝ := fun n => ∑ m ∈ Finset.Icc 1 n, a_seq m
  have hS_lo_zero : S_seq K_lo = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hle : ((q * m : ℕ) : ℝ) ≤ (η / 2) * (N : ℝ) := by
      calc ((q * m : ℕ) : ℝ) = (q : ℝ) * (m : ℝ) := Nat.cast_mul q m
        _ ≤ (q : ℝ) * (K_lo : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hqR_pos.le
        _ ≤ (η / 2) * (N : ℝ) := hqK_lo_le
    simp only [a_seq, not_lt.mpr hle, false_and, ↓reduceIte]
  have hS_eq_SGk : ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      S_seq ⌊t / (q : ℝ)⌋₊ = S_Gk cfg N q₁ a₀ z q η t := by
    intro t ht
    unfold S_Gk
    dsimp only [S_seq, a_seq]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have ht_nn : 0 ≤ t / (q : ℝ) := div_nonneg (by nlinarith only [ht.1, hη0, hNR_pos]) hqR_pos.le
    have hfl_iff : m ≤ ⌊t / (q : ℝ)⌋₊ ↔ ((q * m : ℕ) : ℝ) ≤ t := by
      rw [Nat.le_floor_iff ht_nn, le_div_iff₀ hqR_pos, mul_comm, Nat.cast_mul]
    rw [hfl_iff]
    constructor
    · rintro ⟨⟨hm1, hmt⟩, hlo, hmod⟩
      have hmN : m ≤ N := by
        have h1 : (m : ℝ) ≤ ((q * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hq
        have h2 : (m : ℝ) ≤ (N : ℝ) := h1.trans (hmt.trans (by nlinarith only [ht.2, hη0, hNR_pos]))
        exact_mod_cast h2
      exact ⟨⟨hm1, hmN⟩, hlo, hmt, hmod⟩
    · rintro ⟨⟨hm1, _⟩, hlo, hmt, hmod⟩
      exact ⟨⟨hm1, hmt⟩, hlo, hmod⟩
  have hLHS : (∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
          (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
          (q * m) ≡ a₀ [MOD q₁]),
        g ((q * m : ℕ) : ℝ) * roughInd z m * (G_k cfg N (N - q * m) : ℝ)) =
      ∑ m ∈ Finset.Ioc K_lo K_hi, a_seq m * g ((q : ℝ) * (m : ℝ)) := by
    have hK_lo_lt : ∀ m : ℕ, (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ↔ K_lo < m := by
      intro m
      rw [Nat.cast_mul, ← div_lt_iff₀' hqR_pos]
      exact (Nat.floor_lt (div_nonneg (by positivity) hqR_pos.le)).symm
    have hfilt_sub : (Finset.Icc 1 N).filter (fun m =>
          (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
          (q * m) ≡ a₀ [MOD q₁]) ⊆ Finset.Ioc K_lo K_hi := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hm ⊢
      refine ⟨(hK_lo_lt m).mp hm.2.1, ?_⟩
      have h1 : (m : ℝ) ≤ (1 - η / 2) * (N : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqR_pos, mul_comm]; simpa [Nat.cast_mul] using hm.2.2.1
      exact_mod_cast h1.trans (Nat.le_ceil _)
    symm
    rw [← Finset.sum_subset hfilt_sub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      simp only [a_seq, hm.2.1, hm.2.2.2, and_self, ↓reduceIte]
      rw [Nat.cast_mul]; ring
    · intro m hm hnot
      simp only [Finset.mem_Ioc] at hm
      have hlo : (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) := (hK_lo_lt m).mpr hm.1
      by_cases hhi : ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ)
      · have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by
          have h1 : (m : ℝ) ≤ ((q * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hq
          exact_mod_cast (show (m : ℝ) ≤ (N : ℝ) from h1.trans (hhi.trans (by nlinarith only [hη0, hNR_pos])))
        have hnotmod : ¬ (q * m) ≡ a₀ [MOD q₁] := fun hmod =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hlo, hhi, hmod⟩)
        simp [a_seq, hnotmod]
      · push Not at hhi
        have hg0 : g ((q : ℝ) * (m : ℝ)) = 0 :=
          (hvan _ (Or.inr (by simpa [Nat.cast_mul] using hhi.le))).1
        rw [hg0, mul_zero]
  have habel := abel_summation_real hK_le a_seq
    (f := fun u : ℝ => g ((q : ℝ) * u))
    (f' := fun u : ℝ => (q : ℝ) * g' ((q : ℝ) * u))
    (fun u hu => by
      have hqu : (q : ℝ) * u ∈ Set.Icc ((η / 4) * (N : ℝ)) (N : ℝ) :=
        ⟨hqK_lo_ge.trans (mul_le_mul_of_nonneg_left hu.1 hqR_pos.le),
          (mul_le_mul_of_nonneg_left hu.2 hqR_pos.le).trans hqK_hi_le⟩
      have hd : HasDerivAt (fun x : ℝ => g ((q : ℝ) * x)) (g' ((q : ℝ) * u) * ((q : ℝ) * 1)) u :=
        (hg ((q : ℝ) * u) hqu).comp u ((hasDerivAt_id' u).const_mul (q : ℝ))
      exact hd.congr_deriv (by ring))
    (fun u hu => by
      have hqu : (q : ℝ) * u ∈ Set.Icc ((η / 4) * (N : ℝ)) (N : ℝ) :=
        ⟨hqK_lo_ge.trans (mul_le_mul_of_nonneg_left hu.1 hqR_pos.le),
          (mul_le_mul_of_nonneg_left hu.2 hqR_pos.le).trans hqK_hi_le⟩
      have hc : ContinuousWithinAt (fun x : ℝ => g' ((q : ℝ) * x)) (Set.Icc (K_lo : ℝ) (K_hi : ℝ)) u :=
        (hg' ((q : ℝ) * u) hqu).comp (continuous_const.mul continuous_id).continuousWithinAt
          fun x hx => ⟨hqK_lo_ge.trans (mul_le_mul_of_nonneg_left hx.1 hqR_pos.le),
            (mul_le_mul_of_nonneg_left hx.2 hqR_pos.le).trans hqK_hi_le⟩
      exact continuousWithinAt_const.mul hc)
  have hg_hi_zero : g ((q : ℝ) * (K_hi : ℝ)) = 0 := (hvan _ (Or.inr hqK_hi_ge)).1
  have hS_lo_term : (∑ k ∈ Finset.Icc 1 K_lo, a_seq k) * g ((q : ℝ) * (K_lo : ℝ)) = 0 := by
    change S_seq K_lo * g ((q : ℝ) * (K_lo : ℝ)) = 0
    rw [hS_lo_zero, zero_mul]
  rw [hLHS, habel, hg_hi_zero, mul_zero, hS_lo_term, sub_self, zero_sub]
  congr 1
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => S_seq ⌊t / (q : ℝ)⌋₊ * g' t) (a := (K_lo : ℝ)) (b := (K_hi : ℝ)) hqR_pos.ne'
  have hpull : (∫ u in (K_lo : ℝ)..(K_hi : ℝ), S_seq ⌊u⌋₊ * ((q : ℝ) * g' ((q : ℝ) * u))) =
      ∫ t in ((q : ℝ) * (K_lo : ℝ))..((q : ℝ) * (K_hi : ℝ)), S_seq ⌊t / (q : ℝ)⌋₊ * g' t := by
    have h1 : (∫ u in (K_lo : ℝ)..(K_hi : ℝ), S_seq ⌊u⌋₊ * ((q : ℝ) * g' ((q : ℝ) * u))) =
        (q : ℝ) * ∫ u in (K_lo : ℝ)..(K_hi : ℝ), S_seq ⌊((q : ℝ) * u) / (q : ℝ)⌋₊ * g' ((q : ℝ) * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [mul_div_cancel_left₀ u hqR_pos.ne']; ring
    rw [h1, hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hqR_pos.ne', one_mul]
  change (∫ u in (K_lo : ℝ)..(K_hi : ℝ), S_seq ⌊u⌋₊ * ((q : ℝ) * g' ((q : ℝ) * u))) = _
  rw [hpull]
  have hint_full : ∀ u v : ℝ, (q : ℝ) * (K_lo : ℝ) ≤ u → u ≤ v → v ≤ (q : ℝ) * (K_hi : ℝ) →
      IntervalIntegrable (fun t : ℝ => S_seq ⌊t / (q : ℝ)⌋₊ * g' t) volume u v := by
    intro u v hu huv hv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    have hg'_int : IntegrableOn g' (Set.Icc u v) volume :=
      (hg'.mono (Set.Icc_subset_Icc (hqK_lo_ge.trans hu) (hv.trans hqK_hi_le))).integrableOn_Icc
    have hmeas_S : Measurable (fun t : ℝ => S_seq ⌊t / (q : ℝ)⌋₊) :=
      (measurable_from_nat (f := S_seq)).comp
        (Nat.measurable_floor.comp (measurable_id.div_const (q : ℝ)))
    have hbound : ∀ t ∈ Set.Icc u v, |S_seq ⌊t / (q : ℝ)⌋₊| ≤
        ∑ m ∈ Finset.Icc 1 K_hi, |a_seq m| := by
      intro t ht
      have hfl : ⌊t / (q : ℝ)⌋₊ ≤ K_hi := by
        refine Nat.floor_le_of_le ?_
        rw [div_le_iff₀ hqR_pos, mul_comm]; exact ht.2.trans hv
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl)
          fun _ _ _ => abs_nonneg _)
    refine (hg'_int.norm.const_mul (∑ m ∈ Finset.Icc 1 K_hi, |a_seq m|)).mono'
      (hmeas_S.aestronglyMeasurable.mul hg'_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound t ht) (abs_nonneg _)
  have hmid_le : (η / 2) * (N : ℝ) ≤ (1 - η / 2) * (N : ℝ) := by nlinarith only [hη1, hNR_pos]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_full _ _ le_rfl hqK_lo_le (hmid_le.trans hqK_hi_ge))
    (hint_full _ _ hqK_lo_le (hmid_le.trans hqK_hi_ge) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_full _ _ hqK_lo_le hmid_le hqK_hi_ge)
    (hint_full _ _ (hqK_lo_le.trans hmid_le) hqK_hi_ge le_rfl)
  have hleft0 : (∫ t in ((q : ℝ) * (K_lo : ℝ))..((η / 2) * (N : ℝ)), S_seq ⌊t / (q : ℝ)⌋₊ * g' t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hqK_lo_le] at ht
    rw [(hvan t (Or.inl ht.2)).2, mul_zero]
  have hright0 : (∫ t in ((1 - η / 2) * (N : ℝ))..((q : ℝ) * (K_hi : ℝ)), S_seq ⌊t / (q : ℝ)⌋₊ * g' t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hqK_hi_ge] at ht
    rw [(hvan t (Or.inr ht.1)).2, mul_zero]
  rw [← hsplit1, hleft0, zero_add, ← hsplit2, hright0, add_zero]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hmid_le] at ht
  rw [hS_eq_SGk t ht]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
  ⟨integrable_finsetSum s fun i hi => (h i hi).1, integrable_finsetSum s fun i hi => (h i hi).2⟩


private noncomputable def T1_inner {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z : ℕ) (η : ℝ)
    (w : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
      (η / 2) * (N : ℝ) < ((d * m : ℕ) : ℝ) ∧ ((d * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
      (d * m) ≡ a₀ [MOD q₁]),
    (w (((d * m : ℕ) : ℝ) / (N : ℝ)) * Real.log (((d * m : ℕ) : ℝ) / (d : ℝ))) *
      roughInd z m * (G_k cfg N (N - d * m) : ℝ)

private noncomputable def T2_inner {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z : ℕ) (η : ℝ)
    (w : ℝ → ℝ) (q : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
      (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
      (q * m) ≡ a₀ [MOD q₁]),
    w (((q * m : ℕ) : ℝ) / (N : ℝ)) * roughInd z m * (G_k cfg N (N - q * m) : ℝ)

private noncomputable def T1_cop_sum {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U : ℕ) (η : ℝ)
    (w : ℝ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * T1_inner cfg N q₁ a₀ z η w d

private noncomputable def T2_cop_sum {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U : ℕ) (η : ℝ)
    (w : ℝ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        roughInd z (d * ℓ) * T2_inner cfg N q₁ a₀ z η w (d * ℓ)

private noncomputable def Main_W_val {k : ℕ} (cfg : WindowConfig k) (N q₁ a₀ z U : ℕ) (η : ℝ)
    (w : ℝ → ℝ) : ℝ :=
  - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
      S_Gk cfg N q₁ a₀ z 1 η t *
        ((deriv w (t / (N : ℝ)) / (N : ℝ)) * W_UVz N z U U t +
          w (t / (N : ℝ)) * deriv (W_UVz N z U U) t)

private lemma T1_sum_expand_eq {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ} {η : ℝ}
    {w : ℝ → ℝ} (hN_pos : 0 < N) (hη0 : 0 < η)
    (hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t → w (t / (N : ℝ)) = 0) :
    T1_sum cfg N q₁ a₀ z U w =
      ∑ d ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * T1_inner cfg N q₁ a₀ z η w d := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let F_n : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ =>
    (η / 2) * (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧ n ≡ a₀ [MOD q₁])
  have hrange_eq : T1_sum cfg N q₁ a₀ z U w =
      ∑ n ∈ F_n, w ((n : ℝ) / (N : ℝ)) * vaughanT1 z U n * (G_k cfg N (N - n) : ℝ) := by
    unfold T1_sum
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
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn.1.le⟩, h.1, h.2.le, hn.2⟩)
    rw [hwN_van (n : ℝ) hout, zero_mul, zero_mul]
  rw [hrange_eq]
  have hswap1 : (∑ n ∈ F_n, w ((n : ℝ) / (N : ℝ)) * vaughanT1 z U n * (G_k cfg N (N - n) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
        ∑ n ∈ F_n.filter (d ∣ ·),
          (w ((n : ℝ) / (N : ℝ)) * Real.log ((n : ℝ) / (d : ℝ))) *
            roughInd z (n / d) * (G_k cfg N (N - n) : ℝ) := by
    have h1 : ∀ n ∈ F_n,
        w ((n : ℝ) / (N : ℝ)) * vaughanT1 z U n * (G_k cfg N (N - n) : ℝ) =
        ∑ d ∈ Finset.Icc 1 U,
          if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
            ((w ((n : ℝ) / (N : ℝ)) * Real.log ((n : ℝ) / (d : ℝ))) *
              roughInd z (n / d) * (G_k cfg N (N - n) : ℝ))
          else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hfilt : n.divisors.filter (· ≤ U) = (Finset.Icc 1 U).filter (· ∣ n) := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        exact ⟨fun ⟨⟨hdn, _⟩, hdU⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1, hdU⟩, hdn⟩,
          fun ⟨⟨_, hdU⟩, hdn⟩ => ⟨⟨hdn, by omega⟩, hdU⟩⟩
      unfold vaughanT1
      rw [hfilt, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hdn
      · have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos hdn hn1).ne'
        rw [Nat.cast_div hdn hd_ne]; ring
      · ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  rw [hswap1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  congr 1
  unfold T1_inner
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [F_n, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnN⟩, hlo, hhi, hmod⟩, hdvd⟩ := hn
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd1
    have hmN : n / d ≤ N := (Nat.div_le_self n d).trans hnN
    exact ⟨⟨hm1, hmN⟩, by rw [hmul]; exact hlo, by rw [hmul]; exact hhi, by rw [hmul]; exact hmod⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
  · intro m hm
    simp only [F_n, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hdmN : d * m ≤ N := by
      have : ((d * m : ℕ) : ℝ) ≤ (N : ℝ) := hm.2.2.1.trans (by nlinarith only [hη0, hNR_pos])
      exact_mod_cast this
    refine ⟨d * m, ⟨⟨⟨Nat.mul_pos hd1 hm.1.1, hdmN⟩, hm.2.1, hm.2.2.1, hm.2.2.2⟩, dvd_mul_right d m⟩,
      Nat.mul_div_cancel_left m hd1⟩
  · intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

private lemma T2_sum_expand_eq {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ} {η : ℝ}
    {w : ℝ → ℝ} (hN_pos : 0 < N) (hη0 : 0 < η)
    (hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t → w (t / (N : ℝ)) = 0) :
    T2_sum cfg N q₁ a₀ z U U w =
      ∑ d ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
          roughInd z (d * ℓ) * T2_inner cfg N q₁ a₀ z η w (d * ℓ) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let F_n : Finset ℕ := (Finset.Icc 1 N).filter (fun n : ℕ =>
    (η / 2) * (N : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧ n ≡ a₀ [MOD q₁])
  have hrange_eq : T2_sum cfg N q₁ a₀ z U U w =
      ∑ n ∈ F_n, w ((n : ℝ) / (N : ℝ)) * vaughanT2 z U U n * (G_k cfg N (N - n) : ℝ) := by
    unfold T2_sum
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
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn.1.le⟩, h.1, h.2.le, hn.2⟩)
    rw [hwN_van (n : ℝ) hout, zero_mul, zero_mul]
  rw [hrange_eq]
  have h1 : ∀ n ∈ F_n,
      w ((n : ℝ) / (N : ℝ)) * vaughanT2 z U U n * (G_k cfg N (N - n) : ℝ) =
      ∑ d ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U,
        if (d * ℓ) ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
          roughInd z (d * ℓ) * (w ((n : ℝ) / (N : ℝ)) * roughInd z (n / (d * ℓ)) * (G_k cfg N (N - n) : ℝ))
        else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hfilt_d : n.divisors.filter (· ≤ U) = (Finset.Icc 1 U).filter (· ∣ n) := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hdn, _⟩, hdU⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn hn1, hdU⟩, hdn⟩,
        fun ⟨⟨_, hdU⟩, hdn⟩ => ⟨⟨hdn, by omega⟩, hdU⟩⟩
    unfold vaughanT2
    rw [hfilt_d, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    split_ifs with hdn
    · have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd1
      have hfilt_ℓ : (n / d).divisors.filter (· ≤ U) = (Finset.Icc 1 U).filter (fun ℓ => d * ℓ ∣ n) := by
        ext ℓ; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hℓ, _⟩, hℓU⟩
          have hdl : d * ℓ ∣ n := by
            obtain ⟨k, hk⟩ := hℓ; exact ⟨k, by rw [← Nat.mul_div_cancel' hdn, hk]; ring⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hℓ hnd1, hℓU⟩, hdl⟩
        · rintro ⟨⟨_, hℓU⟩, hdl⟩
          have hℓ : ℓ ∣ n / d := by
            obtain ⟨k, hk⟩ := hdl
            exact ⟨k, Nat.eq_of_mul_eq_mul_left hd1 (by rw [Nat.mul_div_cancel' hdn, hk]; ring)⟩
          exact ⟨⟨hℓ, by omega⟩, hℓU⟩
      rw [hfilt_ℓ, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
    · rw [mul_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      have hnot : ¬ d * ℓ ∣ n := fun h => hdn (dvd_trans (dvd_mul_right d ℓ) h)
      simp [hnot]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hdl1 : 1 ≤ d * ℓ := Nat.mul_pos hd1 hℓ1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  unfold T2_inner
  refine Finset.sum_bij (fun n _ => n / (d * ℓ)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [F_n, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnN⟩, hlo, hhi, hmod⟩, hdvd⟩ := hn
    have hmul : (d * ℓ) * (n / (d * ℓ)) = n := Nat.mul_div_cancel' hdvd
    have hm1 : 1 ≤ n / (d * ℓ) := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hdl1
    have hmN : n / (d * ℓ) ≤ N := (Nat.div_le_self n (d * ℓ)).trans hnN
    exact ⟨⟨hm1, hmN⟩, by rw [hmul]; exact hlo, by rw [hmul]; exact hhi, by rw [hmul]; exact hmod⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
  · intro m hm
    simp only [F_n, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    have hdmN : (d * ℓ) * m ≤ N := by
      have : (((d * ℓ) * m : ℕ) : ℝ) ≤ (N : ℝ) := hm.2.2.1.trans (by nlinarith only [hη0, hNR_pos])
      exact_mod_cast this
    refine ⟨(d * ℓ) * m, ⟨⟨⟨Nat.mul_pos hdl1 hm.1.1, hdmN⟩, hm.2.1, hm.2.2.1, hm.2.2.2⟩,
      dvd_mul_right (d * ℓ) m⟩, Nat.mul_div_cancel_left m hdl1⟩
  · intro n hn
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

private lemma T1_T2_strip_bounds {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ}
    {η δ₁ A A' : ℝ} {w : ℝ → ℝ}
    (hN4 : 4 < N) (hL4 : 4 < Real.log (N : ℝ)) (hU1 : 1 ≤ U) (hz3 : 3 ≤ z)
    (hη0 : 0 < η) (hδ₁_pos : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1)
    (hlogU_le : Real.log (U : ℝ) ≤ δ₁ * Real.log (N : ℝ))
    (hinv_z : (1 : ℝ) / (z : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (-A'))
    (hL_absorb : ∀ j : ℕ, j ≤ 6 → (Real.log (N : ℝ)) ^ j * (Real.log (N : ℝ)) ^ (-A') ≤ (Real.log (N : ℝ)) ^ (-A))
    (hGk_le1 : ∀ n : ℕ, (n : ℝ) ≤ (1 - η / 2) * (N : ℝ) → (G_k cfg N (N - n) : ℝ) ≤ 1)
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1)
    (hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t → w (t / (N : ℝ)) = 0) :
    |T1_sum cfg N q₁ a₀ z U w - T1_cop_sum cfg N q₁ a₀ z U η w| ≤
        4 * (1 + δ₁) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) ∧
    |T2_sum cfg N q₁ a₀ z U U w - T2_cop_sum cfg N q₁ a₀ z U η w| ≤
        8 * (1 + δ₁) ^ 3 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  set L : ℝ := Real.log (N : ℝ)
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : 0 < L := by linarith only [hL4]
  have h1logU_le : 1 + Real.log (U : ℝ) ≤ (1 + δ₁) * L := by nlinarith only [hlogU_le, hL4]
  have h1logU_nn : 0 ≤ 1 + Real.log (U : ℝ) := by
    linarith only [Real.log_nonneg (by exact_mod_cast hU1 : (1 : ℝ) ≤ U)]
  have hcard_mult : ∀ q : ℕ, 0 < q →
      (((Finset.Icc 1 N).filter (fun m =>
          (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
          (q * m) ≡ a₀ [MOD q₁])).card : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
    intro q hq
    have hsub : (Finset.Icc 1 N).filter (fun m =>
          (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
          (q * m) ≡ a₀ [MOD q₁]) ⊆ Finset.Icc 1 (N / q) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      refine ⟨hm.1.1, (Nat.le_div_iff_mul_le hq).mpr ?_⟩
      have hle : ((q * m : ℕ) : ℝ) ≤ (N : ℝ) := hm.2.2.1.trans (by nlinarith only [hη0, hNR_pos])
      have hnat : q * m ≤ N := by exact_mod_cast hle
      rwa [mul_comm]
    calc _ ≤ ((Finset.Icc 1 (N / q)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ((N / q : ℕ) : ℝ) := by simp
      _ ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hT1_inner_bd : ∀ d ∈ Finset.Icc 1 U, |T1_inner cfg N q₁ a₀ z η w d| ≤ (N : ℝ) * L / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    unfold T1_inner
    calc _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
            (η / 2) * (N : ℝ) < ((d * m : ℕ) : ℝ) ∧ ((d * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
            (d * m) ≡ a₀ [MOD q₁]),
          |(w (((d * m : ℕ) : ℝ) / (N : ℝ)) * Real.log (((d * m : ℕ) : ℝ) / (d : ℝ))) *
            roughInd z m * (G_k cfg N (N - d * m) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ (Finset.Icc 1 N).filter (fun m =>
            (η / 2) * (N : ℝ) < ((d * m : ℕ) : ℝ) ∧ ((d * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
            (d * m) ≡ a₀ [MOD q₁]), L := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hhi := (Finset.mem_filter.mp hm).2.2.1
          have hdm_div : ((d * m : ℕ) : ℝ) / (d : ℝ) = (m : ℝ) := by
            rw [Nat.cast_mul, mul_div_cancel_left₀ _ hdR_pos.ne']
          have hlog_le : |Real.log (((d * m : ℕ) : ℝ) / (d : ℝ))| ≤ L := by
            rw [hdm_div, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hm1))]
            exact Real.log_le_log (by exact_mod_cast hm1)
              (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2)
          have hw_le : |w (((d * m : ℕ) : ℝ) / (N : ℝ))| ≤ 1 := by
            rw [abs_of_nonneg (hw_range _).1]; exact (hw_range _).2
          have hr_le : |roughInd z m| ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
          have hg_le : |(G_k cfg N (N - d * m) : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hGk_le1 _ hhi
          rw [abs_mul, abs_mul, abs_mul]
          calc _ ≤ (1 * L) * 1 * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul hw_le hlog_le (abs_nonneg _) zero_le_one)
                  hr_le (abs_nonneg _) (by positivity)) hg_le (abs_nonneg _) (by positivity)
            _ = L := by ring
      _ = (((Finset.Icc 1 N).filter _).card : ℝ) * L := by simp
      _ ≤ ((N : ℝ) / (d : ℝ)) * L := mul_le_mul_of_nonneg_right (hcard_mult d hd1) hL_pos.le
      _ = (N : ℝ) * L / (d : ℝ) := by ring
  have hT2_inner_bd : ∀ q : ℕ, 0 < q → |T2_inner cfg N q₁ a₀ z η w q| ≤ (N : ℝ) / (q : ℝ) := by
    intro q hq
    unfold T2_inner
    calc _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
            (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
            (q * m) ≡ a₀ [MOD q₁]),
          |w (((q * m : ℕ) : ℝ) / (N : ℝ)) * roughInd z m * (G_k cfg N (N - q * m) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ (Finset.Icc 1 N).filter (fun m =>
            (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ ((q * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
            (q * m) ≡ a₀ [MOD q₁]), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hhi := (Finset.mem_filter.mp hm).2.2.1
          have hw_le : |w (((q * m : ℕ) : ℝ) / (N : ℝ))| ≤ 1 := by
            rw [abs_of_nonneg (hw_range _).1]; exact (hw_range _).2
          have hr_le : |roughInd z m| ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
          have hg_le : |(G_k cfg N (N - q * m) : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hGk_le1 _ hhi
          rw [abs_mul, abs_mul]
          calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul hw_le hr_le (abs_nonneg _) zero_le_one)
                hg_le (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
      _ = (((Finset.Icc 1 N).filter _).card : ℝ) := by simp
      _ ≤ (N : ℝ) / (q : ℝ) := hcard_mult q hq
  have hstrip_inv : ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N),
        (1 : ℝ) / (d : ℝ) ≤ 4 * (1 + δ₁) * L ^ 2 * L ^ (-A') := by
    have hω := omega_le_two_mul_log (show 2 ≤ N by omega)
    calc _ ≤ ((N.primeFactors.card : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) :=
          sum_rough_not_coprime_inv_le (show 1 ≤ z by omega) hU1 (by omega)
      _ = (N.primeFactors.card : ℝ) * ((1 : ℝ) / (z : ℝ)) * (1 + Real.log (U : ℝ)) := by ring
      _ ≤ (2 * L) * (2 * L ^ (-A')) * ((1 + δ₁) * L) :=
          mul_le_mul (mul_le_mul hω hinv_z (by positivity) (by positivity))
            h1logU_le h1logU_nn (by positivity)
      _ = 4 * (1 + δ₁) * L ^ 2 * L ^ (-A') := by ring
  constructor
  · rw [T1_sum_expand_eq cfg hN_pos hη0 hwN_van]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 U) (fun d => Nat.Coprime d N)
      (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * T1_inner cfg N q₁ a₀ z η w d)
    have hdiff : (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
            T1_inner cfg N q₁ a₀ z η w d) - T1_cop_sum cfg N q₁ a₀ z U η w =
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d * T1_inner cfg N q₁ a₀ z η w d := by
      unfold T1_cop_sum; linarith only [hsplit]
    rw [hdiff]
    calc _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => ¬ Nat.Coprime d N),
            if isRough z d then ((N : ℝ) * L) * ((1 : ℝ) / (d : ℝ)) else 0 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hd_Icc := (Finset.mem_filter.mp hd).1
          unfold roughInd; split_ifs with hr
          · rw [mul_one, abs_mul]
            calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |T1_inner cfg N q₁ a₀ z η w d|
                ≤ 1 * ((N : ℝ) * L / (d : ℝ)) :=
                  mul_le_mul (abs_moebius_real_le_one d) (hT1_inner_bd d hd_Icc) (abs_nonneg _) zero_le_one
              _ = ((N : ℝ) * L) * ((1 : ℝ) / (d : ℝ)) := by ring
          · simp
      _ = ((N : ℝ) * L) * ∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N),
            (1 : ℝ) / (d : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
          congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d; simp only [Finset.mem_filter]; tauto
      _ ≤ ((N : ℝ) * L) * (4 * (1 + δ₁) * L ^ 2 * L ^ (-A')) :=
          mul_le_mul_of_nonneg_left hstrip_inv (by positivity)
      _ = 4 * (1 + δ₁) * (N : ℝ) * (L ^ 3 * L ^ (-A')) := by ring
      _ ≤ 4 * (1 + δ₁) * (N : ℝ) * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_absorb 3 (by norm_num)) (by positivity)
  · rw [T2_sum_expand_eq cfg hN_pos hη0 hwN_van]
    let f2 : ℕ × ℕ → ℝ := fun x =>
      ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt x.2 *
        roughInd z (x.1 * x.2) * T2_inner cfg N q₁ a₀ z η w (x.1 * x.2)
    have hdiff : (∑ d ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U, f2 (d, ℓ)) - T2_cop_sum cfg N q₁ a₀ z U η w =
        ∑ x ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun x => ¬ (Nat.Coprime x.1 N ∧ Nat.Coprime x.2 N)),
          f2 x := by
      have h1 : (∑ d ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U, f2 (d, ℓ)) =
          ∑ x ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 U, f2 x := (Finset.sum_product ..).symm
      have h2 : T2_cop_sum cfg N q₁ a₀ z U η w = ∑ x ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
            (fun x => Nat.Coprime x.1 N ∧ Nat.Coprime x.2 N), f2 x := by
        change (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N), f2 (d, ℓ)) = _
        rw [← Finset.sum_product]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨d, ℓ⟩; simp only [Finset.mem_product, Finset.mem_filter]; tauto
      rw [h1, h2]
      have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 U ×ˢ Finset.Icc 1 U)
        (fun x => Nat.Coprime x.1 N ∧ Nat.Coprime x.2 N) f2
      linarith only [hsp]
    change |(∑ d ∈ Finset.Icc 1 U, ∑ ℓ ∈ Finset.Icc 1 U, f2 (d, ℓ)) - T2_cop_sum cfg N q₁ a₀ z U η w| ≤ _
    rw [hdiff]
    have hpt2 : ∀ x ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
          (fun x => ¬ (Nat.Coprime x.1 N ∧ Nat.Coprime x.2 N)),
        |f2 x| ≤ (N : ℝ) *
          ((if isRough z x.1 ∧ ¬ Nat.Coprime x.1 N then (1 : ℝ) / (x.1 : ℝ) else 0) *
              (ArithmeticFunction.vonMangoldt x.2 / (x.2 : ℝ)) +
            ((1 : ℝ) / (x.1 : ℝ)) *
              (if isRough z x.2 ∧ ¬ Nat.Coprime x.2 N then L * ((1 : ℝ) / (x.2 : ℝ)) else 0)) := by
      intro ⟨d, ℓ⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      have hd1 : 1 ≤ d := hx.1.1.1
      have hℓ1 : 1 ≤ ℓ := hx.1.2.1
      have hℓU : ℓ ≤ U := hx.1.2.2
      have hdl1 : 0 < d * ℓ := Nat.mul_pos hd1 hℓ1
      dsimp only [f2]
      rw [roughInd_mul]
      by_cases hrough : isRough z d ∧ isRough z ℓ
      · have hrd : roughInd z d = 1 := by simp [roughInd, hrough.1]
        have hrℓ : roughInd z ℓ = 1 := by simp [roughInd, hrough.2]
        rw [hrd, hrℓ, mul_one, mul_one, abs_mul, abs_mul,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hbd : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * ArithmeticFunction.vonMangoldt ℓ *
              |T2_inner cfg N q₁ a₀ z η w (d * ℓ)| ≤
            (N : ℝ) * ((1 : ℝ) / (d : ℝ)) * (ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ)) := by
          calc _ ≤ 1 * ArithmeticFunction.vonMangoldt ℓ * ((N : ℝ) / ((d * ℓ : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d)
                  ArithmeticFunction.vonMangoldt_nonneg) (hT2_inner_bd (d * ℓ) hdl1)
                  (abs_nonneg _) (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
            _ = (N : ℝ) * ((1 : ℝ) / (d : ℝ)) * (ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ)) := by
                rw [Nat.cast_mul]; ring
        have hΛ_le : ArithmeticFunction.vonMangoldt ℓ ≤ L := by
          have h1 : ArithmeticFunction.vonMangoldt ℓ ≤ Real.log (ℓ : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          have h2 : Real.log (ℓ : ℝ) ≤ Real.log (U : ℝ) :=
            Real.log_le_log (by exact_mod_cast hℓ1) (by exact_mod_cast hℓU)
          have h3 : Real.log (U : ℝ) ≤ L := by nlinarith only [hlogU_le, hδ₁_le1, hL_pos]
          linarith only [h1, h2, h3]
        rcases not_and_or.mp hx.2 with hnd | hnℓ
        · have hterm1 : (if isRough z d ∧ ¬ Nat.Coprime d N then (1 : ℝ) / (d : ℝ) else 0) = (1 : ℝ) / (d : ℝ) := by
            simp [hrough.1, hnd]
          rw [hterm1]
          have hnn2 : 0 ≤ ((1 : ℝ) / (d : ℝ)) *
              (if isRough z ℓ ∧ ¬ Nat.Coprime ℓ N then L * ((1 : ℝ) / (ℓ : ℝ)) else 0) := by
            split_ifs <;> positivity
          nlinarith only [hbd, hnn2, hNR_pos]
        · have hterm2 : (if isRough z ℓ ∧ ¬ Nat.Coprime ℓ N then L * ((1 : ℝ) / (ℓ : ℝ)) else 0) =
              L * ((1 : ℝ) / (ℓ : ℝ)) := by simp [hrough.2, hnℓ]
          rw [hterm2]
          have hnn1 : 0 ≤ (if isRough z d ∧ ¬ Nat.Coprime d N then (1 : ℝ) / (d : ℝ) else 0) *
              (ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ)) := by
            split_ifs
            · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
            · simp
          have hle2 : (N : ℝ) * ((1 : ℝ) / (d : ℝ)) * (ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ)) ≤
              (N : ℝ) * (((1 : ℝ) / (d : ℝ)) * (L * ((1 : ℝ) / (ℓ : ℝ)))) := by
            have : ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) ≤ L * ((1 : ℝ) / (ℓ : ℝ)) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hΛ_le (Nat.cast_nonneg _)
            nlinarith only [this, show 0 ≤ (N : ℝ) * ((1 : ℝ) / (d : ℝ)) by positivity]
          nlinarith only [hbd, hle2, hnn1, hNR_pos]
      · have hzero : roughInd z d * roughInd z ℓ = 0 := by
          unfold roughInd; split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hrough
          · ring
          · ring
          · ring
        rw [hzero, mul_zero, zero_mul, abs_zero]
        refine mul_nonneg hNR_pos.le (add_nonneg ?_ ?_)
        · split_ifs
          · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
          · simp
        · split_ifs <;> positivity
    have hsum_all := by
      calc |∑ x ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
              (fun x => ¬ (Nat.Coprime x.1 N ∧ Nat.Coprime x.2 N)), f2 x|
          ≤ ∑ x ∈ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter
              (fun x => ¬ (Nat.Coprime x.1 N ∧ Nat.Coprime x.2 N)), |f2 x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 U,
              (N : ℝ) *
                ((if isRough z x.1 ∧ ¬ Nat.Coprime x.1 N then (1 : ℝ) / (x.1 : ℝ) else 0) *
                    (ArithmeticFunction.vonMangoldt x.2 / (x.2 : ℝ)) +
                  ((1 : ℝ) / (x.1 : ℝ)) *
                    (if isRough z x.2 ∧ ¬ Nat.Coprime x.2 N then L * ((1 : ℝ) / (x.2 : ℝ)) else 0)) := by
            refine (Finset.sum_le_sum hpt2).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun x _ _ => ?_)
            refine mul_nonneg hNR_pos.le (add_nonneg ?_ ?_)
            · split_ifs
              · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
              · simp
            · split_ifs <;> positivity
        _ = (N : ℝ) * ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => isRough z d ∧ ¬ Nat.Coprime d N), (1 : ℝ) / (d : ℝ)) *
              (∑ ℓ ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ)) +
            (∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ)) *
              (L * ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => isRough z ℓ ∧ ¬ Nat.Coprime ℓ N), (1 : ℝ) / (ℓ : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
            congr 1; congr 1
            · rw [Finset.sum_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
            · rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => ?_
              dsimp only
              rw [Finset.sum_filter, Finset.mul_sum]
    have hΛ_sum : ∑ ℓ ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) ≤ (1 + δ₁) ^ 2 * L ^ 2 := by
      calc _ ≤ (1 + Real.log (U : ℝ)) * Real.log (U : ℝ) := sum_vonMangoldt_div_le hU1
        _ ≤ ((1 + δ₁) * L) * ((1 + δ₁) * L) :=
            mul_le_mul h1logU_le (by nlinarith only [hlogU_le, hL4])
              (Real.log_nonneg (by exact_mod_cast hU1)) (by positivity)
        _ = (1 + δ₁) ^ 2 * L ^ 2 := by ring
    have hharm_sum : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ (1 + δ₁) * L :=
      (harmonic_sum_le_one_add_log hU1).trans h1logU_le
    have h1d_ge1 : (1 : ℝ) ≤ 1 + δ₁ := by linarith only [hδ₁_pos]
    calc _ ≤ (N : ℝ) * ((4 * (1 + δ₁) * L ^ 2 * L ^ (-A')) * ((1 + δ₁) ^ 2 * L ^ 2) +
              ((1 + δ₁) * L) * (L * (4 * (1 + δ₁) * L ^ 2 * L ^ (-A')))) := by
          refine hsum_all.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hNR_pos.le)
          · exact mul_le_mul hstrip_inv hΛ_sum
              (Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
              (by positivity)
          · exact mul_le_mul hharm_sum (mul_le_mul_of_nonneg_left hstrip_inv hL_pos.le)
              (mul_nonneg hL_pos.le (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
      _ = 4 * (1 + δ₁) ^ 3 * (N : ℝ) * (L ^ 4 * L ^ (-A')) +
            4 * (1 + δ₁) ^ 2 * (N : ℝ) * (L ^ 4 * L ^ (-A')) := by ring
      _ ≤ 4 * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) + 4 * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by
          have h1d23 : (1 + δ₁) ^ 2 ≤ (1 + δ₁) ^ 3 := pow_le_pow_right₀ h1d_ge1 (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_left (hL_absorb 4 (by norm_num)) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1d23 (by norm_num)) hNR_pos.le)
              (hL_absorb 4 (by norm_num)) (by positivity) (by positivity))
      _ = 8 * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by ring

private lemma S_Gk_mul_intervalIntegrable {k : ℕ} (cfg : WindowConfig k)
    {N q₁ a₀ z q : ℕ} {η : ℝ} {f : ℝ → ℝ}
    (hN_pos : 0 < N) (hq : 0 < q) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hf : ContinuousOn f (Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)))) :
    IntervalIntegrable (fun t => S_Gk cfg N q₁ a₀ z q η t * f t) volume
      ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hmid_le : (η / 2) * (N : ℝ) ≤ (1 - η / 2) * (N : ℝ) := by nlinarith only [hη1, hNR_pos]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hmid_le]
  let a_seq : ℕ → ℝ := fun m =>
    if (η / 2) * (N : ℝ) < ((q * m : ℕ) : ℝ) ∧ (q * m) ≡ a₀ [MOD q₁] then
      roughInd z m * (G_k cfg N (N - q * m) : ℝ)
    else 0
  have hmeas : Measurable (fun t : ℝ => ∑ m ∈ Finset.Icc 1 ⌊t / (q : ℝ)⌋₊, a_seq m) :=
    (measurable_from_nat (f := fun n => ∑ m ∈ Finset.Icc 1 n, a_seq m)).comp
      (Nat.measurable_floor.comp (measurable_id.div_const (q : ℝ)))
  have hcongr : Set.EqOn (fun t => S_Gk cfg N q₁ a₀ z q η t * f t)
      (fun t => (∑ m ∈ Finset.Icc 1 ⌊t / (q : ℝ)⌋₊, a_seq m) * f t)
      (Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ))) := by
    intro t ht
    dsimp only
    congr 1
    unfold S_Gk; dsimp only [a_seq]; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hfl : m ≤ ⌊t / (q : ℝ)⌋₊ ↔ ((q * m : ℕ) : ℝ) ≤ t := by
      rw [Nat.le_floor_iff (div_nonneg (by nlinarith only [ht.1, hη0, hNR_pos]) hqR_pos.le),
        le_div_iff₀ hqR_pos, mul_comm, Nat.cast_mul]
    rw [hfl]
    constructor
    · rintro ⟨⟨hm1, _⟩, hlo, hmt, hmod⟩; exact ⟨⟨hm1, hmt⟩, hlo, hmod⟩
    · rintro ⟨⟨hm1, hmt⟩, hlo, hmod⟩
      have hmN : m ≤ N := by
        have h1 : (m : ℝ) ≤ ((q * m : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left m hq
        exact_mod_cast (show (m : ℝ) ≤ (N : ℝ) from h1.trans (hmt.trans (by nlinarith only [ht.2, hη0, hNR_pos])))
      exact ⟨⟨hm1, hmN⟩, hlo, hmt, hmod⟩
  rw [integrableOn_congr_fun hcongr measurableSet_Icc]
  have hbd : ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      |∑ m ∈ Finset.Icc 1 ⌊t / (q : ℝ)⌋₊, a_seq m| ≤ ∑ m ∈ Finset.Icc 1 N, |a_seq m| := by
    intro t ht
    have hfl : ⌊t / (q : ℝ)⌋₊ ≤ N := by
      refine Nat.floor_le_of_le ?_
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc t / (q : ℝ) ≤ t := div_le_self (by nlinarith only [ht.1, hη0, hNR_pos]) hq1
        _ ≤ (N : ℝ) := ht.2.trans (by nlinarith only [hη0, hNR_pos])
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl) fun _ _ _ => abs_nonneg _)
  refine (hf.integrableOn_Icc.norm.const_mul (∑ m ∈ Finset.Icc 1 N, |a_seq m|)).mono'
    (hmeas.aestronglyMeasurable.mul hf.integrableOn_Icc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd t ht) (abs_nonneg _)

private lemma typeI_Main_W_eq {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ} {η : ℝ}
    {w : ℝ → ℝ} (hN_pos : 0 < N) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w) :
    let g1' : ℕ → ℝ → ℝ := fun d t =>
      (deriv w (t / (N : ℝ)) / (N : ℝ)) * Real.log (t / (d : ℝ)) + w (t / (N : ℝ)) / t
    let g2' : ℝ → ℝ := fun t => deriv w (t / (N : ℝ)) / (N : ℝ)
    Main_W_val cfg N q₁ a₀ z U η w =
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
          (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
            ((1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t)) -
      (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
            roughInd z (d * ℓ) *
            (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
              ((1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t)) := by
  intro g1' g2'
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hmid_le : (η / 2) * (N : ℝ) ≤ (1 - η / 2) * (N : ℝ) := by nlinarith only [hη1, hNR_pos]
  have hwN_cont' : Continuous g2' :=
    ((hw_diff.continuous_deriv (by simp)).comp (continuous_id.div_const (N : ℝ))).div_const (N : ℝ)
  have hcont_g1' : ∀ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
      ContinuousOn (g1' d) (Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ))) := by
    intro d hd t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have h1 : ContinuousAt (fun x : ℝ => (deriv w (x / (N : ℝ)) / (N : ℝ)) * Real.log (x / (d : ℝ))) t :=
      hwN_cont'.continuousAt.mul ((continuousAt_id.div_const (d : ℝ)).log (div_pos ht_pos hdR_pos).ne')
    have h2 : ContinuousAt (fun x : ℝ => w (x / (N : ℝ)) / x) t :=
      (hw_diff.continuous.comp (continuous_id.div_const (N : ℝ))).continuousAt.div
        continuousAt_id ht_pos.ne'
    exact (h1.add h2).continuousWithinAt
  have hsum1 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
          (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
            ((1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t)) =
      - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) *
              (S_Gk cfg N q₁ a₀ z 1 η t * g1' d t) := by
    rw [intervalIntegral.integral_finsetSum fun d hd =>
        (S_Gk_mul_intervalIntegrable cfg hN_pos Nat.one_pos hη0 hη1 (hcont_g1' d hd)).const_mul _,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_neg, neg_inj, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hsum2 : (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
            roughInd z (d * ℓ) *
            (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
              ((1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t)) =
      - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
                roughInd z (d * ℓ) / ((d : ℝ) * (ℓ : ℝ)) *
                (S_Gk cfg N q₁ a₀ z 1 η t * g2' t) := by
    have hint_g2 := S_Gk_mul_intervalIntegrable cfg (q₁ := q₁) (a₀ := a₀) (z := z)
      hN_pos Nat.one_pos hη0 hη1 hwN_cont'.continuousOn
    rw [intervalIntegral.integral_finsetSum fun d _ =>
          intervalIntegrable_finset_sum _ fun ℓ _ => hint_g2.const_mul _,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_finsetSum fun ℓ _ => hint_g2.const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [mul_neg, neg_inj, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by rw [Nat.cast_mul]; ring
  rw [hsum1, hsum2, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub]
  have hint1 : IntervalIntegrable (fun t => ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) *
          (S_Gk cfg N q₁ a₀ z 1 η t * g1' d t)) volume ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) :=
    intervalIntegrable_finset_sum _ fun d hd =>
      (S_Gk_mul_intervalIntegrable cfg hN_pos Nat.one_pos hη0 hη1 (hcont_g1' d hd)).const_mul _
  have hint2 : IntervalIntegrable (fun t => ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
            roughInd z (d * ℓ) / ((d : ℝ) * (ℓ : ℝ)) *
            (S_Gk cfg N q₁ a₀ z 1 η t * g2' t)) volume ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) :=
    intervalIntegrable_finset_sum _ fun _ _ => intervalIntegrable_finset_sum _ fun _ _ =>
      (S_Gk_mul_intervalIntegrable cfg hN_pos Nat.one_pos hη0 hη1 hwN_cont'.continuousOn).const_mul _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  unfold Main_W_val
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hmid_le] at ht
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  rw [(hasDerivAt_W_UVz N z U U ht_pos).deriv]
  unfold W_UVz
  dsimp only [g1', g2']
  set S1 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ) * Real.log (t / (d : ℝ))
  set S2 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        roughInd z (d * ℓ) / ((d : ℝ) * (ℓ : ℝ))
  set S3 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)
  have hsplit : S_Gk cfg N q₁ a₀ z 1 η t *
        ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (S1 - S2) + w (t / (N : ℝ)) * (S3 / t)) =
      S_Gk cfg N q₁ a₀ z 1 η t * ((deriv w (t / (N : ℝ)) / (N : ℝ)) * S1 + w (t / (N : ℝ)) * (S3 / t)) -
      S_Gk cfg N q₁ a₀ z 1 η t * ((deriv w (t / (N : ℝ)) / (N : ℝ)) * S2) := by ring
  rw [hsplit]
  congr 1
  · dsimp only [S1, S3]
    rw [mul_add, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  · dsimp only [S2]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => by ring

private lemma typeI_cop_sub_Main_W_bound {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ}
    {η δ₁ M_w C_cmp A A' : ℝ} {w : ℝ → ℝ}
    (hN_pos : 0 < N) (hL4 : 4 < Real.log (N : ℝ)) (hU1 : 1 ≤ U)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) (hδ₁_pos : 0 < δ₁)
    (hMw_nn : 0 ≤ M_w) (hC_cmp_pos : 0 < C_cmp)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1)
    (hMw : ∀ x : ℝ, |deriv w x| ≤ M_w)
    (hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t →
      w (t / (N : ℝ)) = 0 ∧ (deriv w (t / (N : ℝ)) / (N : ℝ)) = 0)
    (hU2_le : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * δ₁))
    (hU2 : (N : ℝ) ^ (2 * δ₁) ≤ (η / 4) * (N : ℝ))
    (hlogU_le : Real.log (U : ℝ) ≤ δ₁ * Real.log (N : ℝ))
    (hL_absorb : ∀ j : ℕ, j ≤ 6 → (Real.log (N : ℝ)) ^ j * (Real.log (N : ℝ)) ^ (-A') ≤ (Real.log (N : ℝ)) ^ (-A))
    (hcmpN : ∀ q : ℕ, (q : ℝ) ≤ (N : ℝ) ^ (2 * δ₁) → isRough z q → Nat.Coprime q N →
      ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
        |S_Gk cfg N q₁ a₀ z q η t - (1 / (q : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t| ≤
          C_cmp * ((N : ℝ) / (q : ℝ)) * (Real.log (N : ℝ)) ^ (-A')) :
    |(T1_cop_sum cfg N q₁ a₀ z U η w - T2_cop_sum cfg N q₁ a₀ z U η w) -
        Main_W_val cfg N q₁ a₀ z U η w| ≤
      2 * (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  set L : ℝ := Real.log (N : ℝ)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have h1logU_le : 1 + Real.log (U : ℝ) ≤ (1 + δ₁) * L := by nlinarith only [hlogU_le, hL4]
  have hmid_le : (η / 2) * (N : ℝ) ≤ (1 - η / 2) * (N : ℝ) := by nlinarith only [hη1, hNR_pos]
  let g1 : ℕ → ℝ → ℝ := fun d t => w (t / (N : ℝ)) * Real.log (t / (d : ℝ))
  let g1' : ℕ → ℝ → ℝ := fun d t =>
    (deriv w (t / (N : ℝ)) / (N : ℝ)) * Real.log (t / (d : ℝ)) + w (t / (N : ℝ)) / t
  let g2' : ℝ → ℝ := fun t => deriv w (t / (N : ℝ)) / (N : ℝ)
  have hwN_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => w (x / (N : ℝ))) (g2' t) t := by
    intro t
    have hd1 : HasDerivAt w (deriv w (t / (N : ℝ))) (t / (N : ℝ)) :=
      (hw_diff.differentiable (by simp) _).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ => x / (N : ℝ)) (1 / (N : ℝ)) t := (hasDerivAt_id' t).div_const (N : ℝ)
    have hd : HasDerivAt (fun x : ℝ => w (x / (N : ℝ))) (deriv w (t / (N : ℝ)) * (1 / (N : ℝ))) t :=
      hd1.comp t hd2
    exact hd.congr_deriv (by dsimp [g2']; ring)
  have hwN_cont' : Continuous g2' :=
    ((hw_diff.continuous_deriv (by simp)).comp (continuous_id.div_const (N : ℝ))).div_const (N : ℝ)
  have hT1_cop_int : T1_cop_sum cfg N q₁ a₀ z U η w =
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
          (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
            S_Gk cfg N q₁ a₀ z d η t * g1' d t) := by
    unfold T1_cop_sum
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := hd_Icc.1
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hd_le_η : (d : ℝ) ≤ (η / 4) * (N : ℝ) := by
      have h1 : (d : ℝ) ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast hd_Icc.2.trans (Nat.le_mul_of_pos_right U hU1)
      exact (h1.trans hU2_le).trans hU2
    congr 1
    unfold T1_inner
    exact sum_S_Gk_mul_eq_neg_integral cfg hd_pos hη0 hη1 hd_le_η (g := g1 d) (g' := g1' d)
      (fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        have hd_log : HasDerivAt (fun x : ℝ => Real.log (x / (d : ℝ))) (1 / t) t := by
          have h := ((hasDerivAt_id' t).div_const (d : ℝ)).log (div_pos ht_pos hdR_pos).ne'
          convert h using 1; field_simp [ht_pos.ne', hdR_pos.ne']
        exact ((hwN_deriv t).mul hd_log).congr_deriv (by dsimp [g1', g2']; ring))
      (fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        have h1 : ContinuousAt (fun x : ℝ => g2' x * Real.log (x / (d : ℝ))) t :=
          hwN_cont'.continuousAt.mul ((continuousAt_id.div_const (d : ℝ)).log (div_pos ht_pos hdR_pos).ne')
        have h2 : ContinuousAt (fun x : ℝ => w (x / (N : ℝ)) / x) t :=
          (hw_diff.continuous.comp (continuous_id.div_const (N : ℝ))).continuousAt.div
            continuousAt_id ht_pos.ne'
        exact (h1.add h2).continuousWithinAt)
      (fun t ht => by
        have hv := hwN_van t ht
        exact ⟨by dsimp [g1]; rw [hv.1, zero_mul], by dsimp [g1']; rw [hv.1, hv.2]; ring⟩)
  have hT2_cop_int : T2_cop_sum cfg N q₁ a₀ z U η w =
      ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
            roughInd z (d * ℓ) *
            (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
              S_Gk cfg N q₁ a₀ z (d * ℓ) η t * g2' t) := by
    unfold T2_cop_sum
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hℓ_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
    have hdl_pos : 0 < d * ℓ := Nat.mul_pos hd_Icc.1 hℓ_Icc.1
    have hdl_le_η : ((d * ℓ : ℕ) : ℝ) ≤ (η / 4) * (N : ℝ) :=
      ((by exact_mod_cast Nat.mul_le_mul hd_Icc.2 hℓ_Icc.2 : ((d * ℓ : ℕ) : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans
        hU2_le).trans hU2
    congr 1
    unfold T2_inner
    exact sum_S_Gk_mul_eq_neg_integral cfg hdl_pos hη0 hη1 hdl_le_η
      (fun t _ => hwN_deriv t) hwN_cont'.continuousOn hwN_van
  rw [hT1_cop_int, hT2_cop_int, typeI_Main_W_eq cfg hN_pos hη0 hη1 hw_diff]
  set Diff1 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
      (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
        (S_Gk cfg N q₁ a₀ z d η t - (1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t)
  set Diff2 : ℝ := ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
    ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        roughInd z (d * ℓ) *
        (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          (S_Gk cfg N q₁ a₀ z (d * ℓ) η t - (1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t)
  have hrearr :
      ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
            (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)), S_Gk cfg N q₁ a₀ z d η t * g1' d t)) -
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
              roughInd z (d * ℓ) *
              (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)), S_Gk cfg N q₁ a₀ z (d * ℓ) η t * g2' t))) -
      ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
            (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
              ((1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t)) -
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
              roughInd z (d * ℓ) *
              (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
                ((1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t))) =
      Diff1 - Diff2 := by
    have h1 : ∀ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)), S_Gk cfg N q₁ a₀ z d η t * g1' d t) -
        (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          ((1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t) =
        - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          (S_Gk cfg N q₁ a₀ z d η t - (1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hcg1 : ContinuousOn (g1' d) (Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ))) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have ha : ContinuousAt (fun x : ℝ => g2' x * Real.log (x / (d : ℝ))) t :=
          hwN_cont'.continuousAt.mul ((continuousAt_id.div_const (d : ℝ)).log (div_pos ht_pos hdR_pos).ne')
        have hb : ContinuousAt (fun x : ℝ => w (x / (N : ℝ)) / x) t :=
          (hw_diff.continuous.comp (continuous_id.div_const (N : ℝ))).continuousAt.div
            continuousAt_id ht_pos.ne'
        exact (ha.add hb).continuousWithinAt
      have hintA := S_Gk_mul_intervalIntegrable cfg (q₁ := q₁) (a₀ := a₀) (z := z) hN_pos hd_pos hη0 hη1 hcg1
      have hintB : IntervalIntegrable (fun t => ((1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t)
          volume ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) :=
        ((S_Gk_mul_intervalIntegrable cfg (q₁ := q₁) (a₀ := a₀) (z := z) hN_pos Nat.one_pos hη0 hη1 hcg1).const_mul (1 / (d : ℝ))).congr
          (fun t _ => by ring)
      rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← intervalIntegral.integral_sub hintA hintB]
      congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
    have h2 : ∀ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
        ∀ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
        (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)), S_Gk cfg N q₁ a₀ z (d * ℓ) η t * g2' t) -
        (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          ((1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t) =
        - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          (S_Gk cfg N q₁ a₀ z (d * ℓ) η t - (1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t := by
      intro d hd ℓ hℓ
      have hdl_pos : 0 < d * ℓ := Nat.mul_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
      have hintA := S_Gk_mul_intervalIntegrable cfg (q₁ := q₁) (a₀ := a₀) (z := z) hN_pos hdl_pos hη0 hη1 hwN_cont'.continuousOn
      have hintB : IntervalIntegrable (fun t => ((1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t)
          volume ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) :=
        ((S_Gk_mul_intervalIntegrable cfg (q₁ := q₁) (a₀ := a₀) (z := z) hN_pos Nat.one_pos hη0 hη1 hwN_cont'.continuousOn).const_mul
          (1 / ((d * ℓ : ℕ) : ℝ))).congr (fun t _ => by ring)
      rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, ← intervalIntegral.integral_sub hintA hintB]
      congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
    have hsubA :
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
              (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)), S_Gk cfg N q₁ a₀ z d η t * g1' d t)) -
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d *
              (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
                ((1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t)) = Diff1 := by
      dsimp only [Diff1]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => by rw [← mul_sub, h1 d hd]
    have hsubB :
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
                roughInd z (d * ℓ) *
                (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
                  S_Gk cfg N q₁ a₀ z (d * ℓ) η t * g2' t)) -
        (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
                roughInd z (d * ℓ) *
                (- ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
                  ((1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g2' t)) = Diff2 := by
      dsimp only [Diff2]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ => by rw [← mul_sub, h2 d hd ℓ hℓ]
    linarith only [hsubA, hsubB]
  rw [hrearr]
  have hlen : |(1 - η / 2) * (N : ℝ) - (η / 2) * (N : ℝ)| ≤ (N : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hmid_le)]; nlinarith only [hη0, hNR_pos]
  have hpart1 : |Diff1| ≤ (M_w + 2 / η) * C_cmp * (1 + δ₁) * (N : ℝ) * L ^ (-A) := by
    dsimp only [Diff1]
    calc
      _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((M_w + 2 / η) * C_cmp * (N : ℝ) * L * L ^ (-A')) * ((1 : ℝ) / (d : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hdN : Nat.Coprime d N := (Finset.mem_filter.mp hd).2
        have hd_pos : 0 < d := hd_Icc.1
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        unfold roughInd; split_ifs with hd_rough
        · rw [mul_one, abs_mul, abs_neg]
          have hd_le_N2 : (d : ℝ) ≤ (N : ℝ) ^ (2 * δ₁) :=
            (by exact_mod_cast hd_Icc.2.trans (Nat.le_mul_of_pos_right U hU1) :
              (d : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hU2_le
          have hpt : ∀ t ∈ Set.uIoc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
              ‖(S_Gk cfg N q₁ a₀ z d η t - (1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t‖ ≤
                (C_cmp * ((N : ℝ) / (d : ℝ)) * L ^ (-A')) * ((M_w + 2 / η) * L / (N : ℝ)) := by
            intro t ht
            rw [Set.uIoc_of_le hmid_le] at ht
            have ht_Icc : t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) := ⟨ht.1.le, ht.2⟩
            have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_Icc.1
            have hS_bd := hcmpN d hd_le_N2 hd_rough hdN t ht_Icc
            have hg1_bd : |g1' d t| ≤ (M_w + 2 / η) * L / (N : ℝ) := by
              have htd_ge1 : (1 : ℝ) ≤ t / (d : ℝ) := by
                rw [one_le_div hdR_pos]
                have hd_le_η : (d : ℝ) ≤ (η / 4) * (N : ℝ) := hd_le_N2.trans hU2
                linarith only [hd_le_η, ht_Icc.1, hη0, hNR_pos]
              have htd_le_N : t / (d : ℝ) ≤ (N : ℝ) := by
                calc t / (d : ℝ) ≤ t := div_le_self ht_pos.le (by exact_mod_cast hd_pos)
                  _ ≤ (N : ℝ) := ht_Icc.2.trans (by nlinarith only [hη0, hNR_pos])
              have hlog_le : |Real.log (t / (d : ℝ))| ≤ L := by
                rw [abs_of_nonneg (Real.log_nonneg htd_ge1)]
                exact Real.log_le_log (by linarith) htd_le_N
              have ht1 : |(deriv w (t / (N : ℝ)) / (N : ℝ)) * Real.log (t / (d : ℝ))| ≤ M_w * L / (N : ℝ) := by
                rw [abs_mul, abs_div, abs_of_pos hNR_pos]
                calc _ ≤ (M_w / (N : ℝ)) * L :=
                      mul_le_mul (div_le_div_of_nonneg_right (hMw _) hNR_pos.le) hlog_le (abs_nonneg _)
                        (div_nonneg hMw_nn hNR_pos.le)
                  _ = M_w * L / (N : ℝ) := by ring
              have ht2 : |w (t / (N : ℝ)) / t| ≤ (2 / η) * L / (N : ℝ) := by
                rw [abs_div, abs_of_pos ht_pos, abs_of_nonneg (hw_range _).1]
                have h1 : w (t / (N : ℝ)) / t ≤ 1 / ((η / 2) * (N : ℝ)) :=
                  div_le_div₀ zero_le_one (hw_range _).2 (by positivity) ht_Icc.1
                have h2 : 1 / ((η / 2) * (N : ℝ)) = (2 / η) * 1 / (N : ℝ) := by
                  field_simp [hη0.ne', hNR_pos.ne']
                have h3 : (2 / η) * 1 / (N : ℝ) ≤ (2 / η) * L / (N : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by positivity)) hNR_pos.le
                linarith only [h1, h2, h3]
              dsimp only [g1']
              have htri := abs_add_le ((deriv w (t / (N : ℝ)) / (N : ℝ)) * Real.log (t / (d : ℝ)))
                (w (t / (N : ℝ)) / t)
              have hcomb : M_w * L / (N : ℝ) + (2 / η) * L / (N : ℝ) = (M_w + 2 / η) * L / (N : ℝ) := by ring
              linarith only [htri, ht1, ht2, hcomb]
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul hS_bd hg1_bd (abs_nonneg _) (by positivity)
          have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [Real.norm_eq_abs] at hint_bd
          calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| *
                  |∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
                    (S_Gk cfg N q₁ a₀ z d η t - (1 / (d : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) * g1' d t|
              ≤ 1 * (((C_cmp * ((N : ℝ) / (d : ℝ)) * L ^ (-A')) * ((M_w + 2 / η) * L / (N : ℝ))) * (N : ℝ)) :=
                mul_le_mul (abs_moebius_real_le_one d)
                  (hint_bd.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
                  (abs_nonneg _) zero_le_one
            _ = ((M_w + 2 / η) * C_cmp * (N : ℝ) * L * L ^ (-A')) * ((1 : ℝ) / (d : ℝ)) := by
                field_simp [hNR_pos.ne', hdR_pos.ne']
        · simp; positivity
      _ = ((M_w + 2 / η) * C_cmp * (N : ℝ) * L * L ^ (-A')) *
            ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N), (1 : ℝ) / (d : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((M_w + 2 / η) * C_cmp * (N : ℝ) * L * L ^ (-A')) * ((1 + δ₁) * L) := by
          have hharm : ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N), (1 : ℝ) / (d : ℝ) ≤
              (1 + δ₁) * L :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
              ((harmonic_sum_le_one_add_log hU1).trans h1logU_le)
          exact mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = (M_w + 2 / η) * C_cmp * (1 + δ₁) * (N : ℝ) * (L ^ 2 * L ^ (-A')) := by ring
      _ ≤ (M_w + 2 / η) * C_cmp * (1 + δ₁) * (N : ℝ) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left (hL_absorb 2 (by norm_num)) (by positivity)
  have hpart2 : |Diff2| ≤ M_w * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by
    dsimp only [Diff2]
    calc
      _ ≤ ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
          ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
            (M_w * C_cmp * (N : ℝ) * L ^ (-A')) *
              (((1 : ℝ) / (d : ℝ)) * (ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
        have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hℓ_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
        have hdlN : Nat.Coprime (d * ℓ) N :=
          (Finset.mem_filter.mp hd).2.mul_left (Finset.mem_filter.mp hℓ).2
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_Icc.1
        have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_Icc.1
        unfold roughInd; split_ifs with hdl_rough
        · rw [mul_one, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hdl_le : ((d * ℓ : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * δ₁) :=
            (by exact_mod_cast Nat.mul_le_mul hd_Icc.2 hℓ_Icc.2 : ((d * ℓ : ℕ) : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans
              hU2_le
          have hpt : ∀ t ∈ Set.uIoc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
              ‖(S_Gk cfg N q₁ a₀ z (d * ℓ) η t - (1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) *
                  g2' t‖ ≤
                (C_cmp * ((N : ℝ) / ((d * ℓ : ℕ) : ℝ)) * L ^ (-A')) * (M_w / (N : ℝ)) := by
            intro t ht
            rw [Set.uIoc_of_le hmid_le] at ht
            have hS_bd := hcmpN (d * ℓ) hdl_le hdl_rough hdlN t ⟨ht.1.le, ht.2⟩
            have hg2_bd : |g2' t| ≤ M_w / (N : ℝ) := by
              dsimp only [g2']; rw [abs_div, abs_of_pos hNR_pos]
              exact div_le_div_of_nonneg_right (hMw _) hNR_pos.le
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul hS_bd hg2_bd (abs_nonneg _) (by positivity)
          have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [Real.norm_eq_abs] at hint_bd
          calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * ArithmeticFunction.vonMangoldt ℓ *
                  |∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
                    (S_Gk cfg N q₁ a₀ z (d * ℓ) η t - (1 / ((d * ℓ : ℕ) : ℝ)) * S_Gk cfg N q₁ a₀ z 1 η t) *
                      g2' t|
              ≤ 1 * ArithmeticFunction.vonMangoldt ℓ *
                  (((C_cmp * ((N : ℝ) / ((d * ℓ : ℕ) : ℝ)) * L ^ (-A')) * (M_w / (N : ℝ))) * (N : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (abs_moebius_real_le_one d)
                  ArithmeticFunction.vonMangoldt_nonneg)
                  (hint_bd.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
                  (abs_nonneg _) (mul_nonneg zero_le_one ArithmeticFunction.vonMangoldt_nonneg)
            _ = (M_w * C_cmp * (N : ℝ) * L ^ (-A')) *
                  (((1 : ℝ) / (d : ℝ)) * (ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ))) := by
                rw [Nat.cast_mul]; field_simp [hNR_pos.ne', hdR_pos.ne', hℓR_pos.ne']
        · simp
          exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)))
      _ = (M_w * C_cmp * (N : ℝ) * L ^ (-A')) *
            ((∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N), (1 : ℝ) / (d : ℝ)) *
              (∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
                ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (M_w * C_cmp * (N : ℝ) * L ^ (-A')) * (((1 + δ₁) * L) * ((1 + δ₁) ^ 2 * L ^ 2)) := by
          have h1 : ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N), (1 : ℝ) / (d : ℝ) ≤ (1 + δ₁) * L :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
              ((harmonic_sum_le_one_add_log hU1).trans h1logU_le)
          have h2 : ∑ ℓ ∈ (Finset.Icc 1 U).filter (fun ℓ => Nat.Coprime ℓ N),
                ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) ≤ (1 + δ₁) ^ 2 * L ^ 2 := by
            calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 U, ArithmeticFunction.vonMangoldt ℓ / (ℓ : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
              _ ≤ (1 + Real.log (U : ℝ)) * Real.log (U : ℝ) := sum_vonMangoldt_div_le hU1
              _ ≤ ((1 + δ₁) * L) * ((1 + δ₁) * L) :=
                  mul_le_mul h1logU_le (by nlinarith only [hlogU_le, hL4])
                    (Real.log_nonneg (by exact_mod_cast hU1)) (by positivity)
              _ = (1 + δ₁) ^ 2 * L ^ 2 := by ring
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by positivity))
            (by positivity)
      _ = M_w * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * (L ^ 3 * L ^ (-A')) := by ring
      _ ≤ M_w * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) :=
          mul_le_mul_of_nonneg_left (hL_absorb 3 (by norm_num)) (by positivity)
  have h1d_ge1 : (1 : ℝ) ≤ 1 + δ₁ := by linarith only [hδ₁_pos]
  have h1d13 : 1 + δ₁ ≤ (1 + δ₁) ^ 3 := by
    simpa using pow_le_pow_right₀ h1d_ge1 (by norm_num : 1 ≤ 3)
  calc |Diff1 - Diff2| ≤ |Diff1| + |Diff2| := abs_sub Diff1 Diff2
    _ ≤ (M_w + 2 / η) * C_cmp * (1 + δ₁) * (N : ℝ) * L ^ (-A) +
          M_w * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := add_le_add hpart1 hpart2
    _ ≤ (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) +
          (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by
        have hA1 : (M_w + 2 / η) * C_cmp * (1 + δ₁) * (N : ℝ) * L ^ (-A) ≤
            (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by
          have : 0 ≤ (M_w + 2 / η) * C_cmp * (N : ℝ) * L ^ (-A) := by positivity
          nlinarith only [h1d13, this]
        have hA2 : M_w * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) ≤
            (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by
          have hpos : 0 ≤ C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by positivity
          have hle : M_w ≤ M_w + 2 / η := by linarith [show (0 : ℝ) < 2 / η by positivity]
          nlinarith only [hle, hpos]
        exact add_le_add hA1 hA2
    _ = 2 * (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 * (N : ℝ) * L ^ (-A) := by ring

private lemma typeI_Main_W_sub_Target_bound {k : ℕ} (cfg : WindowConfig k) {N q₁ a₀ z U : ℕ}
    {η M_w C_W A : ℝ} {w : ℝ → ℝ}
    (hN_pos : 0 < N) (hL_pos : 0 < Real.log (N : ℝ)) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    (h1_le_η : ((1 : ℕ) : ℝ) ≤ (η / 4) * (N : ℝ))
    (hMw_nn : 0 ≤ M_w) (hC_W_pos : 0 < C_W)
    (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1)
    (hMw : ∀ x : ℝ, |deriv w x| ≤ M_w)
    (hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t →
      w (t / (N : ℝ)) = 0 ∧ (deriv w (t / (N : ℝ)) / (N : ℝ)) = 0)
    (hGk_le1 : ∀ n : ℕ, (n : ℝ) ≤ (1 - η / 2) * (N : ℝ) → (G_k cfg N (N - n) : ℝ) ≤ 1)
    (hWN : ∀ t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      |W_UVz N z U U t - (sieveV z)⁻¹| ≤ C_W * (Real.log (N : ℝ)) ^ (-A) ∧
      |deriv (W_UVz N z U U) t| ≤ C_W * (Real.log (N : ℝ)) ^ (-A) / t) :
    |Main_W_val cfg N q₁ a₀ z U η w -
        (sieveV z)⁻¹ *
          ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
            w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ)| ≤
      (M_w + 2 / η) * C_W * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  set L : ℝ := Real.log (N : ℝ)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hmid_le : (η / 2) * (N : ℝ) ≤ (1 - η / 2) * (N : ℝ) := by nlinarith only [hη1, hNR_pos]
  have hwN_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => w (x / (N : ℝ))) (deriv w (t / (N : ℝ)) / (N : ℝ)) t := by
    intro t
    have hd1 : HasDerivAt w (deriv w (t / (N : ℝ))) (t / (N : ℝ)) :=
      (hw_diff.differentiable (by simp) _).hasDerivAt
    have hd2 : HasDerivAt (fun x : ℝ => x / (N : ℝ)) (1 / (N : ℝ)) t := (hasDerivAt_id' t).div_const (N : ℝ)
    have hd : HasDerivAt (fun x : ℝ => w (x / (N : ℝ))) (deriv w (t / (N : ℝ)) * (1 / (N : ℝ))) t :=
      hd1.comp t hd2
    exact hd.congr_deriv (by ring)
  have hwN_cont' : Continuous (fun t : ℝ => deriv w (t / (N : ℝ)) / (N : ℝ)) :=
    ((hw_diff.continuous_deriv (by simp)).comp (continuous_id.div_const (N : ℝ))).div_const (N : ℝ)
  have hTarget_int :
      (sieveV z)⁻¹ *
        ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
          w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ) =
      - ∫ t in ((η / 2) * (N : ℝ))..((1 - η / 2) * (N : ℝ)),
          S_Gk cfg N q₁ a₀ z 1 η t * ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (sieveV z)⁻¹) := by
    have hsum_eq : ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
          w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ) =
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m =>
            (η / 2) * (N : ℝ) < ((1 * m : ℕ) : ℝ) ∧ ((1 * m : ℕ) : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧
            (1 * m) ≡ a₀ [MOD q₁]),
          w (((1 * m : ℕ) : ℝ) / (N : ℝ)) * roughInd z m * (G_k cfg N (N - 1 * m) : ℝ) := by
      simp only [one_mul]
      have hsub : (Finset.Icc 1 N).filter (fun m : ℕ =>
            (η / 2) * (N : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (1 - η / 2) * (N : ℝ) ∧ m ≡ a₀ [MOD q₁]) ⊆
          (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
        have hlt : (m : ℝ) < (N : ℝ) := by nlinarith only [hm.2.2.1, hη0, hNR_pos]
        exact ⟨by exact_mod_cast hlt, hm.2.2.2⟩
      exact (Finset.sum_subset hsub fun n hn hnot => by
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        have hout : (n : ℝ) ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ (n : ℝ) := by
          by_contra h; push Not at h
          have hn1 : 1 ≤ n := by
            have : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) h.1
            exact_mod_cast (show 0 < n by exact_mod_cast this)
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn.1.le⟩, h.1, h.2.le, hn.2⟩)
        rw [(hwN_van (n : ℝ) hout).1, zero_mul, zero_mul]).symm
    rw [hsum_eq, sum_S_Gk_mul_eq_neg_integral cfg Nat.one_pos hη0 hη1 h1_le_η
      (fun t _ => hwN_deriv t) hwN_cont'.continuousOn hwN_van, mul_neg,
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hTarget_int]
  unfold Main_W_val
  have hcont_W : ContinuousOn (fun t : ℝ =>
        (deriv w (t / (N : ℝ)) / (N : ℝ)) * W_UVz N z U U t +
          w (t / (N : ℝ)) * deriv (W_UVz N z U U) t)
      (Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ))) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have hW_c : ContinuousAt (W_UVz N z U U) t := (hasDerivAt_W_UVz N z U U ht_pos).continuousAt
    have hdW_c : ContinuousAt (deriv (W_UVz N z U U)) t := by
      have hev : deriv (W_UVz N z U U) =ᶠ[𝓝 t]
          (fun x : ℝ => (∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * roughInd z d / (d : ℝ)) / x) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun x hx => (hasDerivAt_W_UVz N z U U hx).deriv
      exact (continuousAt_const.div continuousAt_id ht_pos.ne').congr hev.symm
    exact ((hwN_cont'.continuousAt.mul hW_c).add
      ((hw_diff.continuous.comp (continuous_id.div_const (N : ℝ))).continuousAt.mul hdW_c)).continuousWithinAt
  have hint1 := S_Gk_mul_intervalIntegrable cfg (q₁ := q₁) (a₀ := a₀) (z := z) hN_pos Nat.one_pos hη0 hη1 hcont_W
  have hint2 : IntervalIntegrable
      (fun t => S_Gk cfg N q₁ a₀ z 1 η t * ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (sieveV z)⁻¹))
      volume ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) :=
    S_Gk_mul_intervalIntegrable cfg hN_pos Nat.one_pos hη0 hη1
      (hwN_cont'.continuousOn.mul continuousOn_const)
  rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, abs_neg, ← intervalIntegral.integral_sub hint1 hint2]
  have hpt : ∀ t ∈ Set.uIoc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)),
      ‖S_Gk cfg N q₁ a₀ z 1 η t *
          ((deriv w (t / (N : ℝ)) / (N : ℝ)) * W_UVz N z U U t +
            w (t / (N : ℝ)) * deriv (W_UVz N z U U) t) -
        S_Gk cfg N q₁ a₀ z 1 η t * ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (sieveV z)⁻¹)‖ ≤
        (M_w + 2 / η) * C_W * L ^ (-A) := by
    intro t ht
    rw [Set.uIoc_of_le hmid_le] at ht
    have ht_Icc : t ∈ Set.Icc ((η / 2) * (N : ℝ)) ((1 - η / 2) * (N : ℝ)) := ⟨ht.1.le, ht.2⟩
    have ⟨hW1, hW2⟩ := hWN t ht_Icc
    have hSGk_bd : |S_Gk cfg N q₁ a₀ z 1 η t| ≤ (N : ℝ) := by
      unfold S_Gk
      let F := (Finset.Icc 1 N).filter (fun k =>
        (η / 2) * (N : ℝ) < ((1 * k : ℕ) : ℝ) ∧ ((1 * k : ℕ) : ℝ) ≤ t ∧ (1 * k) ≡ a₀ [MOD q₁])
      calc |∑ m ∈ F, roughInd z m * (G_k cfg N (N - 1 * m) : ℝ)|
          ≤ ∑ m ∈ F, |roughInd z m * (G_k cfg N (N - 1 * m) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ F, (1 : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hhi : (m : ℝ) ≤ (1 - η / 2) * (N : ℝ) := by
              have := (Finset.mem_filter.mp hm).2.2.1; simpa using this.trans ht_Icc.2
            have hr_le : |roughInd z m| ≤ 1 := by unfold roughInd; split_ifs <;> norm_num
            have hg_le : |(G_k cfg N (N - 1 * m) : ℝ)| ≤ 1 := by
              rw [one_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact hGk_le1 m hhi
            rw [abs_mul]; exact (mul_le_mul hr_le hg_le (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = (F.card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 N).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (N : ℝ) := by simp
    have hfac_eq : S_Gk cfg N q₁ a₀ z 1 η t *
          ((deriv w (t / (N : ℝ)) / (N : ℝ)) * W_UVz N z U U t +
            w (t / (N : ℝ)) * deriv (W_UVz N z U U) t) -
        S_Gk cfg N q₁ a₀ z 1 η t * ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (sieveV z)⁻¹) =
        S_Gk cfg N q₁ a₀ z 1 η t *
          ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (W_UVz N z U U t - (sieveV z)⁻¹) +
            w (t / (N : ℝ)) * deriv (W_UVz N z U U) t) := by ring
    rw [hfac_eq, Real.norm_eq_abs, abs_mul]
    have hinner_bd : |(deriv w (t / (N : ℝ)) / (N : ℝ)) * (W_UVz N z U U t - (sieveV z)⁻¹) +
          w (t / (N : ℝ)) * deriv (W_UVz N z U U) t| ≤
        (M_w + 2 / η) * C_W * L ^ (-A) / (N : ℝ) := by
      have ht1 : |(deriv w (t / (N : ℝ)) / (N : ℝ)) * (W_UVz N z U U t - (sieveV z)⁻¹)| ≤
          M_w * C_W * L ^ (-A) / (N : ℝ) := by
        rw [abs_mul, abs_div, abs_of_pos hNR_pos]
        calc _ ≤ (M_w / (N : ℝ)) * (C_W * L ^ (-A)) :=
              mul_le_mul (div_le_div_of_nonneg_right (hMw _) hNR_pos.le) hW1 (abs_nonneg _)
                (div_nonneg hMw_nn hNR_pos.le)
          _ = M_w * C_W * L ^ (-A) / (N : ℝ) := by ring
      have ht2 : |w (t / (N : ℝ)) * deriv (W_UVz N z U U) t| ≤ (2 / η) * C_W * L ^ (-A) / (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg (hw_range _).1]
        calc _ ≤ 1 * (C_W * L ^ (-A) / t) :=
              mul_le_mul (hw_range _).2 hW2 (abs_nonneg _) zero_le_one
          _ = C_W * L ^ (-A) / t := one_mul _
          _ ≤ C_W * L ^ (-A) / ((η / 2) * (N : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht_Icc.1
          _ = (2 / η) * C_W * L ^ (-A) / (N : ℝ) := by field_simp [hη0.ne', hNR_pos.ne']
      have htri := abs_add_le ((deriv w (t / (N : ℝ)) / (N : ℝ)) * (W_UVz N z U U t - (sieveV z)⁻¹))
        (w (t / (N : ℝ)) * deriv (W_UVz N z U U) t)
      have hcomb : M_w * C_W * L ^ (-A) / (N : ℝ) + (2 / η) * C_W * L ^ (-A) / (N : ℝ) =
          (M_w + 2 / η) * C_W * L ^ (-A) / (N : ℝ) := by ring
      linarith only [htri, ht1, ht2, hcomb]
    calc _ ≤ (N : ℝ) * ((M_w + 2 / η) * C_W * L ^ (-A) / (N : ℝ)) :=
          mul_le_mul hSGk_bd hinner_bd (abs_nonneg _) hNR_pos.le
      _ = (M_w + 2 / η) * C_W * L ^ (-A) := mul_div_cancel₀ _ hNR_pos.ne'
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs] at hint_bd
  have hlen : |(1 - η / 2) * (N : ℝ) - (η / 2) * (N : ℝ)| ≤ (N : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hmid_le)]; nlinarith only [hη0, hNR_pos]
  calc _ ≤ ((M_w + 2 / η) * C_W * L ^ (-A)) * (N : ℝ) :=
        hint_bd.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
    _ = (M_w + 2 / η) * C_W * (N : ℝ) * L ^ (-A) := by ring

/-- **Equation (5.6): Reduction of Vaughan Type I (`T₁ - T₂`) to the `z`-sieved sum**:
Under `QRH σ₀`, for fixed `p : ParamSet`, `cfg : WindowConfig p.k` (`∀ i, cfg.α i ≤ p.β`),
fixed `q₁ ≥ 1`, `η ∈ (0, 1/10]`, smooth compactly supported weight `w` on `[η/2, 1 - η/2]`
with `0 ≤ w ≤ 1`, and ANY `A : ℝ`:
letting `δ₁ = (1 - (1 + σ₀)/2) / 20`, `U_V N = ⌊N^δ₁⌋₊`, `z_N N = ⌊exp((log N)^ζ)⌋₊`:
`|(T1_sum - T2_sum) - (sieveV z)⁻¹ * ∑_{n < N, n ≡ a₀ [MOD q₁]} w(n/N) * roughInd z n * G_k(N - n)|`
`≤ C * N * (log N)^(-A)`. -/
theorem typeI_to_sieved_sum {σ₀ η : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k) (hcfg_α : ∀ i, cfg.α i ≤ (p.β : ℝ))
    {q₁ : ℕ} (hq₁ : 0 < q₁) (hη0 : 0 < η) (hη1 : η ≤ 1 / 10)
    {w : ℝ → ℝ} (hw_diff : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : Function.support w ⊆ Set.Icc (η / 2) (1 - η / 2))
    (hw_range : ∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) (A : ℝ) :
    let δ₁ : ℝ := (1 - (1 + σ₀) / 2) / 20
    let U_V : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ δ₁⌋₊
    let z_N : ℕ → ℕ := fun N => ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊
    ∃ C > 0, ∀ᶠ N : ℕ in atTop, ∀ a₀ : ℕ, AdmissibleResidue N q₁ a₀ →
      |(T1_sum cfg N q₁ a₀ (z_N N) (U_V N) w - T2_sum cfg N q₁ a₀ (z_N N) (U_V N) (U_V N) w) -
        (sieveV (z_N N))⁻¹ *
          ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
            w ((n : ℝ) / (N : ℝ)) * roughInd (z_N N) n * (G_k cfg N (N - n) : ℝ)| ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  intro δ₁ U_V z_N
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith [hQRH.2.1]
  have hδ₁_le1 : δ₁ ≤ 1 := by dsimp [δ₁]; linarith [hQRH.1]
  have hζ_pos : (0 : ℝ) < (p.ζ : ℝ) :=
    lt_trans (by exact_mod_cast p.β_pos : (0 : ℝ) < (p.β : ℝ))
      (by exact_mod_cast p.hβ_lt_ζ : (p.β : ℝ) < (p.ζ : ℝ))
  have hζ_lt1 : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  have hη_lt : η / 2 < 1 - η / 2 := by linarith
  obtain ⟨M_w, hMw_nn, hMw⟩ := smooth_weight_deriv_bounded hη_lt hw_diff hw_supp
  set A' : ℝ := max A 0 + 10
  obtain ⟨C_cmp, hC_cmp_pos, hcmp⟩ := typeI_comparison_lemma hQRH p cfg hcfg_α hq₁ hη0 hη1 A'
  obtain ⟨C_W, hC_W_pos, hW_bd⟩ := W_UVz_asymp_and_deriv hQRH hζ_pos hζ_lt1 hδ₁_pos hη0 hη1 A
  obtain ⟨_, _, hscales⟩ := eventually_window_scales_TypeI p cfg hcfg_α hq₁ hη0 hδ₁_pos
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU_top : Tendsto (fun N : ℕ => (N : ℝ) ^ δ₁) atTop atTop :=
    (tendsto_rpow_atTop hδ₁_pos).comp tendsto_natCast_atTop_atTop
  have hdec_z : ∀ᶠ N : ℕ in atTop,
      Real.exp (-(Real.log (N : ℝ)) ^ (p.ζ : ℝ)) ≤ (Real.log (N : ℝ)) ^ (-A') := by
    simpa using eventually_exp_neg_rpow_le_log_rpow zero_lt_one hζ_pos A'
  have hU2_small : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * δ₁) ≤ (η / 4) * (N : ℝ) := by
    have hrem : 0 < 1 - 2 * δ₁ := by dsimp [δ₁]; linarith [hQRH.1]
    have htop := (tendsto_rpow_atTop hrem).comp tendsto_natCast_atTop_atTop
    filter_upwards [htop.eventually (eventually_gt_atTop (4 / η)), eventually_gt_atTop (1 : ℕ)] with N hgt hN1
    dsimp only [Function.comp_def] at hgt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1 : (4 / η) * (N : ℝ) ^ (2 * δ₁) ≤ (N : ℝ) := by
      calc (4 / η) * (N : ℝ) ^ (2 * δ₁)
          ≤ (N : ℝ) ^ (1 - 2 * δ₁) * (N : ℝ) ^ (2 * δ₁) :=
            mul_le_mul_of_nonneg_right hgt.le (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η / 4)
    have hsimp : (η / 4) * ((4 / η) * (N : ℝ) ^ (2 * δ₁)) = (N : ℝ) ^ (2 * δ₁) := by
      field_simp [hη0.ne']
    linarith only [h2, hsimp]
  set C : ℝ := 16 * (M_w + 2 / η + 1) * (C_cmp + C_W + 4) * (1 + δ₁) ^ 3 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hcmp, hW_bd, hscales, hdec_z, hU2_small,
      hlog_top.eventually (eventually_gt_atTop 4),
      hU_top.eventually (eventually_gt_atTop 4), eventually_gt_atTop (4 : ℕ)]
    with N hcmpN hWN hsc hdz hU2 hL4 hU4 hN4
  obtain ⟨hsep, _, _, _, _, _, _, hss_lt, _, hz_ge3⟩ := hsc
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := z_N N
  have hz3 : 3 ≤ z := hz_ge3
  set U : ℕ := U_V N
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL_pos : 0 < L := by linarith only [hL4]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL4]
  have hU1 : 1 ≤ U := Nat.le_floor (by norm_num; linarith only [hU4])
  have hUR_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
  have hU_le : (U : ℝ) ≤ (N : ℝ) ^ δ₁ := Nat.floor_le (by positivity)
  have hU2_le : ((U * U : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 * δ₁) := by
    rw [Nat.cast_mul]
    calc (U : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ δ₁ * (N : ℝ) ^ δ₁ :=
          mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (2 * δ₁) := by rw [← Real.rpow_add hNR_pos]; congr 1; ring
  have hlogU_le : Real.log (U : ℝ) ≤ δ₁ * L := by
    calc Real.log (U : ℝ) ≤ Real.log ((N : ℝ) ^ δ₁) := Real.log_le_log hUR_pos hU_le
      _ = δ₁ * L := Real.log_rpow hNR_pos _
  have hinv_z : (1 : ℝ) / (z : ℝ) ≤ 2 * L ^ (-A') := by
    have hz_ge_half : Real.exp (L ^ (p.ζ : ℝ)) / 2 ≤ (z : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Real.exp (L ^ (p.ζ : ℝ)))
      have hzR : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      linarith only [h1, hzR]
    calc (1 : ℝ) / (z : ℝ) ≤ (1 : ℝ) / (Real.exp (L ^ (p.ζ : ℝ)) / 2) :=
          one_div_le_one_div_of_le (by positivity) hz_ge_half
      _ = 2 * Real.exp (-(L ^ (p.ζ : ℝ))) := by rw [Real.exp_neg]; field_simp
      _ ≤ 2 * L ^ (-A') := mul_le_mul_of_nonneg_left hdz (by norm_num)
  have hL_absorb : ∀ j : ℕ, j ≤ 6 → L ^ j * L ^ (-A') ≤ L ^ (-A) := by
    intro j hj
    rw [← Real.rpow_natCast L j, ← Real.rpow_add hL_pos]
    refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
    have hjR : (j : ℝ) ≤ 6 := by exact_mod_cast hj
    dsimp [A']; linarith only [hjR, le_max_left A 0]
  have hGk_le1 : ∀ n : ℕ, (n : ℝ) ≤ (1 - η / 2) * (N : ℝ) → (G_k cfg N (N - n) : ℝ) ≤ 1 := by
    intro n hn
    have hscale_v : ∀ i : Fin p.k,
        Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N < ((N - n : ℕ) : ℝ) := by
      intro i
      have hci_le : Real.exp (cfg.c i * cfg.lam N i) ≤ cfg.activeScaleUpper N := by
        unfold WindowConfig.activeScaleUpper
        have h1 : Real.exp (cfg.c i * cfg.lam N i) =
            Real.exp (cfg.c i * cfg.lam N i) * ∏ j ∈ Finset.univ.erase i, (1 : ℝ) := by simp
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        conv_lhs => rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, Real.exp (cfg.c j * cfg.lam N j) := by
          rw [← Real.exp_sum]; exact Real.one_le_exp (Finset.sum_nonneg fun j _ =>
            mul_nonneg (by linarith [cfg.hc j]) (hsep.1 j).le)
        simpa using hprod_ge
      have hn_lt : n < N := by
        have : (n : ℝ) < (N : ℝ) := by nlinarith only [hn, hη0, hNR_pos]
        exact_mod_cast this
      have hsub : ((N - n : ℕ) : ℝ) ≥ (η / 2) * (N : ℝ) := by
        rw [Nat.cast_sub hn_lt.le]; linarith only [hn]
      have hscale_nn : 0 ≤ cfg.activeScaleUpper N := by
        unfold WindowConfig.activeScaleUpper; exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      calc Real.exp (cfg.c i * cfg.lam N i) * cfg.activeScaleUpper N
          ≤ (cfg.activeScaleUpper N) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hci_le hscale_nn
        _ < (η / 16) * (N : ℝ) := hss_lt
        _ < ((N - n : ℕ) : ℝ) := by nlinarith only [hsub, hη0, hNR_pos]
    rw [G_k_eq_indicator hsep hscale_v]
    split_ifs <;> norm_num
  have hwN_van : ∀ t : ℝ, t ≤ (η / 2) * (N : ℝ) ∨ (1 - η / 2) * (N : ℝ) ≤ t →
      w (t / (N : ℝ)) = 0 ∧ (deriv w (t / (N : ℝ)) / (N : ℝ)) = 0 := by
    intro t ht
    have ht' : t / (N : ℝ) ≤ η / 2 ∨ 1 - η / 2 ≤ t / (N : ℝ) := by
      rcases ht with h | h
      · exact Or.inl ((div_le_iff₀ hNR_pos).mpr h)
      · exact Or.inr ((le_div_iff₀ hNR_pos).mpr h)
    have hv := smooth_weight_vanish_outside hη_lt hw_diff hw_supp (t / (N : ℝ)) ht'
    exact ⟨hv.1, by rw [hv.2, zero_div]⟩
  have h1_le_η : ((1 : ℕ) : ℝ) ≤ (η / 4) * (N : ℝ) :=
    ((by exact_mod_cast Nat.mul_pos hU1 hU1 : ((1 : ℕ) : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hU2_le).trans hU2
  intro a₀ hadm
  obtain ⟨hT1_strip, hT2_strip⟩ := T1_T2_strip_bounds cfg (q₁ := q₁) (a₀ := a₀)
    hN4 hL4 hU1 hz3 hη0 hδ₁_pos hδ₁_le1 hlogU_le hinv_z hL_absorb hGk_le1 hw_range
    (fun t ht => (hwN_van t ht).1)
  have hcmp_err := typeI_cop_sub_Main_W_bound cfg (q₁ := q₁) (a₀ := a₀)
    hN_pos hL4 hU1 hη0 hη1 hδ₁_pos hMw_nn hC_cmp_pos hw_diff hw_range hMw hwN_van
    hU2_le hU2 hlogU_le hL_absorb (fun q hq1 hq2 hq3 t ht => hcmpN a₀ q hadm hq1 hq2 hq3 t ht)
  have hW_err := typeI_Main_W_sub_Target_bound cfg (q₁ := q₁) (a₀ := a₀)
    hN_pos hL_pos hη0 hη1 h1_le_η hMw_nn hC_W_pos hw_diff hw_range hMw hwN_van hGk_le1 hWN
  set Target : ℝ := (sieveV z)⁻¹ *
      ∑ n ∈ (Finset.range N).filter (fun n => n ≡ a₀ [MOD q₁]),
        w ((n : ℝ) / (N : ℝ)) * roughInd z n * (G_k cfg N (N - n) : ℝ)
  set T1c : ℝ := T1_cop_sum cfg N q₁ a₀ z U η w
  set T2c : ℝ := T2_cop_sum cfg N q₁ a₀ z U η w
  set MW : ℝ := Main_W_val cfg N q₁ a₀ z U η w
  have htotal : (T1_sum cfg N q₁ a₀ z U w - T2_sum cfg N q₁ a₀ z U U w) - Target =
      (T1_sum cfg N q₁ a₀ z U w - T1c) - (T2_sum cfg N q₁ a₀ z U U w - T2c) +
      ((T1c - T2c) - MW) + (MW - Target) := by ring
  change |(T1_sum cfg N q₁ a₀ z U w - T2_sum cfg N q₁ a₀ z U U w) - Target| ≤ _
  rw [htotal]
  have htri : |((T1_sum cfg N q₁ a₀ z U w - T1c) - (T2_sum cfg N q₁ a₀ z U U w - T2c)) +
        ((T1c - T2c) - MW) + (MW - Target)| ≤
      |T1_sum cfg N q₁ a₀ z U w - T1c| + |T2_sum cfg N q₁ a₀ z U U w - T2c| +
        |(T1c - T2c) - MW| + |MW - Target| := by
    have h1 := abs_add_le ((T1_sum cfg N q₁ a₀ z U w - T1c) - (T2_sum cfg N q₁ a₀ z U U w - T2c) +
      ((T1c - T2c) - MW)) (MW - Target)
    have h2 := abs_add_le ((T1_sum cfg N q₁ a₀ z U w - T1c) - (T2_sum cfg N q₁ a₀ z U U w - T2c))
      ((T1c - T2c) - MW)
    have h3 := abs_sub (T1_sum cfg N q₁ a₀ z U w - T1c) (T2_sum cfg N q₁ a₀ z U U w - T2c)
    linarith only [h1, h2, h3]
  have h1d_ge1 : (1 : ℝ) ≤ 1 + δ₁ := by linarith only [hδ₁_pos]
  have h1d13 : 1 + δ₁ ≤ (1 + δ₁) ^ 3 := by
    simpa using pow_le_pow_right₀ h1d_ge1 (by norm_num : 1 ≤ 3)
  have h1d03 : (1 : ℝ) ≤ (1 + δ₁) ^ 3 := one_le_pow₀ h1d_ge1
  have hM_ge1 : (1 : ℝ) ≤ M_w + 2 / η + 1 := by linarith [show (0 : ℝ) < 2 / η by positivity, hMw_nn]
  have hcoef_le : 4 * (1 + δ₁) + 8 * (1 + δ₁) ^ 3 +
        2 * (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 + (M_w + 2 / η) * C_W ≤ C := by
    have hA : 4 * (1 + δ₁) + 8 * (1 + δ₁) ^ 3 ≤ 12 * (1 + δ₁) ^ 3 := by linarith only [h1d13]
    have hB : 12 * (1 + δ₁) ^ 3 ≤ 12 * (M_w + 2 / η + 1) * (1 + δ₁) ^ 3 := by
      have : (0 : ℝ) ≤ 12 * (1 + δ₁) ^ 3 := by positivity
      nlinarith only [hM_ge1, this]
    have hD : 2 * (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 + (M_w + 2 / η) * C_W ≤
        2 * (M_w + 2 / η + 1) * (C_cmp + C_W) * (1 + δ₁) ^ 3 := by
      have hmw : M_w + 2 / η ≤ M_w + 2 / η + 1 := by linarith
      have hCW : (M_w + 2 / η) * C_W ≤ 2 * (M_w + 2 / η + 1) * C_W * (1 + δ₁) ^ 3 := by
        have h1 : (M_w + 2 / η) * C_W ≤ (M_w + 2 / η + 1) * C_W :=
          mul_le_mul_of_nonneg_right hmw hC_W_pos.le
        have h2 : (M_w + 2 / η + 1) * C_W ≤ 2 * (M_w + 2 / η + 1) * C_W * (1 + δ₁) ^ 3 := by
          have : 0 ≤ (M_w + 2 / η + 1) * C_W := by positivity
          nlinarith only [h1d03, this]
        linarith only [h1, h2]
      have hCcmp : 2 * (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 ≤
          2 * (M_w + 2 / η + 1) * C_cmp * (1 + δ₁) ^ 3 := by
        have : 0 ≤ 2 * C_cmp * (1 + δ₁) ^ 3 := by positivity
        nlinarith only [hmw, this]
      linarith only [hCW, hCcmp]
    have hE : 12 * (M_w + 2 / η + 1) * (1 + δ₁) ^ 3 +
          2 * (M_w + 2 / η + 1) * (C_cmp + C_W) * (1 + δ₁) ^ 3 ≤ C := by
      have : 0 ≤ (M_w + 2 / η + 1) * (1 + δ₁) ^ 3 := by positivity
      have h4 : 12 + 2 * (C_cmp + C_W) ≤ 16 * (C_cmp + C_W + 4) := by linarith only [hC_cmp_pos, hC_W_pos]
      dsimp [C]
      nlinarith only [this, h4]
    linarith only [hA, hB, hD, hE]
  calc _ ≤ (4 * (1 + δ₁) + 8 * (1 + δ₁) ^ 3 +
          2 * (M_w + 2 / η) * C_cmp * (1 + δ₁) ^ 3 + (M_w + 2 / η) * C_W) * ((N : ℝ) * L ^ (-A)) := by
        linarith only [htri, hT1_strip, hT2_strip, hcmp_err, hW_err]
    _ ≤ C * ((N : ℝ) * L ^ (-A)) := mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    _ = C * (N : ℝ) * L ^ (-A) := by ring

end TypeIComparison

end GoldbachE9
