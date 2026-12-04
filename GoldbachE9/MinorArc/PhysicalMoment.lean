import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Analysis.Sieve
import GoldbachE9.MinorArc.OpenEndpointMobius
import Mathlib.NumberTheory.Chebyshev

/-!
# Complete Minor-Arc Per-Box Engine (`final-paper.md` §§2–3)

This module assembles the complete, unconditional, zero-sorry, zero-oracle Minor Arc Per-Box
Engine (`final-paper.md` Proposition 3.3, Lemma 3.2(3) Eq. `(3.3)`, and Lemma 4.10), importing
`GoldbachE9.MinorArc.ModelStepNorm` and `GoldbachE9.MinorArc.OpenEndpointMobius`.
-/

set_option Elab.async false

open scoped BigOperators Classical ArithmeticFunction ArithmeticFunction.Moebius ENNReal FourierTransform
open Finset Filter Topology MeasureTheory

namespace GoldbachE9

/-! ## Section 1: `Q_Y_min_coprime`, Exact Rough-Support Equality, `Q_Y_min_abs` & Unconditional Mertens -/

section RoughSupportAndMertens

/-- Coprime-pair minor-arc bilinear form `Q_Y^{min, coprime}` matching
`Analysis/MajorArc.lean`'s `Q_Y_maj_coprime` term-for-term (`H_maj + H_min = δ_{t̃ = b - a}`).
The normalization factor `(((∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) : ℝ) : ℂ)⁻¹ ^ 2)`
is definitionally equal to `((V_active cfg N : ℂ)⁻¹ ^ 2)`. -/
noncomputable def Q_Y_min_coprime {k : ℕ} (cfg : WindowConfig k) (N _z M M' N₀ N₀' : ℕ)
    (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (η_Y : ℕ → ℝ) (α₁ α₂ β₁ β₂ : ℕ → ℂ) : ℂ :=
  (((∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) : ℝ) : ℂ)⁻¹ ^ 2) *
    ∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y),
    ∑ b ∈ ((cfg.activeProducts N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y)).filter
        (fun b => Nat.Coprime a b),
    ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
    ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
    ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
    ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
      if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
        (η_Y a : ℂ) * (η_Y b : ℂ) *
          α₁ m * starRingEnd ℂ (α₂ r) * β₁ n * starRingEnd ℂ (β₂ s) *
          H_min L_val A₀ Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
      else 0

/-- Every active product `a = ∏ i, a_vec i` with `a_vec i ∈ P i` (all primes `≤ z`) is `z`-smooth. -/
lemma active_tuple_prod_isSmooth {k z : ℕ} (P : Fin k → Finset ℕ)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime) (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    {a_vec : Fin k → ℕ} (ha : a_vec ∈ Fintype.piFinset P) :
    isSmooth z (∏ i : Fin k, a_vec i) := by
  have ha' : ∀ i, a_vec i ∈ P i := Fintype.mem_piFinset.mp ha
  refine ⟨Finset.prod_pos fun i _ => (hP_prime i (a_vec i) (ha' i)).pos, fun p hp hdvd => ?_⟩
  obtain ⟨i, _, hidvd⟩ := (hp.prime.dvd_finsetProd_iff a_vec).mp hdvd
  have hpi : p = a_vec i := (Nat.prime_dvd_prime_iff_eq hp (hP_prime i (a_vec i) (ha' i))).mp hidvd
  exact hpi ▸ hP_le_z i (a_vec i) (ha' i)

lemma active_tuple_prod_ge_two {k : ℕ} (hk : 1 ≤ k) (P : Fin k → Finset ℕ)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {a_vec : Fin k → ℕ} (ha : a_vec ∈ Fintype.piFinset P) :
    2 ≤ ∏ i : Fin k, a_vec i := by
  have ha' : ∀ i, a_vec i ∈ P i := Fintype.mem_piFinset.mp ha
  let i₀ : Fin k := ⟨0, hk⟩
  have h2 : 2 ≤ a_vec i₀ := (hP_prime i₀ (a_vec i₀) (ha' i₀)).two_le
  have hpos_rest : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, a_vec i :=
    Finset.prod_pos fun i _ => (hP_prime i (a_vec i) (ha' i)).pos
  have hsplit : ∏ i : Fin k, a_vec i = a_vec i₀ * ∏ i ∈ Finset.univ.erase i₀, a_vec i :=
    (Finset.mul_prod_erase Finset.univ a_vec (Finset.mem_univ i₀)).symm
  rw [hsplit]
  nlinarith

/-- **Exact Rough-Support Coprime Equality (`Q_Y_min_coprime` = `Q_Y_min_restricted`)**:
whenever `cfg.WindowsSeparated N`, `1 ≤ k`, every active window prime is `≤ z`, `η_Y` is supported
on `[Y, 4 Y]`, and `α₁, α₂, β₁, β₂` vanish off `z`-rough integers, `Q_Y_min_coprime` equals
`TransferOperator.Q_Y_min_restricted` EXACTLY. -/
theorem Q_Y_min_coprime_eq_restricted {k : ℕ} (hk : 1 ≤ k) (cfg : WindowConfig k)
    (N z M M' N₀ N₀' : ℕ) (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (η_Y : ℕ → ℝ)
    (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (hsep : cfg.WindowsSeparated N)
    (hz : ∀ i : Fin k, ∀ p ∈ cfg.primeWindow N i, p ≤ z)
    (hη_supp : ∀ a : ℕ, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (hα₁ : ∀ m, roughInd z m = 0 → α₁ m = 0)
    (hα₂ : ∀ r, roughInd z r = 0 → α₂ r = 0)
    (hβ₁ : ∀ n, roughInd z n = 0 → β₁ n = 0)
    (hβ₂ : ∀ s, roughInd z s = 0 → β₂ s = 0) :
    let P : Fin k → Finset ℕ := fun i => cfg.primeWindow N i
    let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    let I_M : Finset ℕ := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N ∧ isRough z m)
    let I_N₀ : Finset ℕ := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N ∧ isRough z n)
    Q_Y_min_coprime cfg N z M M' N₀ N₀' L_val A₀ Y ψ₁ η_Y α₁ α₂ β₁ β₂ =
      Q_Y_min_restricted N P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ := by
  intro P V_i I_M I_N₀
  have hP_prime : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp =>
    ((WindowConfig.mem_primeWindow_iff cfg N i).mp hp).1
  have hpref :
      (((∏ i : Fin k, ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) : ℝ) : ℂ)⁻¹ ^ 2) =
        ((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) := by
    change (((∏ i : Fin k, V_i i : ℝ) : ℂ)⁻¹ ^ 2) = _
    push_cast
    rw [one_div, inv_pow]
  have hinj : Set.InjOn (fun r : Fin k → ℕ => ∏ i : Fin k, r i)
      (Fintype.piFinset P : Set (Fin k → ℕ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    exact WindowConfig.activeProducts_unique_factorization hsep
      (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr₁))
      (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hr₂)) heq
  have hα₁' : ∀ m, ¬ isRough z m → α₁ m = 0 := fun m hm => hα₁ m (by simp [roughInd, hm])
  have hα₂' : ∀ r, ¬ isRough z r → α₂ r = 0 := fun r hr => hα₂ r (by simp [roughInd, hr])
  have hβ₁' : ∀ n, ¬ isRough z n → β₁ n = 0 := fun n hn => hβ₁ n (by simp [roughInd, hn])
  have hβ₂' : ∀ s, ¬ isRough z s → β₂ s = 0 := fun s hs => hβ₂ s (by simp [roughInd, hs])
  have hfilt_M : ∀ (f : ℕ → ℂ), (∀ m, ¬ isRough z m → f m = 0) →
      ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N), f m =
        ∑ m ∈ I_M, f m := by
    intro f hf
    have hEq : I_M = ((Finset.Ioc M M').filter (fun m => Nat.Coprime m N)).filter (isRough z) := by
      ext m; simp only [I_M, Finset.mem_filter]; tauto
    conv_rhs => rw [hEq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : isRough z m
    · simp [hm]
    · simp [hm, hf m hm]
  have hfilt_N : ∀ (f : ℕ → ℂ), (∀ n, ¬ isRough z n → f n = 0) →
      ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N), f n =
        ∑ n ∈ I_N₀, f n := by
    intro f hf
    have hEq : I_N₀ = ((Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)).filter (isRough z) := by
      ext n; simp only [I_N₀, Finset.mem_filter]; tauto
    conv_rhs => rw [hEq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : isRough z n
    · simp [hn]
    · simp [hn, hf n hn]
  unfold Q_Y_min_coprime Q_Y_min_restricted
  rw [hpref]
  congr 1
  have hA_eq : cfg.activeProducts N = (Fintype.piFinset P).image (fun r => ∏ i : Fin k, r i) := rfl
  rw [Finset.sum_filter, hA_eq, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun a_vec ha_vec => ?_
  set a : ℕ := ∏ i : Fin k, a_vec i
  have ha_smooth : isSmooth z a := active_tuple_prod_isSmooth P hP_prime hz ha_vec
  have ha_ge2 : 2 ≤ a := active_tuple_prod_ge_two hk P hP_prime ha_vec
  by_cases haY : Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y
  · simp only [haY, and_self, ↓reduceIte]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun b_vec hb_vec => ?_
    set b : ℕ := ∏ i : Fin k, b_vec i
    have hb_smooth : isSmooth z b := active_tuple_prod_isSmooth P hP_prime hz hb_vec
    by_cases hcop : Nat.Coprime a b
    · simp only [eq_true hcop, ↓reduceIte]
      by_cases hbY : Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y
      · simp only [hbY, and_self, ↓reduceIte]
        rw [hfilt_M _ (fun m hm => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
          Finset.sum_eq_zero fun s _ => by split_ifs <;> simp [hα₁' m hm])]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_rough : isRough z m := (Finset.mem_filter.mp hm).2.2
        rw [hfilt_M _ (fun r hr => Finset.sum_eq_zero fun n _ =>
          Finset.sum_eq_zero fun s _ => by split_ifs <;> simp [hα₂' r hr])]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hfilt_N _ (fun n hn => Finset.sum_eq_zero fun s _ => by
          split_ifs <;> simp [hβ₁' n hn])]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn_rough : isRough z n := (Finset.mem_filter.mp hn).2.2
        rw [hfilt_N _ (fun s hs => by split_ifs <;> simp [hβ₂' s hs])]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_rough : isRough z s := (Finset.mem_filter.mp hs).2.2
        have hcop_bs : Nat.Coprime b s := isSmooth_coprime_isRough hb_smooth hs_rough
        have hcop_an : Nat.Coprime a n := isSmooth_coprime_isRough ha_smooth hn_rough
        have hcop_am : Nat.Coprime a m := isSmooth_coprime_isRough ha_smooth hm_rough
        have ht_ne : (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) ≠ 0 := by
          intro ht0
          have hnat : b * m * n = a * r * s := by
            have hZ : (b : ℤ) * (m : ℤ) * (n : ℤ) = (a : ℤ) * (r : ℤ) * (s : ℤ) := sub_eq_zero.mp ht0
            exact_mod_cast hZ
          have ha_dvd : a ∣ b * m * n := ⟨r * s, by linarith⟩
          have hcop_abmn : Nat.Coprime a (b * m * n) := (hcop.mul_right hcop_am).mul_right hcop_an
          have ha1 : a = 1 := Nat.eq_one_of_dvd_one (hcop_abmn.dvd_of_dvd_mul_right (by simpa using ha_dvd))
          omega
        simp only [eq_true hcop_bs, eq_true hcop_an, eq_true ht_ne, true_and, and_true]
        split_ifs
        · push_cast; ring
        · rfl
      · simp only [hbY, ↓reduceIte]
        have hηb : η_Y b = 0 := by
          by_contra hne
          exact hbY (hη_supp b hne)
        symm
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        split_ifs <;> simp [hηb]
    · simp [hcop]
  · simp only [haY, ↓reduceIte]
    have hηa : η_Y a = 0 := by
      by_contra hne
      exact haY (hη_supp a hne)
    symm
    refine Finset.sum_eq_zero fun b_vec _ => ?_
    split_ifs
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      split_ifs <;> simp [hηa]
    · rfl

/-- Elementary divisor-squared sum over `[1, 4 * X]` via `BilinearSplit.sum_tau_sq_ap_le`
with `a = 1, Y = 1, h = 4 * X + 1`. -/
lemma sum_tau_sq_Icc_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ v ∈ Finset.Icc 1 (4 * X), ((v.divisors.card : ℝ) ^ 2) ≤
      256 * (X : ℝ) * (Real.log (4 * (X : ℝ))) ^ 3 := by
  have hbase := sum_tau_sq_ap_le (h := 4 * X + 1) (a := 1) (X := X) (Y := 1)
    hX zero_lt_one (by norm_num; exact_mod_cast (show 1 ≤ 4 * X by omega))
    Nat.one_pos (by norm_num) (Nat.coprime_one_left _)
  have hbij :
      ∑ v ∈ Finset.Icc 1 (4 * X), ((v.divisors.card : ℝ) ^ 2) =
      ∑ u ∈ (Finset.Icc 1 (4 * X + 1)).filter (fun u => 1 * u < 4 * X + 1 ∧ 4 * X + 1 - 1 * u ≤ 4 * X),
        (((4 * X + 1 - 1 * u).divisors.card : ℝ) ^ 2) := by
    refine Finset.sum_nbij' (fun v => 4 * X + 1 - v) (fun u => 4 * X + 1 - u) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_Icc] at hv
      simp only [Finset.mem_filter, Finset.mem_Icc, one_mul]
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc, one_mul] at hu ⊢
      omega
    · intro v hv; rw [Finset.mem_Icc] at hv; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_Icc, one_mul] at hu; omega
    · intro v hv
      rcases Finset.mem_Icc.mp hv with ⟨hv1, hv2⟩
      simp only [one_mul]
      have hsub : 4 * X + 1 - (4 * X + 1 - v) = v := by omega
      rw [hsub]
  rw [hbij]
  simpa using hbase

/-- Helper: divisor-squared sum over an arbitrary AP `v ∈ [1, 4 * X], v ≡ h [MOD a]`
via `BilinearSplit.sum_tau_sq_ap_le` with lifted shift `h' = h + a * (4 * X + 1)`. -/
lemma sum_tau_sq_Icc_mod_le {h a X : ℕ} {Y : ℝ}
    (hX : 1 ≤ X) (hY : 0 < Y) (hY4 : Y ^ 4 ≤ 4 * (X : ℝ))
    (ha_pos : 0 < a) (ha_ge : Y ≤ (a : ℝ)) (hcop : Nat.Coprime a h) :
    ∑ v ∈ (Finset.Icc 1 (4 * X)).filter (fun v : ℕ => (a : ℤ) ∣ ((v : ℤ) - (h : ℤ))),
        ((v.divisors.card : ℝ) ^ 2) ≤
      256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 := by
  let h' : ℕ := h + a * (4 * X + 1)
  have hcop' : Nat.Coprime a h' := by
    dsimp only [h']
    rw [mul_comm a (4 * X + 1), Nat.coprime_add_mul_right_right]
    exact hcop
  have hbase := sum_tau_sq_ap_le (h := h') (a := a) (X := X) (Y := Y)
    hX hY hY4 ha_pos ha_ge hcop'
  let S : Finset ℕ := (Finset.Icc 1 (4 * X)).filter (fun v : ℕ => (a : ℤ) ∣ ((v : ℤ) - (h : ℤ)))
  let U : Finset ℕ := (Finset.Icc 1 h').filter (fun u => a * u < h' ∧ h' - a * u ≤ 4 * X)
  have hsub : ∑ v ∈ S, ((v.divisors.card : ℝ) ^ 2) ≤ ∑ u ∈ U, (((h' - a * u).divisors.card : ℝ) ^ 2) := by
    have hmap : ∀ v ∈ S, ∃ u ∈ U, h' - a * u = v := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvIcc, hdvd⟩
      rcases Finset.mem_Icc.mp hvIcc with ⟨hv1, hv4X⟩
      obtain ⟨q, hq⟩ := hdvd
      have hq_le : q ≤ (4 * X : ℤ) := by
        have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
        have h1 : (a : ℤ) * q ≤ (4 * X : ℤ) := by omega
        nlinarith
      let u : ℕ := (4 * X + 1 - q).toNat
      have hu_cast : (u : ℤ) = 4 * X + 1 - q := Int.toNat_of_nonneg (by omega)
      have hau : a * u + v = h' := by
        have hZ : (a : ℤ) * (u : ℤ) + (v : ℤ) = (h' : ℤ) := by
          rw [hu_cast]
          dsimp only [h']; push_cast; linarith
        exact_mod_cast hZ
      have hu1 : 1 ≤ u := by omega
      have huh' : u ≤ h' := by
        have : 1 * u ≤ a * u := Nat.mul_le_mul_right u ha_pos
        omega
      refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, huh'⟩, by omega, by omega⟩, by omega⟩
    let f : ℕ → ℕ := fun v => (h' - v) / a
    have hf_mem : ∀ v ∈ S, f v ∈ U ∧ h' - a * f v = v := by
      intro v hv
      obtain ⟨u, huU, huv⟩ := hmap v hv
      have hu_eq : f v = u := by
        dsimp only [f]
        have hsub_eq : h' - v = a * u := by
          have := (Finset.mem_filter.mp huU).2.1
          omega
        rw [hsub_eq, Nat.mul_div_cancel_left u ha_pos]
      rw [hu_eq]
      exact ⟨huU, huv⟩
    have hinj : Set.InjOn f (S : Set ℕ) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (hf_mem v₁ (Finset.mem_coe.mp hv₁)).2
      have h2 := (hf_mem v₂ (Finset.mem_coe.mp hv₂)).2
      rw [← h1, ← h2, heq]
    calc ∑ v ∈ S, ((v.divisors.card : ℝ) ^ 2)
        = ∑ v ∈ S, (((h' - a * f v).divisors.card : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun v hv => by rw [(hf_mem v hv).2]
      _ = ∑ u ∈ S.image f, (((h' - a * u).divisors.card : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun u => (((h' - a * u).divisors.card : ℝ) ^ 2)) hinj).symm
      _ ≤ ∑ u ∈ U, (((h' - a * u).divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun u hu => by
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
              exact (hf_mem v hv).1)
            (fun _ _ _ => sq_nonneg _)
  exact le_trans hsub hbase

/-- Fixed coprime pair `(a, b)` raw count via `sum_tau_sq_Icc_mod_le`. -/
private lemma raw_pair_count_le {h a b X2 : ℕ} {Y : ℝ} (I_M I_N₀ : Finset ℕ)
    (hX2_ge1 : 1 ≤ X2) (hY_pos : 0 < Y) (hY4_X2 : Y ^ 4 ≤ 4 * (X2 : ℝ))
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_ge : Y ≤ (a : ℝ)) (hb_ge : Y ≤ (b : ℝ))
    (ha_cop_h : Nat.Coprime a h) (hb_cop_h : Nat.Coprime b h) (hcop_ab : Nat.Coprime a b)
    (hmn_Icc : ∀ m ∈ I_M, ∀ n ∈ I_N₀, m * n ∈ Finset.Icc 1 (4 * X2))
    (hpair_le_tau : ∀ v : ℕ, 1 ≤ v →
      (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ)) :
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
      if (b : ℤ) * m * n - (a : ℤ) * r * s = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) ≤
      256 * ((X2 : ℝ) / Y) * (Real.log (4 * (X2 : ℝ))) ^ 3 := by
  let f_cnt : ℕ → ℝ := fun v => (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card : ℝ)
  have h4fold :
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
        if (b : ℤ) * m * n - (a : ℤ) * r * s = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) =
      ∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
        if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then
          f_cnt v * f_cnt w
        else 0 := by
    have hrearr :
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
          if (b : ℤ) * m * n - (a : ℤ) * r * s = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) =
        ∑ mn ∈ I_M ×ˢ I_N₀, ∑ rs ∈ I_M ×ˢ I_N₀,
          if (b : ℤ) * (((mn.1 * mn.2 : ℕ) : ℤ) - (h : ℤ)) =
             (a : ℤ) * (((rs.1 * rs.2 : ℕ) : ℤ) - (h : ℤ)) then (1 : ℝ) else 0 := by
      simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hiff : ((b : ℤ) * m * n - (a : ℤ) * r * s = (h : ℤ) * ((b : ℤ) - (a : ℤ))) ↔
          ((b : ℤ) * (((m * n : ℕ) : ℤ) - (h : ℤ)) = (a : ℤ) * (((r * s : ℕ) : ℤ) - (h : ℤ))) := by
        push_cast; constructor <;> intro heq <;> linarith
      simp only [hiff]
    rw [hrearr]
    have hmap : ∀ mn ∈ I_M ×ˢ I_N₀, mn.1 * mn.2 ∈ Finset.Icc 1 (4 * X2) := fun mn hmn =>
      hmn_Icc mn.1 (Finset.mem_product.mp hmn).1 mn.2 (Finset.mem_product.mp hmn).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hswap :
        (∑ mn ∈ (I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v),
          ∑ rs ∈ I_M ×ˢ I_N₀,
            if (b : ℤ) * (((mn.1 * mn.2 : ℕ) : ℤ) - (h : ℤ)) =
               (a : ℤ) * (((rs.1 * rs.2 : ℕ) : ℤ) - (h : ℤ)) then (1 : ℝ) else 0) =
        f_cnt v * ∑ rs ∈ I_M ×ˢ I_N₀,
            if (b : ℤ) * ((v : ℤ) - (h : ℤ)) =
               (a : ℤ) * (((rs.1 * rs.2 : ℕ) : ℤ) - (h : ℤ)) then (1 : ℝ) else 0 := by
      have hconst : ∀ mn ∈ (I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v),
          (∑ rs ∈ I_M ×ˢ I_N₀,
            if (b : ℤ) * (((mn.1 * mn.2 : ℕ) : ℤ) - (h : ℤ)) =
               (a : ℤ) * (((rs.1 * rs.2 : ℕ) : ℤ) - (h : ℤ)) then (1 : ℝ) else 0) =
          (∑ rs ∈ I_M ×ˢ I_N₀,
            if (b : ℤ) * ((v : ℤ) - (h : ℤ)) =
               (a : ℤ) * (((rs.1 * rs.2 : ℕ) : ℤ) - (h : ℤ)) then (1 : ℝ) else 0) := by
        intro mn hmn; rw [(Finset.mem_filter.mp hmn).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hswap, ← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hconst2 : ∀ rs ∈ (I_M ×ˢ I_N₀).filter (fun rs => rs.1 * rs.2 = w),
        (if (b : ℤ) * ((v : ℤ) - (h : ℤ)) =
            (a : ℤ) * (((rs.1 * rs.2 : ℕ) : ℤ) - (h : ℤ)) then (1 : ℝ) else 0) =
        (if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then (1 : ℝ) else 0) := by
      intro rs hrs; rw [(Finset.mem_filter.mp hrs).2]
    rw [Finset.sum_congr rfl hconst2, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> simp [f_cnt]
  rw [h4fold]
  have hsplit :
      (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
        if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then
          f_cnt v * f_cnt w
        else 0) ≤
      (1 / 2 : ℝ) *
        (∑ v ∈ (Finset.Icc 1 (4 * X2)).filter (fun v : ℕ => (a : ℤ) ∣ ((v : ℤ) - (h : ℤ))),
            ((v.divisors.card : ℝ) ^ 2)) +
      (1 / 2 : ℝ) *
        (∑ w ∈ (Finset.Icc 1 (4 * X2)).filter (fun w : ℕ => (b : ℤ) ∣ ((w : ℤ) - (h : ℤ))),
            ((w.divisors.card : ℝ) ^ 2)) := by
    have hterm : ∀ v ∈ Finset.Icc 1 (4 * X2), ∀ w ∈ Finset.Icc 1 (4 * X2),
        (if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then f_cnt v * f_cnt w else 0) ≤
        (1 / 2 : ℝ) * (if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then
          ((v.divisors.card : ℝ) ^ 2) else 0) +
        (1 / 2 : ℝ) * (if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then
          ((w.divisors.card : ℝ) ^ 2) else 0) := by
      intro v hv w hw
      split_ifs
      · have hv1 := hpair_le_tau v (Finset.mem_Icc.mp hv).1
        have hw1 := hpair_le_tau w (Finset.mem_Icc.mp hw).1
        have hfv : 0 ≤ f_cnt v := Nat.cast_nonneg _
        have hfw : 0 ≤ f_cnt w := Nat.cast_nonneg _
        have hmul : f_cnt v * f_cnt w ≤ (v.divisors.card : ℝ) * (w.divisors.card : ℝ) :=
          mul_le_mul hv1 hw1 hfw (Nat.cast_nonneg _)
        nlinarith [sq_nonneg ((v.divisors.card : ℝ) - (w.divisors.card : ℝ))]
      · simp
    have h1 := Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hterm v hv w hw
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    refine le_trans h1 (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hex : ∃ w ∈ Finset.Icc 1 (4 * X2),
          (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ))
      · obtain ⟨w₀, hw₀, heq₀⟩ := hex
        have ha_dvd : (a : ℤ) ∣ ((v : ℤ) - (h : ℤ)) := by
          have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_ab)
          exact hcopZ.dvd_of_dvd_mul_left ⟨(w₀ : ℤ) - (h : ℤ), by linarith⟩
        simp only [ha_dvd, ↓reduceIte]
        rw [Finset.sum_eq_single w₀]
        · simp [heq₀]
        · intro w _ hne
          have hneq : (b : ℤ) * ((v : ℤ) - (h : ℤ)) ≠ (a : ℤ) * ((w : ℤ) - (h : ℤ)) := by
            intro h2
            have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha_pos.ne'
            have hw_eq : (w : ℤ) - (h : ℤ) = (w₀ : ℤ) - (h : ℤ) :=
              mul_left_cancel₀ ha0 (h2.symm.trans heq₀)
            exact hne (by omega)
          simp [hneq]
        · intro hnot; exact absurd hw₀ hnot
      · push Not at hex
        have h0 : (∑ w ∈ Finset.Icc 1 (4 * X2),
            if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then
              ((v.divisors.card : ℝ) ^ 2) else 0) = 0 :=
          Finset.sum_eq_zero fun w hw => by simp [hex w hw]
        rw [h0]
        split_ifs <;> positivity
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hex : ∃ v ∈ Finset.Icc 1 (4 * X2),
          (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ))
      · obtain ⟨v₀, hv₀, heq₀⟩ := hex
        have hb_dvd : (b : ℤ) ∣ ((w : ℤ) - (h : ℤ)) := by
          have hcopZ : IsCoprime (b : ℤ) (a : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_ab.symm)
          exact hcopZ.dvd_of_dvd_mul_left ⟨(v₀ : ℤ) - (h : ℤ), by linarith⟩
        simp only [hb_dvd, ↓reduceIte]
        rw [Finset.sum_eq_single v₀]
        · simp [heq₀]
        · intro v _ hne
          have hneq : (b : ℤ) * ((v : ℤ) - (h : ℤ)) ≠ (a : ℤ) * ((w : ℤ) - (h : ℤ)) := by
            intro h2
            have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast hb_pos.ne'
            have hv_eq : (v : ℤ) - (h : ℤ) = (v₀ : ℤ) - (h : ℤ) :=
              mul_left_cancel₀ hb0 (h2.trans heq₀.symm)
            exact hne (by omega)
          simp [hneq]
        · intro hnot; exact absurd hv₀ hnot
      · push Not at hex
        have h0 : (∑ v ∈ Finset.Icc 1 (4 * X2),
            if (b : ℤ) * ((v : ℤ) - (h : ℤ)) = (a : ℤ) * ((w : ℤ) - (h : ℤ)) then
              ((w.divisors.card : ℝ) ^ 2) else 0) = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [hex v hv]
        rw [h0]
        split_ifs <;> positivity
  have hA := sum_tau_sq_Icc_mod_le hX2_ge1 hY_pos hY4_X2 ha_pos ha_ge ha_cop_h
  have hB := sum_tau_sq_Icc_mod_le hX2_ge1 hY_pos hY4_X2 hb_pos hb_ge hb_cop_h
  linarith

/-- Fixed pair `(a, b)` congruence count via `ZMod h` Cauchy-Schwarz. -/
private lemma cong_pair_count_le {h a b X2 C_X : ℕ} [NeZero h] (I_M I_N₀ : Finset ℕ)
    (hX2_ge1 : 1 ≤ X2) (hX2_h : 4 * X2 ≤ 8 * C_X * h)
    (ha_cop_h : Nat.Coprime a h) (hb_cop_h : Nat.Coprime b h)
    (hmn_Icc : ∀ m ∈ I_M, ∀ n ∈ I_N₀, m * n ∈ Finset.Icc 1 (4 * X2))
    (hpair_le_tau : ∀ v : ℕ, 1 ≤ v →
      (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ)) :
    (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
      if (h : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then (1 : ℝ) else 0) ≤
      (8 * (C_X : ℝ) + 1) * (256 * (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3) := by
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  let g_c : ℕ → ZMod h → ℝ := fun u c =>
    (((I_M ×ˢ I_N₀).filter (fun mn => ((u * (mn.1 * mn.2) : ℕ) : ZMod h) = c)).card : ℝ)
  have hEq_zmod :
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
        if (h : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then (1 : ℝ) else 0) =
      ∑ c : ZMod h, g_c b c * g_c a c := by
    have hrearr :
        (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
          if (h : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then (1 : ℝ) else 0) =
        ∑ mn ∈ I_M ×ˢ I_N₀, ∑ rs ∈ I_M ×ˢ I_N₀,
          if ((b * (mn.1 * mn.2) : ℕ) : ZMod h) = ((a * (rs.1 * rs.2) : ℕ) : ZMod h) then (1 : ℝ) else 0 := by
      simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hiff : (h : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) ↔
          ((b * (m * n) : ℕ) : ZMod h) = ((a * (r * s) : ℕ) : ZMod h) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [sub_eq_zero]
        ring_nf
      simp only [hiff]
    rw [hrearr]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod h)))
      (g := fun mn => ((b * (mn.1 * mn.2) : ℕ) : ZMod h)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hinner : ∀ mn ∈ (I_M ×ˢ I_N₀).filter (fun mn => ((b * (mn.1 * mn.2) : ℕ) : ZMod h) = c),
        (∑ rs ∈ I_M ×ˢ I_N₀,
          if ((b * (mn.1 * mn.2) : ℕ) : ZMod h) = ((a * (rs.1 * rs.2) : ℕ) : ZMod h) then (1 : ℝ) else 0) =
        g_c a c := by
      intro mn hmn
      rw [(Finset.mem_filter.mp hmn).2]
      have hswap : (∑ rs ∈ I_M ×ˢ I_N₀,
          if c = ((a * (rs.1 * rs.2) : ℕ) : ZMod h) then (1 : ℝ) else 0) =
          ∑ rs ∈ I_M ×ˢ I_N₀,
          if ((a * (rs.1 * rs.2) : ℕ) : ZMod h) = c then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun rs _ => by simp only [eq_comm]
      rw [hswap, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  have hunit_sq : ∀ u : ℕ, Nat.Coprime u h →
      ∑ c : ZMod h, g_c u c ^ 2 = ∑ c : ZMod h, g_c 1 c ^ 2 := by
    intro u hcop_u
    let eu : (ZMod h)ˣ := ZMod.unitOfCoprime u hcop_u
    have heu : ((eu : (ZMod h)ˣ) : ZMod h) = (u : ZMod h) := ZMod.coe_unitOfCoprime u hcop_u
    let e_perm : ZMod h ≃ ZMod h := MulAction.toPerm eu
    refine Fintype.sum_equiv e_perm.symm _ _ fun c => ?_
    congr 1
    dsimp only [g_c, e_perm]
    congr 2
    ext mn
    simp only [Finset.mem_filter, one_mul, and_congr_right_iff]
    intro _
    have hsymm : (MulAction.toPerm eu).symm c = (eu⁻¹ : (ZMod h)ˣ) • c := rfl
    rw [hsymm, Units.smul_def, smul_eq_mul, Nat.cast_mul, ← heu]
    constructor
    · intro h1
      calc ((mn.1 * mn.2 : ℕ) : ZMod h)
          = (eu⁻¹ : (ZMod h)ˣ) * ((eu : (ZMod h)ˣ) * ((mn.1 * mn.2 : ℕ) : ZMod h)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (eu⁻¹ : (ZMod h)ˣ) * c := by rw [h1]
    · intro h1
      calc (eu : (ZMod h)ˣ) * ((mn.1 * mn.2 : ℕ) : ZMod h)
          = (eu : (ZMod h)ˣ) * ((eu⁻¹ : (ZMod h)ˣ) * c) := by rw [h1]
        _ = c := by rw [← mul_assoc, Units.mul_inv, one_mul]
  have hdiag_le : ∑ c : ZMod h, g_c 1 c ^ 2 ≤
      (8 * (C_X : ℝ) + 1) * (256 * (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3) := by
    let f_cnt : ℕ → ℝ := fun v => (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card : ℝ)
    have hsq_eq : ∑ c : ZMod h, g_c 1 c ^ 2 =
        ∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
          if (v : ZMod h) = (w : ZMod h) then f_cnt v * f_cnt w else 0 := by
      have h1 :
          (∑ mn ∈ I_M ×ˢ I_N₀, ∑ rs ∈ I_M ×ˢ I_N₀,
            if ((mn.1 * mn.2 : ℕ) : ZMod h) = ((rs.1 * rs.2 : ℕ) : ZMod h) then (1 : ℝ) else 0) =
          ∑ c : ZMod h, g_c 1 c ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod h)))
          (g := fun mn => ((mn.1 * mn.2 : ℕ) : ZMod h)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hinner : ∀ mn ∈ (I_M ×ˢ I_N₀).filter (fun mn => ((mn.1 * mn.2 : ℕ) : ZMod h) = c),
            (∑ rs ∈ I_M ×ˢ I_N₀,
              if ((mn.1 * mn.2 : ℕ) : ZMod h) = ((rs.1 * rs.2 : ℕ) : ZMod h) then (1 : ℝ) else 0) =
            g_c 1 c := by
          intro mn hmn
          rw [(Finset.mem_filter.mp hmn).2]
          have hswap : (∑ rs ∈ I_M ×ˢ I_N₀,
              if c = ((rs.1 * rs.2 : ℕ) : ZMod h) then (1 : ℝ) else 0) =
              ∑ rs ∈ I_M ×ˢ I_N₀,
              if ((1 * (rs.1 * rs.2) : ℕ) : ZMod h) = c then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun rs _ => by simp only [one_mul, eq_comm]
          rw [hswap, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, sq]
        dsimp only [g_c]
        congr 3; ext mn; simp only [Finset.mem_filter, one_mul]
      rw [← h1]
      have hmap : ∀ mn ∈ I_M ×ˢ I_N₀, mn.1 * mn.2 ∈ Finset.Icc 1 (4 * X2) := fun mn hmn =>
        hmn_Icc mn.1 (Finset.mem_product.mp hmn).1 mn.2 (Finset.mem_product.mp hmn).2
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconst : ∀ mn ∈ (I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v),
          (∑ rs ∈ I_M ×ˢ I_N₀,
            if ((mn.1 * mn.2 : ℕ) : ZMod h) = ((rs.1 * rs.2 : ℕ) : ZMod h) then (1 : ℝ) else 0) =
          (∑ rs ∈ I_M ×ˢ I_N₀,
            if (v : ZMod h) = ((rs.1 * rs.2 : ℕ) : ZMod h) then (1 : ℝ) else 0) := by
        intro mn hmn; rw [(Finset.mem_filter.mp hmn).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hconst2 : ∀ rs ∈ (I_M ×ˢ I_N₀).filter (fun rs => rs.1 * rs.2 = w),
          (if (v : ZMod h) = ((rs.1 * rs.2 : ℕ) : ZMod h) then (1 : ℝ) else 0) =
          (if (v : ZMod h) = (w : ZMod h) then (1 : ℝ) else 0) := by
        intro rs hrs; rw [(Finset.mem_filter.mp hrs).2]
      rw [Finset.sum_congr rfl hconst2, Finset.sum_const, nsmul_eq_mul]
      split_ifs <;> simp [f_cnt]
    rw [hsq_eq]
    have hcard_mod : ∀ v ∈ Finset.Icc 1 (4 * X2),
        (((Finset.Icc 1 (4 * X2)).filter (fun w : ℕ => (v : ZMod h) = (w : ZMod h))).card : ℝ) ≤
          8 * (C_X : ℝ) + 1 := by
      intro v _
      let S_w : Finset ℕ := (Finset.Icc 1 (4 * X2)).filter (fun w : ℕ => (v : ZMod h) = (w : ZMod h))
      change (S_w.card : ℝ) ≤ 8 * (C_X : ℝ) + 1
      by_cases hS : S_w.Nonempty
      · let w₀ := S_w.min' hS
        have hw₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_w hS)
        have hprops : ∀ w ∈ S_w, w₀ ≤ w ∧ h ∣ (w - w₀) ∧ w - w₀ ≤ 8 * C_X * h := by
          intro w hw
          have hle : w₀ ≤ w := Finset.min'_le S_w w hw
          have hw_mem := Finset.mem_filter.mp hw
          have hmod : (w : ZMod h) = (w₀ : ZMod h) := hw_mem.2.symm.trans hw₀_mem.2
          have hdvdZ : (h : ℤ) ∣ ((w : ℤ) - (w₀ : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmod, sub_self]
          have hdvdN : h ∣ (w - w₀) := by
            have hcast : ((w - w₀ : ℕ) : ℤ) = (w : ℤ) - (w₀ : ℤ) := by omega
            rw [← hcast] at hdvdZ
            exact Int.natCast_dvd_natCast.mp hdvdZ
          have hw_le : w ≤ 4 * X2 := (Finset.mem_Icc.mp hw_mem.1).2
          exact ⟨hle, hdvdN, by omega⟩
        have hinj : Set.InjOn (fun w : ℕ => (w - w₀) / h) (S_w : Set ℕ) := by
          intro w₁ hw₁ w₂ hw₂ heq
          dsimp only at heq
          have h1 := hprops w₁ (Finset.mem_coe.mp hw₁)
          have h2 := hprops w₂ (Finset.mem_coe.mp hw₂)
          have hd : w₁ - w₀ = w₂ - w₀ := by
            calc w₁ - w₀ = h * ((w₁ - w₀) / h) := (Nat.mul_div_cancel' h1.2.1).symm
              _ = h * ((w₂ - w₀) / h) := by rw [heq]
              _ = w₂ - w₀ := Nat.mul_div_cancel' h2.2.1
          omega
        have hsub : S_w.image (fun w : ℕ => (w - w₀) / h) ⊆ Finset.range (8 * C_X + 1) := by
          intro q hq
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
          have hpw := hprops w hw
          have hbound : w - w₀ ≤ h * (8 * C_X) + (h - 1) := by
            have hmul_comm : 8 * C_X * h = h * (8 * C_X) := by ring
            omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_iff_le_mul_add_pred hh_pos).mpr hbound))
        have hnat : S_w.card ≤ 8 * C_X + 1 := by
          calc S_w.card = (S_w.image (fun w : ℕ => (w - w₀) / h)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (8 * C_X + 1)).card := Finset.card_le_card hsub
            _ = 8 * C_X + 1 := Finset.card_range _
        exact_mod_cast hnat
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp; positivity
    have hamgm :
        (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
          if (v : ZMod h) = (w : ZMod h) then f_cnt v * f_cnt w else 0) ≤
        ∑ v ∈ Finset.Icc 1 (4 * X2),
          (((Finset.Icc 1 (4 * X2)).filter (fun w : ℕ => (v : ZMod h) = (w : ZMod h))).card : ℝ) *
            ((v.divisors.card : ℝ) ^ 2) := by
      have hstep :
          (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
            if (v : ZMod h) = (w : ZMod h) then f_cnt v * f_cnt w else 0) ≤
          (1 / 2 : ℝ) * (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
            if (v : ZMod h) = (w : ZMod h) then ((v.divisors.card : ℝ) ^ 2) else 0) +
          (1 / 2 : ℝ) * (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
            if (v : ZMod h) = (w : ZMod h) then ((w.divisors.card : ℝ) ^ 2) else 0) := by
        have hpt : ∀ v ∈ Finset.Icc 1 (4 * X2), ∀ w ∈ Finset.Icc 1 (4 * X2),
            (if (v : ZMod h) = (w : ZMod h) then f_cnt v * f_cnt w else 0) ≤
            (1 / 2 : ℝ) * (if (v : ZMod h) = (w : ZMod h) then ((v.divisors.card : ℝ) ^ 2) else 0) +
            (1 / 2 : ℝ) * (if (v : ZMod h) = (w : ZMod h) then ((w.divisors.card : ℝ) ^ 2) else 0) := by
          intro v hv w hw; split_ifs
          · have hv1 := hpair_le_tau v (Finset.mem_Icc.mp hv).1
            have hw1 := hpair_le_tau w (Finset.mem_Icc.mp hw).1
            have hmul : f_cnt v * f_cnt w ≤ (v.divisors.card : ℝ) * (w.divisors.card : ℝ) :=
              mul_le_mul hv1 hw1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith [sq_nonneg ((v.divisors.card : ℝ) - (w.divisors.card : ℝ))]
          · simp
        have h1 := Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hpt v hv w hw
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
        exact h1
      have hsym :
          (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
            if (v : ZMod h) = (w : ZMod h) then ((w.divisors.card : ℝ) ^ 2) else 0) =
          (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
            if (v : ZMod h) = (w : ZMod h) then ((v.divisors.card : ℝ) ^ 2) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by simp only [eq_comm]
      rw [hsym] at hstep
      have hcomb :
          (∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
            if (v : ZMod h) = (w : ZMod h) then ((v.divisors.card : ℝ) ^ 2) else 0) =
          ∑ v ∈ Finset.Icc 1 (4 * X2),
            (((Finset.Icc 1 (4 * X2)).filter (fun w : ℕ => (v : ZMod h) = (w : ZMod h))).card : ℝ) *
              ((v.divisors.card : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      linarith
    calc ∑ v ∈ Finset.Icc 1 (4 * X2), ∑ w ∈ Finset.Icc 1 (4 * X2),
          (if (v : ZMod h) = (w : ZMod h) then f_cnt v * f_cnt w else 0)
        ≤ ∑ v ∈ Finset.Icc 1 (4 * X2),
            (((Finset.Icc 1 (4 * X2)).filter (fun w : ℕ => (v : ZMod h) = (w : ZMod h))).card : ℝ) *
              ((v.divisors.card : ℝ) ^ 2) := hamgm
      _ ≤ ∑ v ∈ Finset.Icc 1 (4 * X2), (8 * (C_X : ℝ) + 1) * ((v.divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hcard_mod v hv) (sq_nonneg _)
      _ = (8 * (C_X : ℝ) + 1) * ∑ v ∈ Finset.Icc 1 (4 * X2), ((v.divisors.card : ℝ) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (8 * (C_X : ℝ) + 1) * (256 * (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3) :=
          mul_le_mul_of_nonneg_left (sum_tau_sq_Icc_le hX2_ge1) (by positivity)
  rw [hEq_zmod]
  have ham : ∑ c : ZMod h, g_c b c * g_c a c ≤
      (1 / 2 : ℝ) * (∑ c : ZMod h, g_c b c ^ 2) + (1 / 2 : ℝ) * (∑ c : ZMod h, g_c a c ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    nlinarith [sq_nonneg (g_c b c - g_c a c)]
  rw [hunit_sq b hb_cop_h, hunit_sq a ha_cop_h] at ham
  linarith

/-- **Elementary `Q_Y_min_abs` Polynomial-in-`L` Majorant**:
using `H_maj_add_H_min_general` (`‖H_min‖ ≤ δ_{t̃ = b - a} + ‖H_maj‖`), `H_maj_norm_le`,
`sum_tau_sq_Icc_mod_le`, and `ZMod h` Cauchy–Schwarz + `sum_tau_sq_Icc_le`,
we bound `Q_Y_min_abs` by `C_Q * (M * N₀) * Y * (1 + L_val^(3 * A₀)) * M_sup^2 * (log(4 * M * N₀))^3`
whenever `⌊M * N₀⌋₊ ≤ C_X * h` and `Y^4 ≤ 4 * ⌊M * N₀⌋₊`. -/
theorem Q_Y_min_abs_le {k : ℕ} {h : ℕ} [NeZero h]
    (P : Fin k → Finset ℕ) (V_i : Fin k → ℝ)
    {L_val A₀ Y M N₀ M_sup V_min : ℝ} {C_X : ℕ}
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep_maj : 4 * L_val ^ (3 * A₀) < Y)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hV_min : 0 < V_min) (hM_sup : 0 ≤ M_sup)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_cop_h : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    (hVi_ge : ∀ i, V_min ≤ V_i i)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hIM : ∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hIN₀ : ∀ n ∈ I_N₀, N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₀)
    (hsup₁ : ∀ m s, ‖α₁ m‖ * ‖β₂ s‖ ≤ M_sup)
    (hsup₂ : ∀ r n, ‖α₂ r‖ * ‖β₁ n‖ ≤ M_sup)
    (hMN_h : ⌊M * N₀⌋₊ ≤ C_X * h) (hY4 : Y ^ 4 ≤ 4 * (⌊M * N₀⌋₊ : ℝ)) :
    Q_Y_min_abs h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ ≤
      ((1 / V_min ^ (2 * k)) * (65536 + 262144 * (8 * (C_X : ℝ) + 1) * L_val ^ (3 * A₀))) *
        (M * N₀) * Y * M_sup ^ 2 * (Real.log (4 * (M * N₀))) ^ 3 := by
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hY_pos : 0 < Y := by linarith
  have hM_pos : 0 < M := by linarith
  have hN₀_pos : 0 < N₀ := by linarith
  have hMN_ge1 : 1 ≤ M * N₀ := by nlinarith
  set X : ℕ := ⌊M * N₀⌋₊
  have hX_ge1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : M * N₀ < 1 := Nat.floor_eq_zero.mp h0
    linarith)
  have hX_le : (X : ℝ) ≤ M * N₀ := Nat.floor_le (by positivity)
  let X2 : ℕ := 2 * X
  have hX2_ge1 : 1 ≤ X2 := by omega
  have hX2_le : (X2 : ℝ) ≤ 2 * (M * N₀) := by dsimp [X2]; push_cast; linarith
  have hY4_X2 : Y ^ 4 ≤ 4 * (X2 : ℝ) := by dsimp [X2]; push_cast; linarith
  have hmn_Icc : ∀ m ∈ I_M, ∀ n ∈ I_N₀, m * n ∈ Finset.Icc 1 (4 * X2) := by
    intro m hm n hn
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt hM (hIM m hm).1
      exact_mod_cast this.le
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hN₀ (hIN₀ n hn).1
      exact_mod_cast this.le
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1, ?_⟩
    have hmnR : (m : ℝ) * (n : ℝ) ≤ 4 * (M * N₀) := by
      nlinarith [(hIM m hm).2, (hIN₀ n hn).2]
    have hlt : M * N₀ < (X : ℝ) + 1 := Nat.lt_floor_add_one (M * N₀)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge1
    have hle : ((m * n : ℕ) : ℝ) < ((4 * X2 + 1 : ℕ) : ℝ) := by
      dsimp [X2]; push_cast; linarith
    have hnat : m * n < 4 * X2 + 1 := by exact_mod_cast hle
    omega
  have hprod_inj : Set.InjOn (fun v : Fin k → ℕ => ∏ i : Fin k, v i)
      (Fintype.piFinset P : Set (Fin k → ℕ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    ext i
    exact window_prod_unique_factorization hP_prime hP_disj Finset.univ
      (fun j _ => Fintype.mem_piFinset.mp (Finset.mem_coe.mp hv₁) j)
      (fun j _ => Fintype.mem_piFinset.mp (Finset.mem_coe.mp hv₂) j)
      heq i (Finset.mem_univ i)
  let P_Y : Finset (Fin k → ℕ) :=
    (Fintype.piFinset P).filter fun v => Y ≤ ((∏ i : Fin k, v i : ℕ) : ℝ) ∧
      ((∏ i : Fin k, v i : ℕ) : ℝ) ≤ 4 * Y
  have hPY_card : (P_Y.card : ℝ) ≤ 4 * Y := by
    have hinj' : Set.InjOn (fun v : Fin k → ℕ => ∏ i : Fin k, v i) (P_Y : Set (Fin k → ℕ)) :=
      hprod_inj.mono (by intro v hv; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1)
    have hsub : P_Y.image (fun v => ∏ i : Fin k, v i) ⊆ Finset.Icc 1 ⌊4 * Y⌋₊ := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      have hv' := Finset.mem_filter.mp hv
      have ha_pos : 1 ≤ ∏ i : Fin k, v i :=
        Finset.prod_pos fun i _ => (hP_prime i (v i) (Fintype.mem_piFinset.mp hv'.1 i)).pos
      exact Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_floor hv'.2.2⟩
    have hnat : P_Y.card ≤ ⌊4 * Y⌋₊ := by
      calc P_Y.card = (P_Y.image (fun v => ∏ i : Fin k, v i)).card := (Finset.card_image_of_injOn hinj').symm
        _ ≤ (Finset.Icc 1 ⌊4 * Y⌋₊).card := Finset.card_le_card hsub
        _ = ⌊4 * Y⌋₊ := by simp
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by positivity))
  have hHmin_le : ∀ (t_tilde a b : ℤ),
      ‖H_min L_val A₀ Y ψ₁ t_tilde a b‖ ≤
        (if t_tilde = b - a then (1 : ℝ) else 0) + 4 * L_val ^ (3 * A₀) / Y := by
    intro t_tilde a b
    have hadd := H_maj_add_H_min_general L_val A₀ Y ψ₁ t_tilde a b
    have hsub : H_min L_val A₀ Y ψ₁ t_tilde a b =
        (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) * (if t_tilde = b - a then (1 : ℂ) else 0) -
          H_maj L_val A₀ Y ψ₁ t_tilde a b := eq_sub_of_add_eq' hadd
    rw [hsub]
    have h1 : ‖(ψ₁ ((t_tilde : ℝ) / Y) : ℂ) * (if t_tilde = b - a then (1 : ℂ) else 0)‖ ≤
        if t_tilde = b - a then (1 : ℝ) else 0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bdd _).1]
      split_ifs
      · simpa using (hψ_bdd _).2
      · simp
    have h2 : ‖H_maj L_val A₀ Y ψ₁ t_tilde a b‖ ≤ 4 * L_val ^ (3 * A₀) / Y :=
      H_maj_norm_le t_tilde a b hL hA₀ hY_pos hsep_maj hψ_bdd
    exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
  have hpair_le_tau : ∀ v : ℕ, 1 ≤ v →
      (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ) := by
    intro v hv1
    have hsub : ((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).image Prod.fst ⊆ v.divisors := by
      intro m hm
      obtain ⟨⟨m', n'⟩, hmn, rfl⟩ := Finset.mem_image.mp hm
      have heq : m' * n' = v := (Finset.mem_filter.mp hmn).2
      exact Nat.mem_divisors.mpr ⟨⟨n', heq.symm⟩, by omega⟩
    have hinj_fst : Set.InjOn Prod.fst (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)) : Set (ℕ × ℕ)) := by
      intro ⟨m₁, n₁⟩ h₁ ⟨m₂, n₂⟩ h₂ hm_eq
      dsimp only at hm_eq; subst hm_eq
      have he1 : m₁ * n₁ = v := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
      have he2 : m₁ * n₂ = v := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
      have hm_pos : 0 < m₁ := by
        by_contra h0; have : m₁ = 0 := by omega
        rw [this, zero_mul] at he1; omega
      have hn_eq : n₁ = n₂ := Nat.eq_of_mul_eq_mul_left hm_pos (he1.trans he2.symm)
      rw [hn_eq]
    have hnat : ((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card ≤ v.divisors.card := by
      calc ((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).card
          = (((I_M ×ˢ I_N₀).filter (fun mn => mn.1 * mn.2 = v)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj_fst).symm
        _ ≤ v.divisors.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  have hlogX2 : (Real.log (4 * (X2 : ℝ))) ^ 3 ≤ 8 * (Real.log (4 * (M * N₀))) ^ 3 := by
    have h1 : 4 * (X2 : ℝ) ≤ (4 * (M * N₀)) ^ 2 := by nlinarith
    have hlog1 : Real.log (4 * (X2 : ℝ)) ≤ 2 * Real.log (4 * (M * N₀)) := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hnn : 0 ≤ Real.log (4 * (X2 : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast hX2_ge1
      linarith)
    calc (Real.log (4 * (X2 : ℝ))) ^ 3
        ≤ (2 * Real.log (4 * (M * N₀))) ^ 3 := pow_le_pow_left₀ hnn hlog1 3
      _ = 8 * (Real.log (4 * (M * N₀))) ^ 3 := by ring
  have hX2_h : 4 * X2 ≤ 8 * C_X * h := by
    dsimp [X2]
    calc 4 * (2 * X) = 8 * X := by ring
      _ ≤ 8 * (C_X * h) := Nat.mul_le_mul_left 8 hMN_h
      _ = 8 * C_X * h := by ring
  -- Part A: Fixed coprime pair `(a, b)` raw count.
  have hraw_pair : ∀ a_vec ∈ P_Y, ∀ b_vec ∈ P_Y,
      let a := ∏ i : Fin k, a_vec i
      let b := ∏ i : Fin k, b_vec i
      Nat.Coprime a b →
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
        if (b : ℤ) * m * n - (a : ℤ) * r * s = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) ≤
        256 * ((X2 : ℝ) / Y) * (Real.log (4 * (X2 : ℝ))) ^ 3 := by
    intro a_vec ha_vec b_vec hb_vec a b hcop_ab
    have ha_mem := Finset.mem_filter.mp ha_vec
    have hb_mem := Finset.mem_filter.mp hb_vec
    have ha_pos : 0 < a := Finset.prod_pos fun i _ => (hP_prime i (a_vec i) (Fintype.mem_piFinset.mp ha_mem.1 i)).pos
    have hb_pos : 0 < b := Finset.prod_pos fun i _ => (hP_prime i (b_vec i) (Fintype.mem_piFinset.mp hb_mem.1 i)).pos
    have ha_cop_h : Nat.Coprime a h := Nat.coprime_prod_left_iff.mpr fun i _ =>
      hP_cop_h i (a_vec i) (Fintype.mem_piFinset.mp ha_mem.1 i)
    have hb_cop_h : Nat.Coprime b h := Nat.coprime_prod_left_iff.mpr fun i _ =>
      hP_cop_h i (b_vec i) (Fintype.mem_piFinset.mp hb_mem.1 i)
    exact raw_pair_count_le I_M I_N₀ hX2_ge1 hY_pos hY4_X2 ha_pos hb_pos ha_mem.2.1 hb_mem.2.1
      ha_cop_h hb_cop_h hcop_ab hmn_Icc hpair_le_tau
  -- Part B: Fixed pair `(a, b)` congruence count via `ZMod h` Cauchy-Schwarz.
  have hcong_pair : ∀ a_vec ∈ P_Y, ∀ b_vec ∈ P_Y,
      let a := ∏ i : Fin k, a_vec i
      let b := ∏ i : Fin k, b_vec i
      (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
        if (h : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then (1 : ℝ) else 0) ≤
        (8 * (C_X : ℝ) + 1) * (256 * (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3) := by
    intro a_vec ha_vec b_vec hb_vec a b
    have ha_cop_h : Nat.Coprime a h := Nat.coprime_prod_left_iff.mpr fun i _ =>
      hP_cop_h i (a_vec i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha_vec).1 i)
    have hb_cop_h : Nat.Coprime b h := Nat.coprime_prod_left_iff.mpr fun i _ =>
      hP_cop_h i (b_vec i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb_vec).1 i)
    exact cong_pair_count_le I_M I_N₀ hX2_ge1 hX2_h ha_cop_h hb_cop_h hmn_Icc hpair_le_tau
  have hV_inv : 1 / (∏ i : Fin k, V_i i) ^ 2 ≤ 1 / V_min ^ (2 * k) := by
    have hV_ge : V_min ^ k ≤ ∏ i : Fin k, V_i i := by
      calc V_min ^ k = ∏ _i : Fin k, V_min := by simp [Finset.prod_const]
        _ ≤ ∏ i : Fin k, V_i i := Finset.prod_le_prod₀ (fun _ _ => hV_min.le) (fun i _ => hVi_ge i)
    have hsq : V_min ^ (2 * k) ≤ (∏ i : Fin k, V_i i) ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hV_min.le k) hV_ge 2
    exact one_div_le_one_div_of_le (pow_pos hV_min (2 * k)) hsq
  have hinner_pair : ∀ a_vec ∈ Fintype.piFinset P, ∀ b_vec ∈ Fintype.piFinset P,
      let a := ∏ i : Fin k, a_vec i
      let b := ∏ i : Fin k, b_vec i
      (if Nat.Coprime a b then
        ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
          let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
          if Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0 then
            |η_Y a * η_Y b| *
              (‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖) *
              ‖H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)‖
          else 0
      else 0) ≤
      (if a_vec ∈ P_Y ∧ b_vec ∈ P_Y then
        M_sup ^ 2 *
          ((256 * ((X2 : ℝ) / Y) * (Real.log (4 * (X2 : ℝ))) ^ 3) +
           (4 * L_val ^ (3 * A₀) / Y) *
             ((8 * (C_X : ℝ) + 1) * (256 * (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3)))
      else 0) := by
    intro a_vec ha_vec b_vec hb_vec a b
    by_cases hmem : a_vec ∈ P_Y ∧ b_vec ∈ P_Y
    · simp only [hmem, and_self, ↓reduceIte]
      by_cases hcop : Nat.Coprime a b
      · simp only [eq_true hcop, ↓reduceIte]
        have hterm : ∀ m ∈ I_M, ∀ r ∈ I_M, ∀ n ∈ I_N₀, ∀ s ∈ I_N₀,
            let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
            (if Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0 then
              |η_Y a * η_Y b| * (‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖) *
                ‖H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)‖
            else 0) ≤
            M_sup ^ 2 *
              ((if t = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
               (4 * L_val ^ (3 * A₀) / Y) * (if (h : ℤ) ∣ t then (1 : ℝ) else 0)) := by
          intro m _ r _ n _ s _ t
          by_cases hcond : Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0
          · rw [ite_eq_left hcond, ite_eq_left hcond.2.2.1, mul_one]
            have hη1 : |η_Y a * η_Y b| ≤ 1 := by
              rw [abs_mul]
              exact (mul_le_mul (hη_bdd a) (hη_bdd b) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hcoef : ‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖ ≤ M_sup ^ 2 := by
              have hrearr : ‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖ =
                  (‖α₁ m‖ * ‖β₂ s‖) * (‖α₂ r‖ * ‖β₁ n‖) := by ring
              rw [hrearr, sq]
              exact mul_le_mul (hsup₁ m s) (hsup₂ r n) (by positivity) hM_sup
            have hH := hHmin_le (t / (h : ℤ)) (a : ℤ) (b : ℤ)
            have hdiv_iff : (t / (h : ℤ) = (b : ℤ) - (a : ℤ)) ↔ t = (h : ℤ) * ((b : ℤ) - (a : ℤ)) := by
              have hhdvd : (h : ℤ) ∣ t := hcond.2.2.1
              have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast hh_pos.ne'
              constructor
              · intro heq; rw [← heq, Int.mul_ediv_cancel' hhdvd]
              · intro heq; rw [heq, Int.mul_ediv_cancel_left _ hh0]
            simp only [hdiv_iff] at hH
            calc |η_Y a * η_Y b| * (‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖) *
                    ‖H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)‖
                ≤ 1 * M_sup ^ 2 *
                    ((if t = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0) +
                      4 * L_val ^ (3 * A₀) / Y) := by
                  refine mul_le_mul (mul_le_mul hη1 hcoef (by positivity) zero_le_one) hH
                    (norm_nonneg _) (by positivity)
              _ = _ := by ring
          · simp only [hcond, ↓reduceIte]
            have h1 : 0 ≤ if t = (h : ℤ) * ((b : ℤ) - (a : ℤ)) then (1 : ℝ) else 0 := by split_ifs <;> norm_num
            have h2 : 0 ≤ if (h : ℤ) ∣ t then (1 : ℝ) else 0 := by split_ifs <;> norm_num
            positivity
        have hsum4 := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => hterm m hm r hr n hn s hs
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum4
        exact le_trans hsum4 (mul_le_mul_of_nonneg_left
          (add_le_add (hraw_pair a_vec hmem.1 b_vec hmem.2 hcop)
            (mul_le_mul_of_nonneg_left (hcong_pair a_vec hmem.1 b_vec hmem.2) (by positivity)))
          (sq_nonneg M_sup))
      · simp only [hcop, ↓reduceIte]
        have hlog_nn : 0 ≤ Real.log (4 * (X2 : ℝ)) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast hX2_ge1
          linarith)
        positivity
    · simp only [hmem, ↓reduceIte]
      have hη0 : η_Y a * η_Y b = 0 := by
        by_contra hne
        have ha_ne : η_Y a ≠ 0 := left_ne_zero_of_mul hne
        have hb_ne : η_Y b ≠ 0 := right_ne_zero_of_mul hne
        exact hmem ⟨Finset.mem_filter.mpr ⟨ha_vec, hη_supp a ha_ne⟩,
          Finset.mem_filter.mpr ⟨hb_vec, hη_supp b hb_ne⟩⟩
      by_cases hcop : Nat.Coprime a b
      · simp only [eq_true hcop, ↓reduceIte]
        have hz : (∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
            let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
            if Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0 then
              |η_Y a * η_Y b| * (‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖) *
                ‖H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)‖
            else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
            Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => by
              dsimp only; split_ifs <;> simp [hη0]
        rw [hz]
      · simp only [hcop, ↓reduceIte, le_rfl]
  unfold Q_Y_min_abs
  have hlog_nn : 0 ≤ Real.log (4 * (X2 : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast hX2_ge1
    linarith)
  have hlogMN_nn : 0 ≤ Real.log (4 * (M * N₀)) := Real.log_nonneg (by linarith)
  set B_pair : ℝ := M_sup ^ 2 *
    ((256 * ((X2 : ℝ) / Y) * (Real.log (4 * (X2 : ℝ))) ^ 3) +
     (4 * L_val ^ (3 * A₀) / Y) *
       ((8 * (C_X : ℝ) + 1) * (256 * (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3)))
  have hB_nn : 0 ≤ B_pair := by dsimp [B_pair]; positivity
  have hsum_ab :
      (∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
        if a_vec ∈ P_Y ∧ b_vec ∈ P_Y then B_pair else 0) ≤
      (4 * Y) ^ 2 * B_pair := by
    have hrew : (∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
        if a_vec ∈ P_Y ∧ b_vec ∈ P_Y then B_pair else 0) =
        (P_Y.card : ℝ) ^ 2 * B_pair := by
      have h1 : ∀ a_vec ∈ Fintype.piFinset P,
          (∑ b_vec ∈ Fintype.piFinset P, if a_vec ∈ P_Y ∧ b_vec ∈ P_Y then B_pair else 0) =
          if a_vec ∈ P_Y then (P_Y.card : ℝ) * B_pair else 0 := by
        intro a_vec _
        by_cases ha : a_vec ∈ P_Y
        · simp only [ha, true_and, ↓reduceIte]
          rw [← Finset.sum_filter]
          have hf : (Fintype.piFinset P).filter (· ∈ P_Y) = P_Y := by
            ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hx => (Finset.mem_filter.mp hx).1
          rw [hf, Finset.sum_const, nsmul_eq_mul]
        · simp [ha]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hf : (Fintype.piFinset P).filter (· ∈ P_Y) = P_Y := by
        ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx => (Finset.mem_filter.mp hx).1
      rw [hf, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hPY_card 2) hB_nn
  have hY_simp : (4 * Y) ^ 2 * B_pair ≤
      (65536 + 262144 * (8 * (C_X : ℝ) + 1) * L_val ^ (3 * A₀)) *
        (M * N₀) * Y * M_sup ^ 2 * (Real.log (4 * (M * N₀))) ^ 3 := by
    have hX2_log : (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3 ≤
        16 * (M * N₀) * (Real.log (4 * (M * N₀))) ^ 3 := by
      calc (X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3
          ≤ (2 * (M * N₀)) * (8 * (Real.log (4 * (M * N₀))) ^ 3) :=
            mul_le_mul hX2_le hlogX2 (pow_nonneg hlog_nn 3) (by positivity)
        _ = 16 * (M * N₀) * (Real.log (4 * (M * N₀))) ^ 3 := by ring
    have hcancel : (4 * Y) ^ 2 * B_pair =
        (4096 + 16384 * (8 * (C_X : ℝ) + 1) * L_val ^ (3 * A₀)) *
          Y * M_sup ^ 2 * ((X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3) := by
      dsimp only [B_pair]
      field_simp [hY_pos.ne']
      ring
    rw [hcancel]
    calc (4096 + 16384 * (8 * (C_X : ℝ) + 1) * L_val ^ (3 * A₀)) *
            Y * M_sup ^ 2 * ((X2 : ℝ) * (Real.log (4 * (X2 : ℝ))) ^ 3)
        ≤ (4096 + 16384 * (8 * (C_X : ℝ) + 1) * L_val ^ (3 * A₀)) *
            Y * M_sup ^ 2 * (16 * (M * N₀) * (Real.log (4 * (M * N₀))) ^ 3) :=
          mul_le_mul_of_nonneg_left hX2_log (by positivity)
      _ = _ := by ring
  calc (1 / (∏ i : Fin k, V_i i) ^ 2) *
          ∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
            (if Nat.Coprime (∏ i, a_vec i) (∏ i, b_vec i) then _ else 0)
      ≤ (1 / V_min ^ (2 * k)) *
          ∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
            if a_vec ∈ P_Y ∧ b_vec ∈ P_Y then B_pair else 0 := by
        refine mul_le_mul hV_inv
          (Finset.sum_le_sum fun a_vec ha => Finset.sum_le_sum fun b_vec hb => hinner_pair a_vec ha b_vec hb)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> positivity
            · exact le_rfl)
          (by positivity)
    _ ≤ (1 / V_min ^ (2 * k)) * ((4 * Y) ^ 2 * B_pair) :=
        mul_le_mul_of_nonneg_left hsum_ab (by positivity)
    _ ≤ (1 / V_min ^ (2 * k)) *
          ((65536 + 262144 * (8 * (C_X : ℝ) + 1) * L_val ^ (3 * A₀)) *
            (M * N₀) * Y * M_sup ^ 2 * (Real.log (4 * (M * N₀))) ^ 3) :=
        mul_le_mul_of_nonneg_left hY_simp (by positivity)
    _ = _ := by ring

/-! ### Unconditional Mertens' 1st & 2nd Theorems on Prime Windows -/

/-- Prime-harmonic logarithmic sum `M₁(x) = ∑_{p ≤ x, p prime} (log p) / p`. -/
noncomputable def mertens1 (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Legendre identity: `∑_{m=1}^n log m = ∑_{d=1}^n Λ(d) * ⌊n / d⌋`. -/
private lemma sum_log_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors, Λ d :=
    Finset.sum_congr rfl fun m _ => (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ m.divisors, Λ d =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, if d ∣ m then Λ d else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hm_pos
      have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hdvd
      exact ⟨⟨hd_pos, le_trans hd_le hm_le⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : ((Finset.Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
    have hEq : (Finset.Icc 1 n).filter (fun m => d ∣ m) =
        (Finset.Icc 1 (n / d)).image (fun k => d * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
        by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk1, by
          have := (Nat.le_div_iff_mul_le hd_pos).mp hkn; linarith⟩, ⟨k, rfl⟩⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd_pos h)]
    simp
  exact_mod_cast hcard

/-- Elementary lower bound `n * log n - n ≤ ∑_{m=1}^n log m`. -/
private lemma mul_log_sub_le_sum_log {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hk1 : 1 ≤ r + 1 := by omega
      have hih := ih hk1
      have hsucc : r + 1 + 1 = r + 2 := rfl
      rw [hsucc, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2)]
      change ((r + 2 : ℕ) : ℝ) * Real.log ((r + 2 : ℕ) : ℝ) - ((r + 2 : ℕ) : ℝ) ≤
        (∑ m ∈ Finset.Icc 1 (r + 1), Real.log (m : ℝ)) + Real.log ((r + 2 : ℕ) : ℝ)
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
      have hlog_diff : ((r + 1 : ℕ) : ℝ) * (Real.log ((r + 2 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [← Real.log_div hr2_pos.ne' hr1_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hr2_pos hr1_pos)
        have hmul := mul_le_mul_of_nonneg_left hle hr1_pos.le
        have hcalc : ((r + 1 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp [hr1_pos.ne']
          push_cast; ring
        linarith
      have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hlog_diff ⊢
      linarith

/-- Unconditional **Mertens' First Theorem**: there exists `C_M > 0` such that for all `x ≥ 2`,
`|mertens1 x - Real.log x| ≤ C_M`. -/
theorem mertens_first_bound :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ x : ℝ, 2 ≤ x → |mertens1 x - Real.log x| ≤ C_M := by
  obtain ⟨C_diff, hC_diff⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC_diff_nn : 0 ≤ C_diff := by
    have h := hC_diff 1
    simp only [Chebyshev.psi_one, Chebyshev.theta_one, sub_self, Real.sqrt_one, mul_one] at h
    exact h
  have hprime_pow_tail : ∀ x : ℝ, 2 ≤ x →
      0 ≤ (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d / (d : ℝ)) - mertens1 x ∧
      (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d / (d : ℝ)) - mertens1 x ≤ 3 * C_diff := by
    intro x hx
    let a : ℕ → ℝ := fun d => if d.Prime then 0 else Λ d
    have ha_nn : ∀ d, 0 ≤ a d := fun d => by dsimp [a]; split_ifs <;> [exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg]
    have ha0 : a 0 = 0 := by simp [a]
    have hdiff_eq : (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d / (d : ℝ)) - mertens1 x =
        ∑ d ∈ Finset.Icc 0 ⌊x⌋₊, ((d : ℝ)⁻¹) * a d := by
      unfold mertens1
      have h1 : (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, Λ d / (d : ℝ)) -
          ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
          ∑ d ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := by
        have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime (fun d => Λ d / (d : ℝ))
        have hpr : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Λ p / (p : ℝ) =
            ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
        linarith
      rw [h1, Finset.sum_filter, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
      have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext d; simp; omega
      rw [hIoc, ha0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [a]; split_ifs <;> simp [div_eq_inv_mul]
    rw [hdiff_eq]
    refine ⟨Finset.sum_nonneg fun d _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ha_nn d), ?_⟩
    have hA_eq : ∀ t : ℝ, 0 ≤ t → (∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) = Chebyshev.psi t - Chebyshev.theta t := by
      intro t _
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [a]
      by_cases hd : d.Prime
      · simp [hd, ArithmeticFunction.vonMangoldt_apply_prime hd]
      · simp [hd]
    have habel := sum_mul_eq_sub_sub_integral_mul (c := a) (f := fun t : ℝ => t⁻¹) (a := 1) (b := x)
      zero_le_one (by linarith)
      (fun t ht => (hasDerivAt_inv (by linarith [ht.1])).differentiableAt)
      (by
        have hcont : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 1 x) :=
          ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2) (fun t ht => by positivity [ht.1]))
        have heq : Set.EqOn (deriv fun t : ℝ => t⁻¹) (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 1 x) :=
          fun t ht => (hasDerivAt_inv (by linarith [ht.1])).deriv
        exact (hcont.congr heq).integrableOn_Icc)
    have hsum_Icc0 : ∑ d ∈ Finset.Icc 0 ⌊x⌋₊, ((d : ℝ)⁻¹) * a d =
        ∑ d ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊, ((d : ℝ)⁻¹) * a d := by
      have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
      rw [hfl1, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ha0, mul_zero, zero_add]
      have hIoc1 : Finset.Ioc 0 ⌊x⌋₊ = insert 1 (Finset.Ioc 1 ⌊x⌋₊) := by
        ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]
        have hx1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      rw [hIoc1, Finset.sum_insert (by simp)]
      have ha1 : a 1 = 0 := by simp [a, ArithmeticFunction.vonMangoldt_apply_one]
      rw [ha1, mul_zero, zero_add]
    rw [hsum_Icc0, habel]
    have hsum1 : ∑ d ∈ Finset.Icc 0 ⌊(1 : ℝ)⌋₊, a d = 0 := by
      rw [hA_eq 1 zero_le_one, Chebyshev.psi_one, Chebyshev.theta_one, sub_self]
    have hmain_term : x⁻¹ * (∑ d ∈ Finset.Icc 0 ⌊x⌋₊, a d) - (1 : ℝ)⁻¹ * (∑ d ∈ Finset.Icc 0 ⌊(1 : ℝ)⌋₊, a d) ≤
        C_diff := by
      rw [hsum1, mul_zero, sub_zero, hA_eq x (by linarith)]
      have h1 : x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x) ≤ x⁻¹ * (C_diff * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left (hC_diff x) (by positivity)
      have hsq : Real.sqrt x * x⁻¹ ≤ 1 := by
        have hx1 : (1 : ℝ) ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
        have hxpos : 0 < x := by linarith
        rw [← div_eq_mul_inv, div_le_one hxpos]
        nlinarith
      calc x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)
          ≤ C_diff * (Real.sqrt x * x⁻¹) := by linarith
        _ ≤ C_diff * 1 := mul_le_mul_of_nonneg_left hsq hC_diff_nn
        _ = C_diff := mul_one _
    have hint_term : -∫ t in Set.Ioc (1 : ℝ) x, deriv (fun u : ℝ => u⁻¹) t * (∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) ≤
        2 * C_diff := by
      rw [← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ x)]
      have hrew : -∫ t in (1 : ℝ)..x, deriv (fun u : ℝ => u⁻¹) t * (∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) =
          ∫ t in (1 : ℝ)..x, (∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) / t ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht1 : 1 ≤ t := (Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ x) ▸ ht).1
        rw [(hasDerivAt_inv (by linarith)).deriv]
        ring
      rw [hrew]
      have hint_lhs : IntervalIntegrable (fun t : ℝ => (∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) / t ^ 2) volume 1 x := by
        have hcont : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc 1 x) :=
          ContinuousOn.inv₀ (continuousOn_pow 2) (fun t ht => by positivity [ht.1])
        have hIcc : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹ * ∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) (Set.Icc 1 x) volume :=
          integrableOn_mul_sum_Icc (c := a) zero_le_one hcont.integrableOn_Icc
        have hEq : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹ * ∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d)
            (fun t : ℝ => (∑ d ∈ Finset.Icc 0 ⌊t⌋₊, a d) / t ^ 2) (Set.Icc 1 x) :=
          fun t _ => by ring
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          (hIcc.congr_fun hEq measurableSet_Icc)
      have hint_rhs : IntervalIntegrable (fun t : ℝ => C_diff * t ^ (-(3 / 2 : ℝ))) volume 1 x :=
        ContinuousOn.intervalIntegrable_of_Icc (by linarith : (1 : ℝ) ≤ x)
          (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (by show t ≠ 0; linarith [ht.1])))
      have hmono := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ x) hint_lhs hint_rhs fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [hA_eq t ht_pos.le]
        have hpow : Real.sqrt t / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub ht_pos]
          congr 1; norm_num
        calc (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2
            ≤ (C_diff * Real.sqrt t) / t ^ 2 := div_le_div_of_nonneg_right (hC_diff t) (sq_nonneg t)
          _ = C_diff * (Real.sqrt t / t ^ 2) := by ring
          _ = C_diff * t ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      have heval : ∫ t in (1 : ℝ)..x, C_diff * t ^ (-(3 / 2 : ℝ)) ≤ 2 * C_diff := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
          have := Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ x) ▸ h0; linarith [this.1]⟩)]
        have hnorm : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by norm_num
        rw [hnorm, Real.one_rpow]
        have hdiv : (x ^ (-(1 / 2 : ℝ)) - 1) / (-(1 / 2 : ℝ)) = 2 * (1 - x ^ (-(1 / 2 : ℝ))) := by ring
        rw [hdiv]
        have : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
        nlinarith
      exact le_trans hmono heval
    linarith
  refine ⟨Real.log 4 + 6 + 3 * C_diff, by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)], fun x hx => ?_⟩
  set n : ℕ := ⌊x⌋₊
  have hn2 : 2 ≤ n := Nat.le_floor hx
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnx_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn_le : x ≤ 2 * (n : ℝ) := by
    have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hlog_x_sub_n : 0 ≤ Real.log x - Real.log (n : ℝ) ∧ Real.log x - Real.log (n : ℝ) ≤ Real.log 2 := by
    refine ⟨sub_nonneg.mpr (Real.log_le_log hn_pos hnx_le), ?_⟩
    have h1 := Real.log_le_log (by linarith) hxn_le
    rw [Real.log_mul (by norm_num) hn_pos.ne'] at h1
    linarith
  have hleg := sum_log_eq_sum_vonMangoldt_mul_div n
  have hsum_lo : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
    rw [← hleg]; exact mul_log_sub_le_sum_log hn1
  have hsum_hi : ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← hleg]
    calc ∑ m ∈ Finset.Icc 1 n, Real.log (m : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 1 n, Real.log (n : ℝ) :=
          Finset.sum_le_sum fun m hm => Real.log_le_log
            (by exact_mod_cast (Finset.mem_Icc.mp hm).1) (by exact_mod_cast (Finset.mem_Icc.mp hm).2)
      _ = (n : ℝ) * Real.log (n : ℝ) := by simp [Finset.sum_const]
  have hfloor_lo : ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) ≤
      (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hd_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
    calc Λ d * ((n / d : ℕ) : ℝ) ≤ Λ d * ((n : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = (n : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hfloor_hi : (n : ℝ) * (∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ)) -
      ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) ≤ (Real.log 4 + 4) * (n : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ d ∈ Finset.Icc 1 n,
        (n : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((n / d : ℕ) : ℝ) ≤ Λ d := by
      intro d hd
      have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
      have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hrem : (n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ) ≤ 1 := by
        have hlt : n < d * (n / d + 1) := by
          have := Nat.lt_div_mul_add (a := n) hd_pos
          linarith
        have hltR : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
        have hdiv_lt : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdR_pos).mpr (by linarith)
        linarith
      calc (n : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((n / d : ℕ) : ℝ)
          = Λ d * ((n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ)) := by ring
        _ ≤ Λ d * 1 := mul_le_mul_of_nonneg_left hrem ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ d := mul_one _
    have hpsi_eq : ∑ d ∈ Finset.Icc 1 n, Λ d = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      have hIoc : Finset.Ioc 0 n = Finset.Icc 1 n := by ext d; simp; omega
      rw [hIoc, ArithmeticFunction.map_zero, zero_add]
    calc ∑ d ∈ Finset.Icc 1 n, ((n : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((n / d : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 n, Λ d := Finset.sum_le_sum hpt
      _ = Chebyshev.psi (n : ℝ) := hpsi_eq
      _ ≤ (Real.log 4 + 4) * (n : ℝ) := Chebyshev.psi_le_const_mul_self hn_pos.le
  have hS_lo : Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ) := by
    have : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ) := by linarith
    exact le_of_mul_le_mul_left this hn_pos
  have hS_hi : ∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ) ≤ Real.log (n : ℝ) + (Real.log 4 + 4) := by
    have : (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) + (Real.log 4 + 4)) := by linarith
    exact le_of_mul_le_mul_left this hn_pos
  have htail : 0 ≤ (∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ)) - mertens1 x ∧
      (∑ d ∈ Finset.Icc 1 n, Λ d / (d : ℝ)) - mertens1 x ≤ 3 * C_diff := hprime_pow_tail x hx
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- Unconditional **Mertens' Second Theorem on Windows**: there exists `C_M₂ > 0` such that
for all `2 ≤ A < B`,
`|∑_{p ∈ (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime} 1 / p - Real.log (Real.log B / Real.log A)| ≤ C_M₂ / Real.log A`. -/
theorem mertens_harmonic_window_bound :
    ∃ C_M₂ : ℝ, 0 < C_M₂ ∧ ∀ (A B : ℝ), 2 ≤ A → A < B →
      |(∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log B / Real.log A)| ≤ C_M₂ / Real.log A := by
  obtain ⟨C_M, hC_M_pos, hM1⟩ := mertens_first_bound
  refine ⟨3 * C_M, by positivity, fun A B hA hAB => ?_⟩
  have hlogA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
  let a : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) / (p : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hA_eq : ∀ t : ℝ, 2 ≤ t → ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, a p = mertens1 t := by
    intro t _
    unfold mertens1
    rw [Finset.sum_filter, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ha0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by ext p; simp; omega
    rw [hIoc]
  have hsum_eq : ∑ p ∈ (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ p ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, (Real.log (p : ℝ))⁻¹ * a p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [a]
    split_ifs with hp
    · have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp [hlogp_ne]
    · simp
  have hderiv_inv_log : ∀ t ∈ Set.Icc A B,
      HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h1 := (Real.hasDerivAt_log ht0).inv hlt0
    convert h1 using 1
    field_simp [ht0, hlt0]
  have habel := sum_mul_eq_sub_sub_integral_mul (c := a) (f := fun u : ℝ => (Real.log u)⁻¹) (a := A) (b := B)
    (by linarith) hAB.le (fun t ht => (hderiv_inv_log t ht).differentiableAt) (by
      have hcont : ContinuousOn (fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc A B) := by
        refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ fun t ht => ?_)
        · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => by
            show t ≠ 0; linarith [ht.1])).pow 2)
        · have ht_pos : 0 < t := by linarith [ht.1]
          have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity
      have heq : Set.EqOn (deriv fun u : ℝ => (Real.log u)⁻¹) (fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc A B) :=
        fun t ht => (hderiv_inv_log t ht).deriv
      exact (hcont.congr heq).integrableOn_Icc)
  rw [hsum_eq, habel, hA_eq B (by linarith), hA_eq A hA, ← intervalIntegral.integral_of_le hAB.le]
  have hint_rew : -∫ t in A..B, deriv (fun u : ℝ => (Real.log u)⁻¹) t * (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, a p) =
      ∫ t in A..B, mertens1 t / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Set.Icc A B := Set.uIcc_of_le hAB.le ▸ ht
    rw [hA_eq t (by linarith [ht'.1]), (hderiv_inv_log t ht').deriv]
    ring
  have hlog_int : ∫ t in A..B, (1 : ℝ) / (t * Real.log t) = Real.log (Real.log B / Real.log A) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.log (Real.log t)) (f' := fun t => (1 : ℝ) / (t * Real.log t))
      (a := A) (b := B)
      (fun t ht => by
        have ht' : t ∈ Set.Icc A B := Set.uIcc_of_le hAB.le ▸ ht
        have ht0 : t ≠ 0 := by linarith [ht'.1]
        have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht'.1])).ne'
        have h1 := (Real.hasDerivAt_log ht0).log hlt0
        convert h1 using 1; field_simp [ht0, hlt0])
      (ContinuousOn.intervalIntegrable_of_Icc hAB.le (by
        refine continuousOn_const.div ?_ fun t ht => ?_
        · exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1])
        · have : 0 < t := by linarith [ht.1]
          have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity))
    rw [hftc, ← Real.log_div hlogB_pos.ne' hlogA_pos.ne']
  have hinv_log_int : ∫ t in A..B, (1 : ℝ) / (t * (Real.log t) ^ 2) = 1 / Real.log A - 1 / Real.log B := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(Real.log t)⁻¹) (f' := fun t => (1 : ℝ) / (t * (Real.log t) ^ 2))
      (a := A) (b := B)
      (fun t ht => by
        have ht' : t ∈ Set.Icc A B := Set.uIcc_of_le hAB.le ▸ ht
        simpa [one_div] using (hderiv_inv_log t ht').fun_neg)
      (ContinuousOn.intervalIntegrable_of_Icc hAB.le (by
        refine continuousOn_const.div ?_ fun t ht => ?_
        · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]).pow 2)
        · have ht_pos : 0 < t := by linarith [ht.1]
          have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity))
    rw [hftc]; ring
  have hint_m1 : IntervalIntegrable (fun t : ℝ => mertens1 t / (t * (Real.log t) ^ 2)) volume A B := by
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.Icc A B) :=
      ContinuousOn.inv₀
        (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]).pow 2))
        (fun t ht => by
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          positivity)
    have hIcc : IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, a p) (Set.Icc A B) volume :=
      integrableOn_mul_sum_Icc (c := a) (by linarith) hcont.integrableOn_Icc
    have hEq : Set.EqOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, a p)
        (fun t : ℝ => mertens1 t / (t * (Real.log t) ^ 2)) (Set.Icc A B) := by
      intro t ht
      dsimp only
      rw [hA_eq t (by linarith [ht.1])]
      ring
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hAB.le).mpr (hIcc.congr_fun hEq measurableSet_Icc)
  have hint_main : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) volume A B :=
    ContinuousOn.intervalIntegrable_of_Icc hAB.le (continuousOn_const.div
      (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]))
      (fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity))
  have hint_err : IntervalIntegrable (fun t : ℝ => C_M / (t * (Real.log t) ^ 2)) volume A B :=
    ContinuousOn.intervalIntegrable_of_Icc hAB.le (continuousOn_const.div
      (continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]).pow 2))
      (fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity))
  have hdiff_split :
      ((Real.log B)⁻¹ * mertens1 B - (Real.log A)⁻¹ * mertens1 A -
        (∫ t in A..B, deriv (fun u : ℝ => (Real.log u)⁻¹) t * (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, a p))) -
        Real.log (Real.log B / Real.log A) =
      (mertens1 B - Real.log B) / Real.log B - (mertens1 A - Real.log A) / Real.log A +
        ∫ t in A..B, (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2) := by
    have h1 : (Real.log B)⁻¹ * mertens1 B - (Real.log A)⁻¹ * mertens1 A =
        (mertens1 B - Real.log B) / Real.log B - (mertens1 A - Real.log A) / Real.log A := by
      field_simp [hlogB_pos.ne', hlogA_pos.ne']; ring
    have h2 : (∫ t in A..B, mertens1 t / (t * (Real.log t) ^ 2)) - Real.log (Real.log B / Real.log A) =
        ∫ t in A..B, (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2) := by
      rw [← hlog_int, ← intervalIntegral.integral_sub hint_m1 hint_main]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc A B := Set.uIcc_of_le hAB.le ▸ ht
      have ht0 : t ≠ 0 := by linarith [ht'.1]
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht'.1])).ne'
      field_simp [ht0, hlt0]
    have h3 : -(∫ t in A..B, deriv (fun u : ℝ => (Real.log u)⁻¹) t * (∑ p ∈ Finset.Icc 0 ⌊t⌋₊, a p)) =
        ∫ t in A..B, mertens1 t / (t * (Real.log t) ^ 2) := hint_rew
    linarith
  rw [hdiff_split]
  have ht1 : |(mertens1 B - Real.log B) / Real.log B| ≤ C_M / Real.log A := by
    rw [abs_div, abs_of_pos hlogB_pos]
    calc |mertens1 B - Real.log B| / Real.log B
        ≤ C_M / Real.log B := div_le_div_of_nonneg_right (hM1 B (by linarith)) hlogB_pos.le
      _ ≤ C_M / Real.log A := div_le_div_of_nonneg_left hC_M_pos.le hlogA_pos (Real.log_le_log (by linarith) hAB.le)
  have ht2 : |(mertens1 A - Real.log A) / Real.log A| ≤ C_M / Real.log A := by
    rw [abs_div, abs_of_pos hlogA_pos]
    exact div_le_div_of_nonneg_right (hM1 A hA) hlogA_pos.le
  have ht3 : |∫ t in A..B, (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2)| ≤ C_M / Real.log A := by
    have habs_int := @intervalIntegral.abs_integral_le_integral_abs
      (fun t => (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2)) A B volume hAB.le
    have hint_diff : IntervalIntegrable (fun t : ℝ => (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2)) volume A B := by
      have hsub := hint_m1.sub hint_main
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mpr ?_
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mp hsub).congr_fun (fun t ht => ?_) measurableSet_Ioc
      have ht' : t ∈ Set.Icc A B := Set.Ioc_subset_Icc_self ht
      have ht0 : t ≠ 0 := by linarith [ht'.1]
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht'.1])).ne'
      dsimp only; field_simp [ht0, hlt0]
    have hmono := intervalIntegral.integral_mono_on hAB.le hint_diff.abs hint_err fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hden_pos : 0 < t * (Real.log t) ^ 2 := by positivity
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right (hM1 t (by linarith [ht.1])) hden_pos.le
    have heval : ∫ t in A..B, C_M / (t * (Real.log t) ^ 2) ≤ C_M / Real.log A := by
      have hpull : (fun t : ℝ => C_M / (t * (Real.log t) ^ 2)) =
          fun t => C_M * ((1 : ℝ) / (t * (Real.log t) ^ 2)) := by ext t; ring
      rw [hpull, intervalIntegral.integral_const_mul, hinv_log_int]
      have hinvB_nn : 0 ≤ 1 / Real.log B := by positivity
      have hrew : C_M * (1 / Real.log A - 1 / Real.log B) = C_M / Real.log A - C_M * (1 / Real.log B) := by ring
      rw [hrew]
      have hprod_nn : 0 ≤ C_M * (1 / Real.log B) := mul_nonneg hC_M_pos.le hinvB_nn
      linarith
    exact le_trans (le_trans habs_int hmono) heval
  calc |(mertens1 B - Real.log B) / Real.log B - (mertens1 A - Real.log A) / Real.log A +
          ∫ t in A..B, (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2)|
      ≤ |(mertens1 B - Real.log B) / Real.log B - (mertens1 A - Real.log A) / Real.log A| +
          |∫ t in A..B, (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2)| := abs_add_le _ _
    _ ≤ |(mertens1 B - Real.log B) / Real.log B| + |(mertens1 A - Real.log A) / Real.log A| +
          |∫ t in A..B, (mertens1 t - Real.log t) / (t * (Real.log t) ^ 2)| := by
        linarith [abs_sub ((mertens1 B - Real.log B) / Real.log B) ((mertens1 A - Real.log A) / Real.log A)]
    _ ≤ C_M / Real.log A + C_M / Real.log A + C_M / Real.log A := by linarith
    _ = 3 * C_M / Real.log A := by ring

/-- **Unconditional Eventual Window Harmonic & Cardinality Bounds**:
for ANY `WindowConfig k` (NO `QRH` assumed!), eventually for all large `N` and all `i : Fin k`:
1. `(1 / 2) * Real.log (cfg.c i) ≤ ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ)`,
2. `∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (cfg.c i)`,
3. `((cfg.primeWindow N i).card : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i)`. -/
theorem eventually_window_harmonic_bounds {k : ℕ} (cfg : WindowConfig k) :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin k,
      (1 / 2 : ℝ) * Real.log (cfg.c i) ≤ ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (cfg.c i) ∧
      ((cfg.primeWindow N i).card : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i) := by
  obtain ⟨C_M₂, hC_M₂_pos, hM₂⟩ := mertens_harmonic_window_bound
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlam_ge : ∀ (N : ℕ), 1 ≤ Real.log (N : ℝ) → ∀ i : Fin k,
      (Real.log (N : ℝ)) ^ (cfg.α i) ≤ cfg.lam N i := by
    intro N hL i
    unfold WindowConfig.lam
    split_ifs
    · exact le_rfl
    · have hr1 : 1 ≤ cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
      have hpow1 : 1 ≤ cfg.r_sep ^ (i : ℕ) := one_le_pow₀ hr1
      have hrnn : 0 ≤ (Real.log (N : ℝ)) ^ (cfg.α i) := Real.rpow_nonneg (by linarith) _
      nlinarith
  have hper_i : ∀ i : Fin k, ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (cfg.c i) ≤ ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (cfg.c i) ∧
      ((cfg.primeWindow N i).card : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i) := by
    intro i
    have hlogc_pos : 0 < Real.log (cfg.c i) := Real.log_pos (cfg.hc i)
    have hlam_top : Tendsto (fun N : ℕ => cfg.lam N i) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (cfg.hα_pos i)).comp hlog_top)
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hL
      exact hlam_ge N hL i
    have hbad_zero : Tendsto (fun N : ℕ => 2 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))))
        atTop (𝓝 0) := by
      have hu_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (cfg.α i)) atTop atTop :=
        (tendsto_rpow_atTop (cfg.hα_pos i)).comp hlog_top
      have hbase : Tendsto (fun u : ℝ => u ^ (1 / cfg.α i) * Real.exp (-1 * u)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / cfg.α i) 1 zero_lt_one
      have hcomp : Tendsto (fun N : ℕ =>
          2 * (((Real.log (N : ℝ)) ^ (cfg.α i)) ^ (1 / cfg.α i) *
            Real.exp (-1 * (Real.log (N : ℝ)) ^ (cfg.α i)))) atTop (𝓝 0) := by
        simpa [mul_zero] using (hbase.comp hu_top).const_mul 2
      refine hcomp.congr' ?_
      filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with N hL
      have hL_pos : 0 < Real.log (N : ℝ) := by linarith
      have hpow : ((Real.log (N : ℝ)) ^ (cfg.α i)) ^ (1 / cfg.α i) = Real.log (N : ℝ) := by
        rw [← Real.rpow_mul hL_pos.le, mul_one_div_cancel (cfg.hα_pos i).ne', Real.rpow_one]
      rw [hpow, neg_mul, one_mul, mul_assoc]
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
      hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hlam_top.eventually (Filter.eventually_ge_atTop (max 2 (4 * C_M₂ / Real.log (cfg.c i)))),
      hbad_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.log (cfg.c i) / 4))] with
      N hN2 hL1 hlam_big hbad_small
    set A : ℝ := Real.exp (cfg.lam N i)
    set B : ℝ := Real.exp (cfg.c i * cfg.lam N i)
    have hlam2 : 2 ≤ cfg.lam N i := le_trans (le_max_left _ _) hlam_big
    have hlam_C : 4 * C_M₂ / Real.log (cfg.c i) ≤ cfg.lam N i := le_trans (le_max_right _ _) hlam_big
    have hA2 : 2 ≤ A := by
      dsimp [A]
      calc (2 : ℝ) ≤ 1 + cfg.lam N i := by linarith
        _ ≤ Real.exp (cfg.lam N i) := by linarith [Real.add_one_le_exp (cfg.lam N i)]
    have hAB : A < B := Real.exp_strictMono (by nlinarith [cfg.hc i, hlam2])
    have hmert := hM₂ A B hA2 hAB
    have hlogA : Real.log A = cfg.lam N i := Real.log_exp _
    have hlogB : Real.log B = cfg.c i * cfg.lam N i := Real.log_exp _
    rw [hlogA, hlogB, mul_div_cancel_right₀ _ (by linarith)] at hmert
    have hmert_err : C_M₂ / cfg.lam N i ≤ Real.log (cfg.c i) / 4 := by
      have hpos : 0 < cfg.lam N i := by linarith
      rw [div_le_iff₀ hpos]
      have h1 := (div_le_iff₀ hlogc_pos).mp hlam_C
      linarith
    have hwin_eq : cfg.primeWindow N i =
        ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
      ext p
      rw [WindowConfig.mem_primeWindow_iff]
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      rw [Nat.floor_lt (Real.exp_pos _).le, Nat.le_floor_iff (Real.exp_pos _).le]
      tauto
    set P_all := (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime
    have hsplit : (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) := by
      rw [hwin_eq, add_comm]
      exact (Finset.sum_filter_add_sum_filter_not P_all (· ∣ N) (fun p => (1 : ℝ) / (p : ℝ))).symm
    have hbad_nn : 0 ≤ ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hbad_le : ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) ≤
        2 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) := by
      have hsub : P_all.filter (· ∣ N) ⊆ N.primeFactors := fun p hp => by
        simp only [Finset.mem_filter, P_all] at hp
        exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
      have hpf_card : (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have h2pow : 2 ^ N.primeFactors.card ≤ N := by
          calc 2 ^ N.primeFactors.card
              = ∏ _p ∈ N.primeFactors, 2 := by simp [Finset.prod_const]
            _ ≤ ∏ p ∈ N.primeFactors, p :=
                Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
            _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
        have hlog2 := Real.log_le_log (by positivity)
          (show ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast h2pow)
        rw [Nat.cast_pow, Real.log_pow] at hlog2
        norm_cast at hlog2
        have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]
      have hinvA : 1 / A ≤ Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) := by
        dsimp [A]; rw [one_div, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg (hlam_ge N hL1 i))
      calc ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ P_all.filter (· ∣ N), (1 / A) := Finset.sum_le_sum fun p hp => by
            simp only [Finset.mem_filter, P_all, Finset.mem_Ioc] at hp
            exact one_div_le_one_div_of_le (Real.exp_pos _) ((Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1.1).le
        _ = ((P_all.filter (· ∣ N)).card : ℝ) * (1 / A) := by simp [Finset.sum_const]
        _ ≤ (N.primeFactors.card : ℝ) * (1 / A) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
        _ ≤ (2 * Real.log (N : ℝ)) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) :=
            mul_le_mul hpf_card hinvA (by positivity) (by linarith)
    have hmert_abs := abs_le.mp hmert
    have hcard_le : ((cfg.primeWindow N i).card : ℝ) ≤ B := by
      have hsub : cfg.primeWindow N i ⊆ Finset.Icc 1 ⌊B⌋₊ := fun p hp => by
        have h := (WindowConfig.mem_primeWindow_iff cfg N i).mp hp
        exact Finset.mem_Icc.mpr ⟨h.1.one_le, Nat.le_floor h.2.2.1⟩
      have hnat : (cfg.primeWindow N i).card ≤ ⌊B⌋₊ := by
        calc (cfg.primeWindow N i).card ≤ (Finset.Icc 1 ⌊B⌋₊).card := Finset.card_le_card hsub
          _ = ⌊B⌋₊ := by simp
      exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.exp_pos _).le)
    refine ⟨by linarith, by linarith, hcard_le⟩
  exact Filter.eventually_all.mpr hper_i

end RoughSupportAndMertens

/-! ## Section 3C: Physical Moment Trace Expansion, 1D-Mesh Path Mass, Boundary Curves & Proposition 3.3 -/

section PhysicalMomentBound

/-! ### 3C.1 Physical Moment Trace Expansion into Closed Relative Walks -/

private lemma kernelLinearMap_pow_apply {S : Type*} [Fintype S] (K : S → S → ℂ) :
    ∀ (n : ℕ) (f : EuclideanSpace ℂ S) (s₀ : S),
      (((kernelLinearMap K) ^ n) f) s₀ =
        ∑ seq : Fin (n + 1) → S,
          if seq 0 = s₀ then
            (∏ t : Fin n, K (seq t.castSucc) (seq t.succ)) * f (seq (Fin.last n))
          else 0
  | 0, f, s₀ => by
    rw [pow_zero, Module.End.one_apply]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => s₀)]
    · simp
    · intro g _ hne
      have h0 : g 0 ≠ s₀ := fun h => hne (funext fun i => by rw [Fin.eq_zero i]; exact h)
      rw [ite_eq_right h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, f, s₀ => by
    rw [pow_succ', Module.End.mul_apply, kernelLinearMap_apply]
    have hrec : ∑ y : S, K s₀ y * (((kernelLinearMap K) ^ n) f) y =
        ∑ y : S, K s₀ y * ∑ tail : Fin (n + 1) → S,
          if tail 0 = y then
            (∏ t : Fin n, K (tail t.castSucc) (tail t.succ)) * f (tail (Fin.last n))
          else 0 :=
      Finset.sum_congr rfl fun y _ => by rw [kernelLinearMap_pow_apply K n f y]
    rw [hrec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoll : ∑ tail : Fin (n + 1) → S, ∑ y : S,
          K s₀ y * (if tail 0 = y then
            (∏ t : Fin n, K (tail t.castSucc) (tail t.succ)) * f (tail (Fin.last n)) else 0) =
        ∑ tail : Fin (n + 1) → S,
          K s₀ (tail 0) * ((∏ t : Fin n, K (tail t.castSucc) (tail t.succ)) * f (tail (Fin.last n))) :=
      Finset.sum_congr rfl fun tail _ => by
        rw [Finset.sum_eq_single (tail 0)]
        · simp
        · intro y _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoll]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun seq _ => fun t : Fin (n + 1) => seq t.succ)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => funext fun i => by
        cases i using Fin.cases with
        | zero => exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
        | succ j => exact congrFun heq j)
      (fun tail _ => ⟨Fin.cons s₀ tail, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        funext fun j => by simp⟩)
      (fun seq hx => by
        have hx0 : seq 0 = s₀ := (Finset.mem_filter.mp hx).2
        rw [Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc, Fin.succ_last, hx0]
        ring)

private lemma goodTransferOpD_eq_kernelLinearMap {k h : ℕ} [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (isGood : PhysState h P J A B₀ → Prop) :
    goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood =
      kernelLinearMap fun s s' =>
        if isGood s ∧ isGood s' then transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s s' else 0 := by
  ext f s
  unfold goodTransferOpD transferOpD
  simp only [LinearMap.comp_apply, goodDiagOp_apply, kernelLinearMap_apply]
  by_cases hs : isGood s
  · simp only [hs, true_and, ↓reduceIte]
    refine Finset.sum_congr rfl fun s' _ => by split_ifs <;> simp
  · simp only [hs, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private lemma linearMap_isSymmetric_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) : ∀ n : ℕ, (T ^ n).IsSymmetric
  | 0 => fun _ _ => rfl
  | n + 1 => fun f g => by
      conv_lhs => rw [pow_succ']
      rw [Module.End.mul_apply, hT, linearMap_isSymmetric_pow hT n,
        ← Module.End.mul_apply, ← pow_succ]

/-- Single-step formula for `transferKernelD` on two states `s, s'` with the same class `κ`
and active step `c → c'` (uniquely determining `b_vec = leftPrime` and `a_vec = enteredPrime`). -/
lemma transferKernelD_eq_single_step {k h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {A B₀ : ℝ}
    {V_i : Fin k → ℝ} {L_val A₀ Y D : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (s s' : PhysState h P J A B₀) :
    transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s s' =
      let c := s.val.2.2
      let c' := s'.val.2.2
      let b_vec : Fin k → ℕ := fun i => leftPrime (c i) (c' i)
      let a_vec : Fin k → ℕ := fun i => enteredPrime (c i) (c' i)
      let d : ℕ := tupleProd (fun i => (c i).erase (b_vec i))
      if s.val.1 = s'.val.1 ∧ isActiveStep P c c' ∧
          D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 s.val.2.1 s'.val.2.1 then
        ((1 / (shimProd J : ℝ) * (1 / (∏ i : Fin k, V_i i)) * (D / (d : ℝ)) *
          (η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i)) : ℝ) : ℂ) *
          H_min L_val A₀ Y ψ₁ (det2 s.val.2.1 s'.val.2.1 / ((d : ℤ) * (h : ℤ)))
            ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
      else 0 := by
  dsimp only
  set u := s.val.2.1; set c := s.val.2.2
  set u' := s'.val.2.1; set c' := s'.val.2.2
  set b0 : Fin k → ℕ := fun i => leftPrime (c i) (c' i)
  set a0 : Fin k → ℕ := fun i => enteredPrime (c i) (c' i)
  set d0 : ℕ := tupleProd (fun i => (c i).erase (b0 i))
  unfold transferKernelD
  by_cases hκ : s.val.1 = s'.val.1
  · have hκn : ¬ s.val.1 ≠ s'.val.1 := not_not.mpr hκ
    rw [ite_eq_right hκn]
    simp only [hκ, true_and]
    have huniq : ∀ b_vec ∈ Fintype.piFinset c, ∀ a_vec ∈ Fintype.piFinset (fun i => P i \ c i),
        c' = (fun i => insert (a_vec i) ((c i).erase (b_vec i))) →
        b_vec = b0 ∧ a_vec = a0 ∧ isActiveStep P c c' := by
      intro b_vec hb a_vec ha hc'
      have hb' := Fintype.mem_piFinset.mp hb
      have ha' := Fintype.mem_piFinset.mp ha
      have hba : ∀ i, b_vec i = leftPrime (c i) (c' i) ∧ a_vec i = enteredPrime (c i) (c' i) := by
        intro i
        have hc'i := congrFun hc' i
        have hha := Finset.mem_sdiff.mp (ha' i)
        have hba_ne : a_vec i ≠ b_vec i := fun heq => hha.2 (heq ▸ hb' i)
        have hsdiff1 : c i \ c' i = {b_vec i} := by
          ext q; rw [Finset.mem_sdiff, Finset.mem_singleton, hc'i, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hqc, hnot⟩
            by_contra hqb
            exact hnot (Or.inr ⟨hqb, hqc⟩)
          · rintro rfl
            exact ⟨hb' i, by rintro (h | ⟨h, _⟩); exact hba_ne h.symm; exact h rfl⟩
        have hsdiff2 : c' i \ c i = {a_vec i} := by
          ext q; rw [Finset.mem_sdiff, Finset.mem_singleton, hc'i, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, hqc⟩, hnc⟩
            · rfl
            · exact absurd hqc hnc
          · rintro rfl
            exact ⟨Or.inl rfl, hha.2⟩
        unfold leftPrime enteredPrime
        rw [hsdiff1, hsdiff2]
        simp
      have hbeq : b_vec = b0 := funext fun i => (hba i).1
      have haeq : a_vec = a0 := funext fun i => (hba i).2
      refine ⟨hbeq, haeq, fun i => ?_⟩
      rw [← (hba i).1, ← (hba i).2]
      exact ⟨hb' i, ha' i, congrFun hc' i⟩
    by_cases hact : isActiveStep P c c'
    · have hb0_mem : b0 ∈ Fintype.piFinset c := Fintype.mem_piFinset.mpr fun i => (hact i).1
      have ha0_mem : a0 ∈ Fintype.piFinset (fun i => P i \ c i) :=
        Fintype.mem_piFinset.mpr fun i => (hact i).2.1
      have hc'_eq : c' = fun i => insert (a0 i) ((c i).erase (b0 i)) := funext fun i => (hact i).2.2
      simp only [hact, true_and]
      rw [Finset.sum_eq_single b0]
      · by_cases hcond : D ≤ (d0 : ℝ) ∧ (d0 : ℝ) < 2 * D ∧ ((d0 : ℤ) * (h : ℤ)) ∣ det2 u u'
        · simp only [d0, b0, u, u', c, c'] at hcond ⊢
          rw [ite_eq_left hcond, ite_eq_left hcond, Finset.sum_eq_single a0]
          · rw [ite_eq_left hc'_eq]; push_cast; ring
          · intro a_vec ha hne
            exact ite_eq_right fun hc' => hne (huniq b0 hb0_mem a_vec ha hc').2.1
          · intro hnot; exact absurd ha0_mem hnot
        · simp only [d0, b0, u, u', c, c'] at hcond ⊢
          rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
      · intro b_vec hb hne
        by_cases hcond : D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
            (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
            ((tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u u'
        · simp only [u, u', c] at hcond ⊢
          rw [ite_eq_left hcond, Finset.sum_eq_zero, mul_zero]
          intro a_vec ha
          exact ite_eq_right fun hc' => hne (huniq b_vec hb a_vec ha hc').1
        · simp only [u, u', c] at hcond ⊢
          exact ite_eq_right hcond
      · intro hnot; exact absurd hb0_mem hnot
    · simp only [hact, false_and, ↓reduceIte]
      rw [Finset.sum_eq_zero, mul_zero]
      intro b_vec hb
      by_cases hcond : D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
          (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
          ((tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u u'
      · simp only [u, u', c] at hcond ⊢
        rw [ite_eq_left hcond, Finset.sum_eq_zero, mul_zero]
        intro a_vec ha
        exact ite_eq_right fun hc' => hact (huniq b_vec hb a_vec ha hc').2.2
      · simp only [u, u', c] at hcond ⊢
        exact ite_eq_right hcond
  · simp only [hκ, ne_eq, not_false_eq_true, ↓reduceIte, false_and]

/-- **3C.1 Basepoint Trace Expansion**:
for ANY `v ∈ physVecsInBox h A B₀` (`A ≥ 2`, `B₀ ≥ 2`), let `B = mkReflectedBasis h v hv` and
`(s, t₀, r̃) = (v.1/A, v.2/B₀, B.rTilde)`. Then for `A_D = goodTransferOpD ... (isGoodPhysState ...)`,
`physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator v))` equals the sum of
`closedRelPathWeight ... w c` over all closed relative walks `(w, c)` inside `W_set = activeRelVecs s t₀ r̃ α_h B_w`
that satisfy `isValidClosedRelWalk` AND `∀ t, (tupleProd (c t) : ℤ) ∣ (B.Gplus.apply (w t)).1`! -/
lemma physMomentTerm_eq_sum_relWalks {k R h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i lam : Fin k → ℝ}
    {L_val A₀ Y D A B₀ C_psi : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hR : 1 ≤ R) (hY : 0 < Y) (hD : 0 < D) (hA : 2 ≤ A) (hB₀ : 2 ≤ B₀) (hC_psi : 0 ≤ C_psi)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_cop_h : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    {B_w : ℕ} (hBw : 16384 * C_psi * (R : ℝ) * D * Y ≤ (B_w : ℝ))
    {v : Vec2} (hv_mem : v ∈ physVecsInBox h A B₀) :
    let A_D := goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ (isGoodPhysState P J A B₀ V_i lam Y)
    let hv : IsPhysical h v := (Finset.mem_filter.mp hv_mem).2
    let B : ReflectedBasis h := mkReflectedBasis h v hv
    let s : ℝ := (v.1 : ℝ) / A
    let t₀ : ℝ := (v.2 : ℝ) / B₀
    let α_h : ℝ := (h : ℝ) / (A * B₀)
    let W_v : Finset Vec2 := activeRelVecs s t₀ B.rTilde α_h B_w
    ((physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A B₀ v)) : ℝ) : ℂ) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_v),
        ∑ c ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J),
          if isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde w c ∧
              (∀ t : Fin (2 * R + 1), ((tupleProd (c t) : ℕ) : ℤ) ∣ (B.Gplus.apply (w t)).1) then
            closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ w c
          else 0 := by
  intro A_D hv B s t₀ α_h W_v
  have hA_pos : 0 < A := by linarith
  have hB₀_pos : 0 < B₀ := by linarith
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hhZ_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh_pos
  have hhZ_ne : (h : ℤ) ≠ 0 := hhZ_pos.ne'
  set κ_v : (ZMod h)ˣ := (vecClass_isUnit hv).unit
  have hκ_val : (κ_v : ZMod h) = vecClass h B.v₀ B.hv₀ := by
    dsimp only [κ_v, B, mkReflectedBasis]; exact IsUnit.unit_spec _
  have hGplus_inj : Function.Injective B.Gplus.apply :=
    B.Gplus.apply_injective (by rw [B.Gplus_det]; exact hhZ_ne)
  -- Step 1: Convert `‖A_D^R u_v‖_κ²` to `⟨u_v, A_D^(2R) u_v⟩_κ` via self-adjointness!
  have hsymm : A_D.IsSymmetric := goodTransferOpD_isSymmetric h P J A B₀ V_i L_val A₀ Y D η_Y hψ_even _
  have hinner_eq :
      ((physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A B₀ v)) : ℝ) : ℂ) =
      physWeightedInner (kappaJHetero J V_i) (basepointIndicator h P J A B₀ v)
        ((A_D ^ (2 * R)) (basepointIndicator h P J A B₀ v)) := by
    rw [← physWeightedInner_self]
    unfold physWeightedInner
    congr 1
    rw [linearMap_isSymmetric_pow hsymm R, ← Module.End.mul_apply, ← pow_add, ← two_mul]
  rw [hinner_eq, physWeightedInner_eq_sum]
  set K_good : PhysState h P J A B₀ → PhysState h P J A B₀ → ℂ := fun s₁ s₂ =>
    if isGoodPhysState P J A B₀ V_i lam Y s₁ ∧ isGoodPhysState P J A B₀ V_i lam Y s₂ then
      transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s₁ s₂
    else 0
  have hAD_eq : A_D = kernelLinearMap K_good := goodTransferOpD_eq_kernelLinearMap P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ _
  rw [hAD_eq]
  -- Step 2: Expand `((kernelLinearMap K_good)^(2R) u_v) s₀` and collapse `∑ s₀`!
  have hsum_seq :
      ∑ s₀ : PhysState h P J A B₀,
        starRingEnd ℂ (basepointIndicator h P J A B₀ v s₀) *
          (((kernelLinearMap K_good) ^ (2 * R)) (basepointIndicator h P J A B₀ v)) s₀ =
      ∑ seq : Fin (2 * R + 1) → PhysState h P J A B₀,
        if (seq 0).val.1 = κ_v ∧ (seq 0).val.2.1 = v ∧
           (seq (Fin.last (2 * R))).val.1 = κ_v ∧ (seq (Fin.last (2 * R))).val.2.1 = v then
          ∏ t : Fin (2 * R), K_good (seq t.castSucc) (seq t.succ)
        else 0 := by
    simp_rw [kernelLinearMap_pow_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun seq _ => ?_
    rw [Finset.sum_eq_single (seq 0)]
    · rw [ite_eq_left rfl, basepointIndicator_apply, basepointIndicator_apply]
      simp only [hv, ↓reduceDIte]
      by_cases h0 : (seq 0).val.1 = κ_v ∧ (seq 0).val.2.1 = v <;>
        by_cases hL : (seq (Fin.last (2 * R))).val.1 = κ_v ∧ (seq (Fin.last (2 * R))).val.2.1 = v <;>
        simp [h0, hL, κ_v]
    · intro s₀ _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_seq, Finset.mul_sum]
  -- Step 3: Biject nonzero physical walks `seq` with valid relative walks `(w, c)`!
  have hs_bounds : 1 ≤ s ∧ s ≤ 16 := by
    have hbox := mem_physBox_iff.mp (Finset.mem_filter.mp hv_mem).1
    exact ⟨(one_le_div hA_pos).mpr hbox.1, (div_le_iff₀ hA_pos).mpr hbox.2.1⟩
  have hB_box_iff : ∀ w : Vec2,
      (IsLatticePrimitive h (κ_v : ZMod h) (B.Gplus.apply w) ∧ B.Gplus.apply w ∈ physBox A B₀) ↔
      isRelVecActive s t₀ B.rTilde α_h w := by
    intro w
    rw [hκ_val, B.isLatticePrimitive_Gplus_iff, mem_physBox_iff]
    have h1 : ((B.Gplus.apply w).1 : ℝ) = A * (s * tauPlusR B.rTilde w) := by
      rw [B.Gplus_fst_real]; dsimp only [s, ReflectedBasis.tauPlus, ReflectedBasis.rPlus, tauPlusR, B, mkReflectedBasis]
      field_simp [hA_pos.ne']
    have h2 : ((B.Gplus.apply w).2 : ℝ) = B₀ * (t₀ * tauPlusR B.rTilde w + α_h * ((w.2 : ℝ) / s)) := by
      rw [B.Gplus_snd_real]
      have hv1_ne : (B.v₀.1 : ℝ) ≠ 0 := by exact_mod_cast (show B.v₀.1 ≠ 0 by linarith [B.hv₀.2.2.2])
      dsimp only [s, t₀, α_h, ReflectedBasis.tauPlus, ReflectedBasis.rPlus, tauPlusR, B, mkReflectedBasis]
      field_simp [hA_pos.ne', hB₀_pos.ne', hv1_ne]
    rw [h1, h2]
    unfold isRelVecActive
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨ha1, ha2, hb1, hb2⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨ha1, ha2, hb1, hb2⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  let isNZSeq : (Fin (2 * R + 1) → PhysState h P J A B₀) → Prop := fun seq =>
    (seq 0).val.1 = κ_v ∧ (seq 0).val.2.1 = v ∧
    (seq (Fin.last (2 * R))).val.1 = κ_v ∧ (seq (Fin.last (2 * R))).val.2.1 = v ∧
    (∀ t : Fin (2 * R + 1), (seq t).val.1 = κ_v ∧ isGoodPhysState P J A B₀ V_i lam Y (seq t)) ∧
    (∀ t : Fin (2 * R),
      isActiveStep P (seq t.castSucc).val.2.2 (seq t.succ).val.2.2 ∧
      (let d := tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
          (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i)))
       D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧
       ((d : ℤ) * (h : ℤ)) ∣ det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 ∧
       |((det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤ C_psi * Y))
  have hLHS_filter :
      (∑ seq : Fin (2 * R + 1) → PhysState h P J A B₀,
        (kappaJHetero J V_i : ℂ) *
          if (seq 0).val.1 = κ_v ∧ (seq 0).val.2.1 = v ∧
             (seq (Fin.last (2 * R))).val.1 = κ_v ∧ (seq (Fin.last (2 * R))).val.2.1 = v then
            ∏ t : Fin (2 * R), K_good (seq t.castSucc) (seq t.succ)
          else 0) =
      ∑ seq ∈ Finset.univ.filter isNZSeq,
        (kappaJHetero J V_i : ℂ) * ∏ t : Fin (2 * R), K_good (seq t.castSucc) (seq t.succ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun seq _ => ?_
    by_cases hnz : isNZSeq seq
    · rw [ite_eq_left ⟨hnz.1, hnz.2.1, hnz.2.2.1, hnz.2.2.2.1⟩, ite_eq_left hnz]
    · rw [ite_eq_right hnz]
      split_ifs with hend
      · suffices h0 : ∏ t : Fin (2 * R), K_good (seq t.castSucc) (seq t.succ) = 0 by rw [h0, mul_zero]
        by_contra hprod_ne
        have hstep_ne : ∀ t : Fin (2 * R), K_good (seq t.castSucc) (seq t.succ) ≠ 0 :=
          fun t => Finset.prod_ne_zero_iff.mp hprod_ne t (Finset.mem_univ t)
        have hgood_t : ∀ t : Fin (2 * R),
            isGoodPhysState P J A B₀ V_i lam Y (seq t.castSucc) ∧
            isGoodPhysState P J A B₀ V_i lam Y (seq t.succ) ∧
            (seq t.castSucc).val.1 = (seq t.succ).val.1 ∧
            isActiveStep P (seq t.castSucc).val.2.2 (seq t.succ).val.2.2 ∧
            (let d := tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
                (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i)))
             D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧
             ((d : ℤ) * (h : ℤ)) ∣ det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 ∧
             |((det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤ C_psi * Y) := by
          intro t
          have ht := hstep_ne t
          dsimp only [K_good] at ht
          have hg : isGoodPhysState P J A B₀ V_i lam Y (seq t.castSucc) ∧
              isGoodPhysState P J A B₀ V_i lam Y (seq t.succ) := by
            by_contra hnot; exact ht (ite_eq_right hnot)
          rw [ite_eq_left hg, transferKernelD_eq_single_step] at ht
          have hc : (seq t.castSucc).val.1 = (seq t.succ).val.1 ∧
              isActiveStep P (seq t.castSucc).val.2.2 (seq t.succ).val.2.2 ∧
              D ≤ (tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
                (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i))) : ℝ) ∧
              (tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
                (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i))) : ℝ) < 2 * D ∧
              ((tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
                (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i))) : ℤ) * (h : ℤ)) ∣
                det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 := by
            by_contra hnot; exact ht (ite_eq_right hnot)
          rw [ite_eq_left hc] at ht
          have hH_le : |((det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 /
              ((tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
                (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i))) : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤
              C_psi * Y := by
            by_contra hgt
            push Not at hgt
            exact ht (by rw [H_min_eq_zero_of_abs_gt hY hψ_supp hgt, mul_zero])
          exact ⟨hg.1, hg.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hH_le⟩
        have hcls_all : ∀ t : Fin (2 * R + 1), (seq t).val.1 = κ_v := fun t => by
          induction t using Fin.induction with
          | zero => exact hend.1
          | succ t ih => exact (hgood_t t).2.2.1.symm.trans ih
        have hgood_all : ∀ t : Fin (2 * R + 1), isGoodPhysState P J A B₀ V_i lam Y (seq t) := fun t => by
          cases t using Fin.cases with
          | zero => exact (hgood_t ⟨0, by omega⟩).1
          | succ t => exact (hgood_t t).2.1
        exact hnz ⟨hend.1, hend.2.1, hend.2.2.1, hend.2.2.2, fun t => ⟨hcls_all t, hgood_all t⟩,
          fun t => (hgood_t t).2.2.2⟩
      · rw [mul_zero]
  rw [hLHS_filter]
  -- Filter the RHS identically to include the `|det2 / d| ≤ C_psi * Y` support condition.
  let isNZRel : ((Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ)) → Prop := fun wc =>
    isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde wc.1 wc.2 ∧
    (∀ t : Fin (2 * R + 1), ((tupleProd (wc.2 t) : ℕ) : ℤ) ∣ (B.Gplus.apply (wc.1 t)).1) ∧
    (∀ t : Fin (2 * R),
      let d := tupleProd (fun i => (wc.2 t.castSucc i).erase (leftPrime (wc.2 t.castSucc i) (wc.2 t.succ i)))
      |((det2 (wc.1 t.castSucc) (wc.1 t.succ) / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y)
  have hRHS_filter :
      (∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_v),
        ∑ c ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J),
          if isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde w c ∧
              (∀ t : Fin (2 * R + 1), ((tupleProd (c t) : ℕ) : ℤ) ∣ (B.Gplus.apply (w t)).1) then
            closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ w c
          else 0) =
      ∑ wc ∈ ((Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_v)) ×ˢ
          (Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J))).filter isNZRel,
        closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ wc.1 wc.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde w c ∧
        (∀ t : Fin (2 * R + 1), ((tupleProd (c t) : ℕ) : ℤ) ∣ (B.Gplus.apply (w t)).1)
    · by_cases h2 : ∀ t : Fin (2 * R),
          |((det2 (w t.castSucc) (w t.succ) /
            (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ) : ℤ) : ℝ)| ≤
            C_psi * Y
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2.2)]
        push Not at h2
        obtain ⟨t₀, ht₀⟩ := h2
        unfold closedRelPathWeight
        dsimp only
        have hzero : ∏ t : Fin (2 * R),
            (((1 / (shimProd J : ℝ) * (1 / ∏ i : Fin k, V_i i) *
              (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
              (η_Y (∏ i, enteredPrime (c t.castSucc i) (c t.succ i)) *
                η_Y (∏ i, leftPrime (c t.castSucc i) (c t.succ i))) : ℝ) : ℂ) *
              H_min L_val A₀ Y ψ₁
                (det2 (w t.castSucc) (w t.succ) /
                  (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
                ((∏ i, enteredPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)
                ((∏ i, leftPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t₀) (by rw [H_min_eq_zero_of_abs_gt hY hψ_supp ht₀, mul_zero])
        rw [hzero, mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  rw [hRHS_filter]
  -- Extract unique `G^+` preimage on `classLattice h (vecClass h B.v₀ B.hv₀)`.
  let toRel : Vec2 → Vec2 := fun u =>
    if hu : u ∈ classLattice h (vecClass h B.v₀ B.hv₀) then
      (B.exists_Gplus_eq_of_mem_classLattice hu).choose
    else (0, 0)
  have htoRel_spec : ∀ {u : Vec2}, u ∈ classLattice h (vecClass h B.v₀ B.hv₀) →
      B.Gplus.apply (toRel u) = u := fun hu => by
    dsimp only [toRel]; rw [dite_eq_left hu]; exact (B.exists_Gplus_eq_of_mem_classLattice hu).choose_spec.1
  have htoRel_Gplus : ∀ w : Vec2, toRel (B.Gplus.apply w) = w := fun w =>
    hGplus_inj (htoRel_spec (B.Gplus_mem_classLattice w))
  -- Exact bijection between `Finset.univ.filter isNZSeq` and `(...).filter isNZRel`!
  refine Finset.sum_bij
    (fun seq _ => (fun t => toRel (seq t).val.2.1, fun t => (seq t).val.2.2)) ?_ ?_ ?_ ?_
  · -- Maps into filtered RHS.
    intro seq hseq
    have hnz : isNZSeq seq := (Finset.mem_filter.mp hseq).2
    let w : Fin (2 * R + 1) → Vec2 := fun t => toRel (seq t).val.2.1
    let c : Fin (2 * R + 1) → Fin k → Finset ℕ := fun t => (seq t).val.2.2
    have hseq_props : ∀ t : Fin (2 * R + 1),
        (seq t).val.2.1 ∈ physBox A B₀ ∧ c t ∈ activeTuples P J ∧
        IsLatticePrimitive h (κ_v : ZMod h) (seq t).val.2.1 ∧
        ((tupleProd (c t) : ℕ) : ℤ) ∣ (seq t).val.2.1.1 := by
      intro t
      have hp := (seq t).property
      unfold physStateFinset at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rw [(hnz.2.2.2.2.1 t).1] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
    have hGw : ∀ t : Fin (2 * R + 1), B.Gplus.apply (w t) = (seq t).val.2.1 := fun t =>
      htoRel_spec (hκ_val ▸ (hseq_props t).2.2.1.1)
    have hw_act : ∀ t : Fin (2 * R + 1), isRelVecActive s t₀ B.rTilde α_h (w t) := fun t =>
      (hB_box_iff (w t)).mp (by rw [hGw t]; exact ⟨(hseq_props t).2.2.1, (hseq_props t).1⟩)
    have hw_prim : ∀ t : Fin (2 * R + 1), IsPrimitive (w t) := fun t => (hw_act t).1
    have hw_tau : ∀ t : Fin (2 * R + 1), (1 : ℝ) / 16 ≤ tauPlusR B.rTilde (w t) ∧ tauPlusR B.rTilde (w t) ≤ 16 :=
      fun t => isRelVecActive_tau_bounds hs_bounds.1 hs_bounds.2 (hw_act t)
    have hw0 : w 0 = (1, 0) := hGplus_inj (by rw [hGw 0, hnz.2.1, B.Gplus_e1]; rfl)
    have hwL : w (Fin.last (2 * R)) = (1, 0) :=
      hGplus_inj (by rw [hGw (Fin.last (2 * R)), hnz.2.2.2.1, B.Gplus_e1]; rfl)
    have hstep_rel : ∀ t : Fin (2 * R),
        isActiveStep P (c t.castSucc) (c t.succ) ∧
        (let d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
         D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 (w t.castSucc) (w t.succ) ∧
         |((det2 (w t.castSucc) (w t.succ) / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y) := by
      intro t
      have hst := hnz.2.2.2.2.2 t
      set d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
      have hdet_eq : det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 =
          (h : ℤ) * det2 (w t.castSucc) (w t.succ) := by
        rw [← hGw t.castSucc, ← hGw t.succ, B.Gplus.det2_apply, B.Gplus_det]
      have hdvd_dh : ((d : ℤ) * (h : ℤ)) ∣ (h : ℤ) * det2 (w t.castSucc) (w t.succ) := by
        rw [← hdet_eq]; exact hst.2.2.2.1
      have hdvd_d : (d : ℤ) ∣ det2 (w t.castSucc) (w t.succ) := by
        obtain ⟨q, hq⟩ := hdvd_dh
        refine ⟨q, mul_left_cancel₀ hhZ_ne ?_⟩
        linarith
      have hdiv_eq : det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 / ((d : ℤ) * (h : ℤ)) =
          det2 (w t.castSucc) (w t.succ) / (d : ℤ) := by
        rw [hdet_eq, mul_comm (d : ℤ) (h : ℤ), Int.mul_ediv_mul_of_pos _ _ hhZ_pos]
      refine ⟨hst.1, hst.2.1, hst.2.2.1, hdvd_d, ?_⟩
      rw [← hdiv_eq]; exact hst.2.2.2.2
    have hdet_bd : ∀ t : Fin (2 * R), |(det2 (w t.castSucc) (w t.succ) : ℝ)| ≤ 2 * C_psi * D * Y := by
      intro t
      have hst := hstep_rel t
      set d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
      have hmul : det2 (w t.castSucc) (w t.succ) = (d : ℤ) * (det2 (w t.castSucc) (w t.succ) / (d : ℤ)) :=
        (Int.mul_ediv_cancel' hst.2.2.2.1).symm
      rw [hmul, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      calc (d : ℝ) * |((det2 (w t.castSucc) (w t.succ) / (d : ℤ) : ℤ) : ℝ)|
          ≤ (2 * D) * (C_psi * Y) := mul_le_mul hst.2.2.1.le hst.2.2.2.2 (abs_nonneg _) (by positivity)
        _ = 2 * C_psi * D * Y := by ring
    have htele := telescoping_walk_snd_bound B.rTilde_mem_Ioo.1.le B.rTilde_mem_Ioo.2.le
      (by positivity) w hw0 hw_tau hdet_bd
    have hw_mem_Wv : ∀ t : Fin (2 * R + 1), w t ∈ W_v := by
      intro t
      have htb := htele t
      have ht_le : (t.val : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast Nat.le_of_lt_succ t.isLt
      have h4096 : 4096 * (t.val : ℝ) * (2 * C_psi * D * Y) ≤ (B_w : ℝ) := by
        calc 4096 * (t.val : ℝ) * (2 * C_psi * D * Y)
            ≤ 4096 * (2 * (R : ℝ)) * (2 * C_psi * D * Y) := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by norm_num)) (by positivity)
          _ = 16384 * C_psi * (R : ℝ) * D * Y := by ring
          _ ≤ (B_w : ℝ) := hBw
      have hw2_Z : -(B_w : ℤ) ≤ (w t).2 ∧ (w t).2 ≤ (B_w : ℤ) := by
        have hR : |((w t).2 : ℝ)| ≤ (B_w : ℝ) := htb.1.trans h4096
        rw [abs_le] at hR
        exact ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2⟩
      have hw1_Z : -(B_w : ℤ) - 16 ≤ (w t).1 ∧ (w t).1 ≤ (B_w : ℤ) + 16 := by
        have hR : |((w t).1 : ℝ)| ≤ (B_w : ℝ) + 16 := by linarith [htb.2]
        rw [abs_le] at hR
        have hL : ((-(B_w : ℤ) - 16 : ℤ) : ℝ) ≤ ((w t).1 : ℝ) := by push_cast; linarith
        exact ⟨Int.cast_le.mp hL, by exact_mod_cast hR.2⟩
      unfold W_v activeRelVecs
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hw1_Z, Finset.mem_Icc.mpr hw2_Z⟩, hw_act t⟩
    have hgood_rel : ∀ t : Fin (2 * R + 1),
        isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) B.rTilde) := fun t => by
      have htau_ne : tauPlusR B.rTilde (w t) ≠ 0 := by linarith [(hw_tau t).1]
      exact (isGoodPhysState_Gplus_iff P J A B₀ V_i lam Y B (hw_prim t) (det2_bezoutComp (hw_prim t))
        htau_ne (seq t) (by rw [(hnz.2.2.2.2.1 t).1, hκ_val]) (hGw t).symm).mp (hnz.2.2.2.2.1 t).2
    have hline_cons : ∀ (i : Fin k) (p : ℕ) (t₁ t₂ : Fin (2 * R + 1)),
        p ∈ c t₁ i → p ∈ c t₂ i → lineCode p (w t₁) = lineCode p (w t₂) := by
      intro i p t₁ t₂ hp1 hp2
      have hc1_sub : c t₁ i ⊆ P i := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hseq_props t₁).2.1 i)).1
      have hp_pr : p.Prime := hP_prime i p (hc1_sub hp1)
      have hp_ndvd : ¬ p ∣ h := fun hd => hp_pr.not_dvd_one ((hP_cop_h i p (hc1_sub hp1)) ▸ Nat.dvd_gcd dvd_rfl hd)
      have hdvd1 : (p : ℤ) ∣ (B.Gplus.apply (w t₁)).1 := by
        rw [hGw t₁]
        exact dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (Finset.dvd_prod_of_mem id hp1)
          (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ c t₁ j, q) (Finset.mem_univ i)))) (hseq_props t₁).2.2.2
      have hdvd2 : (p : ℤ) ∣ (B.Gplus.apply (w t₂)).1 := by
        rw [hGw t₂]
        exact dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (Finset.dvd_prod_of_mem id hp2)
          (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ c t₂ j, q) (Finset.mem_univ i)))) (hseq_props t₂).2.2.2
      rw [lineCode_eq_iff_lineOfVec_eq hp_pr]
      exact (prime_dvd_Gplus_fst_iff_lineOfVec_eq B hp_pr hp_ndvd (hw_prim t₁) (hw_prim t₂) hdvd1).mp hdvd2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hw_mem_Wv,
      Fintype.mem_piFinset.mpr fun t => (hseq_props t).2.1⟩, ?_⟩
    refine ⟨⟨hw0, hwL, fun t => ⟨hw_mem_Wv t, (hseq_props t).2.1, hgood_rel t⟩,
      fun t => ⟨(hstep_rel t).1, (hstep_rel t).2.1, (hstep_rel t).2.2.1, (hstep_rel t).2.2.2.1⟩,
      hline_cons⟩, fun t => by rw [hGw t]; exact (hseq_props t).2.2.2, fun t => (hstep_rel t).2.2.2.2⟩
  · -- Injectivity.
    intro seq₁ hseq₁ seq₂ hseq₂ heq
    have hnz₁ := (Finset.mem_filter.mp hseq₁).2
    have hnz₂ := (Finset.mem_filter.mp hseq₂).2
    funext t
    apply Subtype.ext
    have hw_eq : toRel (seq₁ t).val.2.1 = toRel (seq₂ t).val.2.1 := congrFun (congrArg Prod.fst heq) t
    have hc_eq : (seq₁ t).val.2.2 = (seq₂ t).val.2.2 := congrFun (congrArg Prod.snd heq) t
    have hcls₁ : (seq₁ t).val.1 = κ_v := (hnz₁.2.2.2.2.1 t).1
    have hcls₂ : (seq₂ t).val.1 = κ_v := (hnz₂.2.2.2.2.1 t).1
    have hlat₁ : (seq₁ t).val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
      have hp := (Finset.mem_filter.mp (seq₁ t).property).2.1.1; rwa [hcls₁, hκ_val] at hp
    have hlat₂ : (seq₂ t).val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
      have hp := (Finset.mem_filter.mp (seq₂ t).property).2.1.1; rwa [hcls₂, hκ_val] at hp
    have hu_eq : (seq₁ t).val.2.1 = (seq₂ t).val.2.1 := by
      rw [← htoRel_spec hlat₁, ← htoRel_spec hlat₂, hw_eq]
    exact Prod.ext (hcls₁.trans hcls₂.symm) (Prod.ext hu_eq hc_eq)
  · -- Surjectivity.
    rintro ⟨w, c⟩ hwc
    have hnz := (Finset.mem_filter.mp hwc).2
    have hval := hnz.1
    have hdiv := hnz.2.1
    have hsupp := hnz.2.2
    have hmem_state : ∀ t : Fin (2 * R + 1),
        (κ_v, B.Gplus.apply (w t), c t) ∈ physStateFinset h P J A B₀ := by
      intro t
      have hw_act : isRelVecActive s t₀ B.rTilde α_h (w t) :=
        (Finset.mem_filter.mp (hval.2.2.1 t).1).2
      have hbox := (hB_box_iff (w t)).mpr hw_act
      unfold physStateFinset
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨hbox.2, (hval.2.2.1 t).2.1⟩⟩, hbox.1, hdiv t⟩
    let seq : Fin (2 * R + 1) → PhysState h P J A B₀ := fun t => ⟨(κ_v, B.Gplus.apply (w t), c t), hmem_state t⟩
    refine ⟨seq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h0u : (seq 0).val.2.1 = v := by
        dsimp only [seq]; rw [show w 0 = (1, 0) from hval.1, B.Gplus_e1]; rfl
      have hLu : (seq (Fin.last (2 * R))).val.2.1 = v := by
        dsimp only [seq]; rw [show w (Fin.last (2 * R)) = (1, 0) from hval.2.1, B.Gplus_e1]; rfl
      have hgood_all : ∀ t : Fin (2 * R + 1), isGoodPhysState P J A B₀ V_i lam Y (seq t) := fun t => by
        have hw_act : isRelVecActive s t₀ B.rTilde α_h (w t) :=
          (Finset.mem_filter.mp (hval.2.2.1 t).1).2
        have htau := isRelVecActive_tau_bounds hs_bounds.1 hs_bounds.2 hw_act
        exact (isGoodPhysState_Gplus_iff P J A B₀ V_i lam Y B hw_act.1 (det2_bezoutComp hw_act.1)
          (by linarith [htau.1]) (seq t) hκ_val rfl).mpr (hval.2.2.1 t).2.2
      refine ⟨rfl, h0u, rfl, hLu, fun t => ⟨rfl, hgood_all t⟩, fun t => ?_⟩
      have hst := hval.2.2.2.1 t
      set d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
      have hdet_eq : det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 =
          (h : ℤ) * det2 (w t.castSucc) (w t.succ) := by
        dsimp only [seq]; rw [B.Gplus.det2_apply, B.Gplus_det]
      have hdvd_dh : ((d : ℤ) * (h : ℤ)) ∣ det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 := by
        rw [hdet_eq, mul_comm (d : ℤ) (h : ℤ)]
        exact mul_dvd_mul_left (h : ℤ) hst.2.2.2
      have hdiv_eq : det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 / ((d : ℤ) * (h : ℤ)) =
          det2 (w t.castSucc) (w t.succ) / (d : ℤ) := by
        rw [hdet_eq, mul_comm (d : ℤ) (h : ℤ), Int.mul_ediv_mul_of_pos _ _ hhZ_pos]
      refine ⟨hst.1, hst.2.1, hst.2.2.1, hdvd_dh, ?_⟩
      rw [hdiv_eq]; exact hsupp t
    · exact Prod.ext (funext fun t => htoRel_Gplus (w t)) rfl
  · -- Termwise equality.
    intro seq hseq
    have hnz := (Finset.mem_filter.mp hseq).2
    unfold closedRelPathWeight
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [K_good]
    rw [ite_eq_left ⟨(hnz.2.2.2.2.1 t.castSucc).2, (hnz.2.2.2.2.1 t.succ).2⟩, transferKernelD_eq_single_step]
    have hst := hnz.2.2.2.2.2 t
    have hcls : (seq t.castSucc).val.1 = (seq t.succ).val.1 :=
      (hnz.2.2.2.2.1 t.castSucc).1.trans (hnz.2.2.2.2.1 t.succ).1.symm
    rw [ite_eq_left ⟨hcls, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩]
    have hlat1 : (seq t.castSucc).val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
      have hp := (Finset.mem_filter.mp (seq t.castSucc).property).2.1.1
      rwa [(hnz.2.2.2.2.1 t.castSucc).1, hκ_val] at hp
    have hlat2 : (seq t.succ).val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
      have hp := (Finset.mem_filter.mp (seq t.succ).property).2.1.1
      rwa [(hnz.2.2.2.2.1 t.succ).1, hκ_val] at hp
    have hdet_eq : det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 =
        (h : ℤ) * det2 (toRel (seq t.castSucc).val.2.1) (toRel (seq t.succ).val.2.1) := by
      conv_lhs => rw [← htoRel_spec hlat1, ← htoRel_spec hlat2]
      rw [B.Gplus.det2_apply, B.Gplus_det]
    set d := tupleProd (fun i => ((seq t.castSucc).val.2.2 i).erase
      (leftPrime ((seq t.castSucc).val.2.2 i) ((seq t.succ).val.2.2 i)))
    have hdiv_eq : det2 (seq t.castSucc).val.2.1 (seq t.succ).val.2.1 / ((d : ℤ) * (h : ℤ)) =
        det2 (toRel (seq t.castSucc).val.2.1) (toRel (seq t.succ).val.2.1) / (d : ℤ) := by
      rw [hdet_eq, mul_comm (d : ℤ) (h : ℤ), Int.mul_ediv_mul_of_pos _ _ hhZ_pos]
    rw [hdiv_eq]

/-! ### 3C.2 General `n`-Step Prescribed Mod-`p` Lines & `pathBasepoints` Equivalence -/

/-- All distinct primes appearing in any window along a tuple sequence `c : Fin (n + 1) → Fin k → Finset ℕ`. -/
def pathPrimesFinset {k n : ℕ} (c : Fin (n + 1) → Fin k → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun i : Fin k => pathVisitedPrimes c i

/-- Squarefree product `S_path(c)` of all distinct primes appearing along `c`. -/
def pathPrimeProd {k n : ℕ} (c : Fin (n + 1) → Fin k → Finset ℕ) : ℕ :=
  ∏ p ∈ pathPrimesFinset c, p

lemma mem_pathPrimesFinset_iff {k n : ℕ} (c : Fin (n + 1) → Fin k → Finset ℕ) (p : ℕ) :
    p ∈ pathPrimesFinset c ↔ ∃ (t : Fin (n + 1)) (i : Fin k), p ∈ c t i := by
  unfold pathPrimesFinset pathVisitedPrimes
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, t, h⟩ => ⟨t, i, h⟩, fun ⟨t, i, h⟩ => ⟨i, t, h⟩⟩

lemma pathPrimesFinset_prime {k n : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {c : Fin (n + 1) → Fin k → Finset ℕ} (hc_sub : ∀ t i, c t i ⊆ P i) :
    ∀ p ∈ pathPrimesFinset c, p.Prime := by
  intro p hp
  obtain ⟨t, i, hmem⟩ := (mem_pathPrimesFinset_iff c p).mp hp
  exact hP_prime i p (hc_sub t i hmem)

lemma pathPrimeProd_squarefree {k n : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {c : Fin (n + 1) → Fin k → Finset ℕ} (hc_sub : ∀ t i, c t i ⊆ P i) :
    Squarefree (pathPrimeProd c) := by
  unfold pathPrimeProd
  have hpr := pathPrimesFinset_prime hP_prime hc_sub
  generalize pathPrimesFinset c = S at hpr ⊢
  induction S using Finset.induction with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq := hpr q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun h => hqs (h ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih fun p hp => hpr p (Finset.mem_insert_of_mem hp)⟩

lemma pathPrimeProd_primeFactors {k n : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {c : Fin (n + 1) → Fin k → Finset ℕ} (hc_sub : ∀ t i, c t i ⊆ P i) :
    (pathPrimeProd c).primeFactors = pathPrimesFinset c := by
  have hpr := pathPrimesFinset_prime hP_prime hc_sub
  have hne : pathPrimeProd c ≠ 0 :=
    (Finset.prod_pos fun p hp => (hpr p hp).pos).ne'
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (hpr q hq)).mp hpq ▸ hq
  · intro hp
    exact ⟨hpr p hp, Finset.dvd_prod_of_mem id hp, hne⟩

lemma pathPrimeProd_coprime {k n h : ℕ} {P : Fin k → Finset ℕ}
    (hP_cop : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    {c : Fin (n + 1) → Fin k → Finset ℕ} (hc_sub : ∀ t i, c t i ⊆ P i) :
    Nat.Coprime (pathPrimeProd c) h := by
  unfold pathPrimeProd
  refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
  obtain ⟨t, i, hmem⟩ := (mem_pathPrimesFinset_iff c p).mp hp
  exact hP_cop i p (hc_sub t i hmem)

lemma pathPrimeProd_euler_eq {k n : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {c : Fin (n + 1) → Fin k → Finset ℕ} (hc_sub : ∀ t i, c t i ⊆ P i) :
    (∏ p ∈ (pathPrimeProd c).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) =
      ∏ i : Fin k, ∏ p ∈ pathVisitedPrimes c i, (1 : ℝ) / ((p : ℝ) + 1) := by
  rw [pathPrimeProd_primeFactors hP_prime hc_sub]
  unfold pathPrimesFinset
  refine Finset.prod_biUnion fun i _ j _ hij => ?_
  refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
  obtain ⟨t₁, _, h1⟩ := Finset.mem_biUnion.mp hpi
  obtain ⟨t₂, _, h2⟩ := Finset.mem_biUnion.mp hpj
  exact Finset.disjoint_left.mp (hP_disj i j hij) (hc_sub t₁ i h1) (hc_sub t₂ j h2)

/-- Chosen witness relative vector `w t` at which prime `p` appears along `(w, c)`. -/
noncomputable def pathWitnessVec {k n : ℕ} (w : Fin (n + 1) → Vec2)
    (c : Fin (n + 1) → Fin k → Finset ℕ) (p : ℕ) : Vec2 :=
  if hex : ∃ (t : Fin (n + 1)) (i : Fin k), p ∈ c t i then w hex.choose else (1, 0)

/-- Line coefficient `a_p = w_2` in `(w_1 + w_2) * u ≡ w_2 * w_r (mod p)`. -/
noncomputable def pathLineAP {k n : ℕ} (w : Fin (n + 1) → Vec2)
    (c : Fin (n + 1) → Fin k → Finset ℕ) (p : ℕ) : ℤ :=
  (pathWitnessVec w c p).2

/-- Line coefficient `b_p = w_1 + w_2` in `(w_1 + w_2) * u ≡ w_2 * w_r (mod p)`. -/
noncomputable def pathLineBP {k n : ℕ} (w : Fin (n + 1) → Vec2)
    (c : Fin (n + 1) → Fin k → Finset ℕ) (p : ℕ) : ℤ :=
  (pathWitnessVec w c p).1 + (pathWitnessVec w c p).2

/-- Vertical-line prime factor product `S₀(w, c)` (`a_p ≡ 0 (mod p)`). -/
noncomputable def pathS0 {k n : ℕ} (w : Fin (n + 1) → Vec2)
    (c : Fin (n + 1) → Fin k → Finset ℕ) : ℕ :=
  ∏ p ∈ (pathPrimeProd c).primeFactors.filter (fun p => (pathLineAP w c p : ZMod p) = 0), p

/-- Non-vertical-line prime factor product `S₂(w, c)` (`a_p ≢ 0 (mod p)`). -/
noncomputable def pathS2 {k n : ℕ} (w : Fin (n + 1) → Vec2)
    (c : Fin (n + 1) → Fin k → Finset ℕ) : ℕ :=
  ∏ p ∈ (pathPrimeProd c).primeFactors.filter (fun p => (pathLineAP w c p : ZMod p) ≠ 0), p

/-- CRT line slope `l_crt(w, c)` solving `a_p * l_crt ≡ b_p (mod p)` for all `p ∣ S₂(w, c)`. -/
noncomputable def pathLCrt {k n : ℕ} (w : Fin (n + 1) → Vec2)
    (c : Fin (n + 1) → Fin k → Finset ℕ) : ℤ :=
  (lemmaP_exists_line_crt (S := pathPrimeProd c) (pathLineAP w c) (pathLineBP w c)).choose

lemma pathS0_mul_pathS2 {k n : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {w : Fin (n + 1) → Vec2} {c : Fin (n + 1) → Fin k → Finset ℕ}
    (hc_sub : ∀ t i, c t i ⊆ P i) :
    pathPrimeProd c = pathS0 w c * pathS2 w c := by
  unfold pathS0 pathS2
  rw [Finset.prod_filter_mul_prod_filter_not,
    Nat.prod_primeFactors_of_squarefree (pathPrimeProd_squarefree hP_prime hc_sub)]

lemma pathS0_coprime_pathS2 {k n : ℕ} {P : Fin k → Finset ℕ}
    (_hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {w : Fin (n + 1) → Vec2} {c : Fin (n + 1) → Fin k → Finset ℕ}
    (_hc_sub : ∀ t i, c t i ⊆ P i) :
    Nat.Coprime (pathS0 w c) (pathS2 w c) := by
  unfold pathS0 pathS2
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp'.1)
    (Nat.prime_of_mem_primeFactors hq'.1)).mpr fun heq => hq'.2 (heq ▸ hp'.2)

/-- Exact correspondence between `(u, v) ∈ basepointSet h` inside `[A, 16 A] × [B₀, 2 B₀]`
and `((u : ℤ), (v : ℤ)) ∈ physVecsInBox h A B₀`. -/
lemma mem_physVecsInBox_of_basepoint {h : ℕ} {A B₀ : ℝ} (hA : 2 ≤ A) (hB₀ : 2 ≤ B₀)
    {uv : ℕ × ℕ} :
    (((uv.1 : ℤ), (uv.2 : ℤ)) ∈ physVecsInBox h A B₀) ↔
      (uv ∈ basepointSet h ∧ (uv.1 : ℝ) / A ∈ Set.Icc (1 : ℝ) 16 ∧
       (uv.2 : ℝ) / B₀ ∈ Set.Icc (1 : ℝ) 2) := by
  have hA_pos : 0 < A := by linarith
  have hB₀_pos : 0 < B₀ := by linarith
  unfold physVecsInBox
  rw [Finset.mem_filter, mem_physBox_iff]
  unfold basepointSet IsPhysical IsPrimitive
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Int.cast_natCast,
    one_le_div hA_pos, div_le_iff₀ hA_pos, one_le_div hB₀_pos, div_le_iff₀ hB₀_pos,
    Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨⟨ha1, ha2, hb1, hb2⟩, hprim, hcu, hcv, hu2⟩
    have hu_nat : 2 ≤ uv.1 := by exact_mod_cast hu2
    have hv_nat : 1 ≤ uv.2 := by
      have : (1 : ℝ) ≤ (uv.2 : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨⟨hu_nat, hv_nat, hprim, hcu, hcv⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  · rintro ⟨⟨hu2, _, hprim, hcu, hcv⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
    exact ⟨⟨ha1, ha2, hb1, hb2⟩, hprim, hcu, hcv, by exact_mod_cast hu2⟩

/-- **Exact General `n`-Step `pathBasepoints` Equivalence**:
for any primitive, line-consistent walk `(w, c)` of length `n` (`c t i ⊆ P i`, primes coprime to `h`),
a physical basepoint `uv = (u, v) ∈ basepointSet h` inside `[A, 16 A] × [B₀, 2 B₀]` satisfies
`∀ t, (tupleProd (c t) : ℤ) ∣ (B.Gplus.apply (w t)).1` (for `B = mkReflectedBasis h (u, v) hv`)
**if and only if** `uv ∈ pathBasepoints h (pathS0 w c) (pathS2 w c) (pathLCrt w c) A B₀`! -/
lemma mem_pathBasepoints_iff_divisible {k n h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {A B₀ : ℝ} (hA : 2 ≤ A) (hB₀ : 2 ≤ B₀)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_cop : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    {w : Fin (n + 1) → Vec2} {c : Fin (n + 1) → Fin k → Finset ℕ}
    (hw_prim : ∀ t : Fin (n + 1), IsPrimitive (w t))
    (hc_sub : ∀ t i, c t i ⊆ P i)
    (hline_cons : ∀ (i : Fin k) (p : ℕ) (t₁ t₂ : Fin (n + 1)),
      p ∈ c t₁ i → p ∈ c t₂ i → lineCode p (w t₁) = lineCode p (w t₂))
    {uv : ℕ × ℕ} (huv_box : ((uv.1 : ℤ), (uv.2 : ℤ)) ∈ physVecsInBox h A B₀) :
    let hv : IsPhysical h ((uv.1 : ℤ), (uv.2 : ℤ)) := (Finset.mem_filter.mp huv_box).2
    let B : ReflectedBasis h := mkReflectedBasis h ((uv.1 : ℤ), (uv.2 : ℤ)) hv
    uv ∈ pathBasepoints h (pathS0 w c) (pathS2 w c) (pathLCrt w c) A B₀ ↔
      ∀ t : Fin (n + 1), ((tupleProd (c t) : ℕ) : ℤ) ∣ (B.Gplus.apply (w t)).1 := by
  intro hv B
  have hbase := (mem_physVecsInBox_of_basepoint hA hB₀).mp huv_box
  have huv_set : uv ∈ basepointSet h := hbase.1
  have hB_wr : B.wr = (w_r h uv.1 uv.2 : ℤ) := (lemmaP_reflectedBasis_eq huv_set B rfl).1
  have hwr_Ico : (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    have hu_pos : (0 : ℝ) < (uv.1 : ℝ) := by exact_mod_cast (show 0 < uv.1 by linarith [huv_set.1])
    exact ⟨by positivity, (div_lt_one hu_pos).mpr (by exact_mod_cast w_r_lt_u huv_set.1)⟩
  have hS_sqf := pathPrimeProd_squarefree hP_prime hc_sub
  have hS_pf := pathPrimeProd_primeFactors hP_prime hc_sub
  have hnondeg : ∀ p ∈ (pathPrimeProd c).primeFactors,
      (pathLineAP w c p : ZMod p) ≠ 0 ∨ (pathLineBP w c p : ZMod p) ≠ 0 := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hw_wit : IsPrimitive (pathWitnessVec w c p) := by
      unfold pathWitnessVec
      split_ifs with hex
      · exact hw_prim hex.choose
      · unfold IsPrimitive; decide
    unfold pathLineAP pathLineBP
    push_cast
    rcases primitive_not_both_zero_mod hp_pr hw_wit with h1 | h2
    · by_cases h2' : ((pathWitnessVec w c p).2 : ZMod p) = 0
      · right; rw [h2', add_zero]; exact h1
      · exact Or.inl h2'
    · exact Or.inl h2
  have hl_spec : ∀ p ∈ (pathPrimeProd c).primeFactors, (pathLineAP w c p : ZMod p) ≠ 0 →
      (pathLineAP w c p : ZMod p) * (pathLCrt w c : ZMod p) = (pathLineBP w c p : ZMod p) :=
    (lemmaP_exists_line_crt (S := pathPrimeProd c) (pathLineAP w c) (pathLineBP w c)).choose_spec
  unfold pathBasepoints
  rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))]
  simp only [huv_set, hbase.2.1, hbase.2.2, hwr_Ico, true_and]
  have hline_eqv := lemmaP_prescribed_lines_equiv hS_sqf (pathLineAP w c) (pathLineBP w c) hnondeg
    (pathLCrt w c) hl_spec huv_set
  dsimp only at hline_eqv
  unfold pathS0 pathS2
  rw [← hline_eqv]
  -- Helper: `(p : ℤ) ∣ (B.Gplus.apply w').1 ↔ (w'.1 + w'.2) * u = w'.2 * w_r (mod p)`.
  have hdvd_mod_iff : ∀ (p : ℕ) (w' : Vec2),
      ((p : ℤ) ∣ (B.Gplus.apply w').1) ↔
        (((w'.1 + w'.2 : ℤ) : ZMod p) * (uv.1 : ZMod p) = (w'.2 : ZMod p) * (w_r h uv.1 uv.2 : ZMod p)) := by
    intro p w'
    rw [B.prime_dvd_Gplus_fst_iff]
    have hv0_1 : B.v₀.1 = (uv.1 : ℤ) := rfl
    rw [hv0_1, hB_wr]
    push_cast
    constructor <;> intro heq
    · linear_combination heq
    · linear_combination heq
  -- Helper: `tupleProd (c t)` is squarefree with primeFactors = `⋃ i, c t i`.
  have htuple_dvd_iff : ∀ (t : Fin (n + 1)) (x : ℤ),
      (((tupleProd (c t) : ℕ) : ℤ) ∣ x) ↔ ∀ (i : Fin k), ∀ p ∈ c t i, (p : ℤ) ∣ x := by
    intro t x
    have hct_eq : tupleProd (c t) = ∏ p ∈ Finset.univ.biUnion (fun i : Fin k => c t i), p := by
      unfold tupleProd
      rw [Finset.prod_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp (hP_disj i j hij) (hc_sub t i h1) (hc_sub t j h2)
    have hpr_ct : ∀ p ∈ Finset.univ.biUnion (fun i : Fin k => c t i), p.Prime := fun p hp => by
      obtain ⟨i, _, hmem⟩ := Finset.mem_biUnion.mp hp
      exact hP_prime i p (hc_sub t i hmem)
    have hsqf_ct : Squarefree (tupleProd (c t)) := by
      rw [hct_eq]
      generalize Finset.univ.biUnion (fun i : Fin k => c t i) = S at hpr_ct ⊢
      induction S using Finset.induction with
      | empty => simp
      | @insert q s hqs ih =>
        rw [Finset.prod_insert hqs]
        have hq := hpr_ct q (Finset.mem_insert_self q s)
        have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes hq (hpr_ct p (Finset.mem_insert_of_mem hp))).mpr (fun h => hqs (h ▸ hp))
        exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih fun p hp => hpr_ct p (Finset.mem_insert_of_mem hp)⟩
    have hpf_ct : (tupleProd (c t)).primeFactors = Finset.univ.biUnion (fun i : Fin k => c t i) := by
      have hne : tupleProd (c t) ≠ 0 := by
        rw [hct_eq]; exact (Finset.prod_pos fun p hp => (hpr_ct p hp).pos).ne'
      ext p
      rw [Nat.mem_primeFactors, hct_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hp (hpr_ct q hq)).mp hpq ▸ hq
      · intro hp
        exact ⟨hpr_ct p hp, Finset.dvd_prod_of_mem id hp, hct_eq ▸ hne⟩
    rw [squarefree_int_dvd_iff_forall_primeFactors hsqf_ct, hpf_ct]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun H i p hp => H p ⟨i, hp⟩, fun H p ⟨i, hp⟩ => H i p hp⟩
  constructor
  · intro hall t
    rw [htuple_dvd_iff]
    intro i p hp_ct
    have hp_mem : p ∈ pathPrimesFinset c := (mem_pathPrimesFinset_iff c p).mpr ⟨t, i, hp_ct⟩
    have hp_pf : p ∈ (pathPrimeProd c).primeFactors := hS_pf ▸ hp_mem
    have hp_pr : p.Prime := hP_prime i p (hc_sub t i hp_ct)
    have hp_ndvd : ¬ p ∣ h := fun hd => hp_pr.not_dvd_one ((hP_cop i p (hc_sub t i hp_ct)) ▸ Nat.dvd_gcd dvd_rfl hd)
    have hmod := hall p hp_pf
    have hex : ∃ (t₀ : Fin (n + 1)) (i₀ : Fin k), p ∈ c t₀ i₀ := ⟨t, i, hp_ct⟩
    have hwit_eq : pathWitnessVec w c p = w hex.choose := by unfold pathWitnessVec; rw [dite_eq_left hex]
    obtain ⟨i₀, hp_wit⟩ := hex.choose_spec
    have hi_eq : i₀ = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj i₀ i hne) (hc_sub hex.choose i₀ hp_wit) (hc_sub t i hp_ct)
    subst hi_eq
    have hdvd_wit : (p : ℤ) ∣ (B.Gplus.apply (w hex.choose)).1 := by
      rw [hdvd_mod_iff]
      unfold pathLineAP pathLineBP at hmod
      rw [hwit_eq] at hmod
      exact hmod
    have hline_eq : lineOfVec p (w hex.choose) = lineOfVec p (w t) :=
      (lineCode_eq_iff_lineOfVec_eq hp_pr _ _).mp (hline_cons i₀ p hex.choose t hp_wit hp_ct)
    exact (prime_dvd_Gplus_fst_iff_lineOfVec_eq B hp_pr hp_ndvd (hw_prim hex.choose) (hw_prim t) hdvd_wit).mpr hline_eq
  · intro hall p hp_pf
    have hp_mem : p ∈ pathPrimesFinset c := hS_pf ▸ hp_pf
    have hex : ∃ (t₀ : Fin (n + 1)) (i₀ : Fin k), p ∈ c t₀ i₀ := (mem_pathPrimesFinset_iff c p).mp hp_mem
    have hwit_eq : pathWitnessVec w c p = w hex.choose := by unfold pathWitnessVec; rw [dite_eq_left hex]
    obtain ⟨i₀, hp_wit⟩ := hex.choose_spec
    have hdvd_wit : (p : ℤ) ∣ (B.Gplus.apply (w hex.choose)).1 :=
      (htuple_dvd_iff hex.choose _).mp (hall hex.choose) i₀ p hp_wit
    unfold pathLineAP pathLineBP
    rw [hwit_eq]
    exact (hdvd_mod_iff p (w hex.choose)).mp hdvd_wit

/-! ### 3C.3 1D-Mesh Candidate Closed Walks & Subexponential Active Path Mass -/

/-- Recursive finset of length-`n` walks starting at state `s` under successor map `next`. -/
noncomputable def meshWalksFrom {S : Type*} (next : S → Finset S) :
    (n : ℕ) → S → Finset (Fin (n + 1) → S)
  | 0, s => {fun _ => s}
  | n + 1, s => (next s).biUnion fun s' => (meshWalksFrom next n s').image (Fin.cons s)

lemma mem_meshWalksFrom_iff {S : Type*} (next : S → Finset S) :
    ∀ (n : ℕ) (s : S) (seq : Fin (n + 1) → S),
      seq ∈ meshWalksFrom next n s ↔
        seq 0 = s ∧ ∀ t : Fin n, seq t.succ ∈ next (seq t.castSucc)
  | 0, s, seq => by
    simp only [meshWalksFrom, Finset.mem_singleton, IsEmpty.forall_iff, and_true]
    exact ⟨fun h => by rw [h], fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  | n + 1, s, seq => by
    simp only [meshWalksFrom, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨s', hs', tail, htail, rfl⟩
      have ht := (mem_meshWalksFrom_iff next n s' tail).mp htail
      refine ⟨by simp, fun t => ?_⟩
      cases t using Fin.cases with
      | zero => simpa [ht.1] using hs'
      | succ j => simpa using ht.2 j
    · rintro ⟨h0, hstep⟩
      let tail : Fin (n + 1) → S := fun j => seq j.succ
      refine ⟨seq 1, ?_, tail, ?_, ?_⟩
      · have h := hstep 0; simpa [h0] using h
      · exact (mem_meshWalksFrom_iff next n (seq 1) tail).mpr ⟨rfl, fun j => hstep j.succ⟩
      · funext i
        cases i using Fin.cases with
        | zero => simp [h0]
        | succ j => simp [tail]

lemma sum_biUnion_le_of_nonneg {α β : Type*} {inst : DecidableEq β}
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ @Finset.biUnion α β inst s t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  let _ : DecidableEq β := inst
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

lemma sum_image_le_of_nonneg {α β : Type*} {inst : DecidableEq β}
    {s : Finset α} {g : α → β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ @Finset.image α β inst g s, f b ≤ ∑ a ∈ s, f (g a) := by
  let _ : DecidableEq β := inst
  exact Finset.sum_image_le_of_nonneg fun b _ => hf b

lemma sum_meshWalksFrom_le {S : Type*} (next : S → Finset S) (edgeW : S → S → ℝ)
    (hnn : ∀ s s', 0 ≤ edgeW s s') :
    ∀ (n : ℕ) (s : S),
      ∑ seq ∈ meshWalksFrom next n s, (∏ t : Fin n, edgeW (seq t.castSucc) (seq t.succ)) ≤
        walkMass next edgeW n s := by
  intro n
  induction n with
  | zero => intro s; simp [meshWalksFrom, walkMass]
  | succ n ih =>
    intro s
    rw [meshWalksFrom, walkMass]
    have hterm_nn : ∀ seq : Fin (n + 2) → S, 0 ≤ ∏ t : Fin (n + 1), edgeW (seq t.castSucc) (seq t.succ) :=
      fun seq => Finset.prod_nonneg fun t _ => hnn _ _
    have hcons_inj : Function.Injective (Fin.cons (n := n + 1) (α := fun _ => S) s) := by
      intro f₁ f₂ heq
      funext j
      have := congrFun heq j.succ
      simpa using this
    refine (sum_biUnion_le_of_nonneg hterm_nn).trans ?_
    refine Finset.sum_le_sum fun s' _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => hcons_inj h)]
    have hstep_eq :
        ∑ tail ∈ meshWalksFrom next n s',
          ∏ t : Fin (n + 1), edgeW (Fin.cons (α := fun _ => S) s tail t.castSucc)
            (Fin.cons (α := fun _ => S) s tail t.succ) =
        edgeW s s' * ∑ tail ∈ meshWalksFrom next n s', ∏ t : Fin n, edgeW (tail t.castSucc) (tail t.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail htail => ?_
      rw [Fin.prod_univ_succ]
      simp [((mem_meshWalksFrom_iff next n s' tail).mp htail).1]
    rw [hstep_eq]
    exact mul_le_mul_of_nonneg_left (ih s') (hnn s s')

/-- Explicit single-step successor finset on a 1D mesh cell centered at `r_m`. -/
noncomputable def meshNext {k : ℕ} (P : Fin k → Finset ℕ) (C_psi' Y D r_m : ℝ)
    (wc : Vec2 × (Fin k → Finset ℕ)) : Finset (Vec2 × (Fin k → Finset ℕ)) :=
  let w := wc.1
  let c := wc.2
  (Fintype.piFinset c).biUnion fun b_vec =>
    let d := tupleProd (fun i => (c i).erase (b_vec i))
    if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
      (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
        let j₁ : ℤ := (d : ℤ) * t_tilde
        ((meshStepCandidates w (bezoutComp w) j₁ r_m).filter
            (fun w' => IsPrimitive w' ∧ det2 w w' = j₁)).biUnion fun w' =>
          (Fintype.piFinset (fun i : Fin k => P i \ c i)).image fun a_vec =>
            (w', fun i => insert (a_vec i) ((c i).erase (b_vec i)))
    else ∅

/-- `r̃`-independent static validity predicate for a closed relative walk `(w, c)`. -/
def isValidRelWalkStatic {k R : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (C_psi Y D : ℝ) (B_w : ℕ)
    (wc : (Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ)) : Prop :=
  let w := wc.1
  let c := wc.2
  w 0 = (1, 0) ∧ w (Fin.last (2 * R)) = (1, 0) ∧
  (∀ t : Fin (2 * R + 1),
    IsPrimitive (w t) ∧ |((w t).2 : ℝ)| ≤ (B_w : ℝ) ∧ |((w t).1 : ℝ)| ≤ (B_w : ℝ) + 16 ∧
    c t ∈ activeTuples P J) ∧
  (∀ t : Fin (2 * R),
    isActiveStep P (c t.castSucc) (c t.succ) ∧
    (let d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
     D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 (w t.castSucc) (w t.succ) ∧
     |((det2 (w t.castSucc) (w t.succ) / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y)) ∧
  (∀ (i : Fin k) (p : ℕ) (t₁ t₂ : Fin (2 * R + 1)),
    p ∈ c t₁ i → p ∈ c t₂ i → lineCode p (w t₁) = lineCode p (w t₂))

/-- Universal 1D-mesh candidate finset `P_set` of all closed relative walks that can be active
at ANY `(s, t₀, r̃) ∈ [1, 16] × [1, 2] × [0, 1]`. -/
noncomputable def meshClosedWalks {k : ℕ} (R : ℕ) (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (C_psi C_psi' Y D : ℝ) (B_w M_mesh : ℕ) :
    Finset ((Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ)) :=
  let h₀ : ℝ := 1 / (M_mesh : ℝ)
  (((Finset.univ : Finset (Fin M_mesh)).biUnion fun m =>
    (activeTuples P J).biUnion fun c₀ =>
      (meshWalksFrom (meshNext P C_psi' Y D ((m.val : ℝ) * h₀)) (2 * R) ((1, 0), c₀)).image
        (fun seq => (fun t => (seq t).1, fun t => (seq t).2)))).filter
    (isValidRelWalkStatic P J C_psi Y D B_w)

/-- Every closed walk active at SOME `(s, t₀, r̃) ∈ [1, 16] × [1, 2] × [0, 1]` with `|det2 / d| ≤ C_psi * Y`
belongs to `meshClosedWalks`. -/
lemma mem_meshClosedWalks_of_valid {k R : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {V_i lam : Fin k → ℝ} {C_psi C_psi' Y D s t₀ rTilde α_h : ℝ} {B_w M_mesh : ℕ}
    (hR : 1 ≤ R) (hY : 0 < Y) (hD : 0 < D) (_hC_psi : 0 ≤ C_psi)
    (hC_psi'_ge : max C_psi 4 ≤ C_psi')
    (hs_lo : 1 ≤ s) (hs_hi : s ≤ 16) (hr0 : 0 ≤ rTilde) (hr1 : rTilde ≤ 1)
    (hBw_ge : 16384 * C_psi' * (R : ℝ) * D * Y ≤ (B_w : ℝ))
    (hM_ge : 2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y ≤ (M_mesh : ℝ))
    {w : Fin (2 * R + 1) → Vec2} {c : Fin (2 * R + 1) → Fin k → Finset ℕ}
    (hval : isValidClosedRelWalk P J (activeRelVecs s t₀ rTilde α_h B_w) V_i lam Y D rTilde w c)
    (hsupp : ∀ t : Fin (2 * R),
      |((det2 (w t.castSucc) (w t.succ) /
        (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ) : ℤ) : ℝ)| ≤
        C_psi * Y) :
    (w, c) ∈ meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh := by
  have hC_psi'_4 : 4 ≤ C_psi' := le_trans (le_max_right _ _) hC_psi'_ge
  have hC_psi_le : C_psi ≤ C_psi' := le_trans (le_max_left _ _) hC_psi'_ge
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set C_pos : ℝ := 16384 * C_psi'
  have hC_pos1 : 1 ≤ C_pos := by dsimp only [C_pos]; linarith
  have hM_posR : (0 : ℝ) < (M_mesh : ℝ) := lt_of_lt_of_le (by dsimp only [C_pos]; positivity) hM_ge
  have hM_pos : 0 < M_mesh := by exact_mod_cast hM_posR
  set h₀ : ℝ := 1 / (M_mesh : ℝ)
  have hh₀_le : h₀ ≤ 1 / (2000 * C_pos * C_psi' * (R : ℝ) * D * Y) :=
    one_div_le_one_div_of_le (by positivity) hM_ge
  -- Choose mesh cell `m : Fin M_mesh` with `m * h₀ ≤ rTilde ≤ (m + 1) * h₀`.
  let m_idx : ℕ := min ⌊rTilde * (M_mesh : ℝ)⌋₊ (M_mesh - 1)
  have hm_lt : m_idx < M_mesh := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM_pos zero_lt_one)
  let m : Fin M_mesh := ⟨m_idx, hm_lt⟩
  have hr_cell : (m.val : ℝ) * h₀ ≤ rTilde ∧ rTilde ≤ (m.val : ℝ) * h₀ + h₀ := by
    have hfl_le : (⌊rTilde * (M_mesh : ℝ)⌋₊ : ℝ) ≤ rTilde * (M_mesh : ℝ) := Nat.floor_le (by positivity)
    have hlt_fl : rTilde * (M_mesh : ℝ) < (⌊rTilde * (M_mesh : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor
    · have h1 : (m.val : ℝ) ≤ rTilde * (M_mesh : ℝ) :=
        le_trans (by exact_mod_cast Nat.min_le_left _ _) hfl_le
      dsimp only [h₀]; rw [mul_one_div, div_le_iff₀ hM_posR]; exact h1
    · have h1 : rTilde * (M_mesh : ℝ) ≤ (m.val : ℝ) + 1 := by
        by_cases hle : ⌊rTilde * (M_mesh : ℝ)⌋₊ ≤ M_mesh - 1
        · have hm_eq : m.val = ⌊rTilde * (M_mesh : ℝ)⌋₊ := Nat.min_eq_left hle
          rw [hm_eq]; linarith
        · have hm_eq : m.val = M_mesh - 1 := Nat.min_eq_right (by omega)
          have hcast : ((M_mesh - 1 : ℕ) : ℝ) + 1 = (M_mesh : ℝ) := by
            have : (M_mesh - 1) + 1 = M_mesh := Nat.sub_add_cancel hM_pos
            exact_mod_cast this
          rw [hm_eq, hcast]
          exact mul_le_of_le_one_left hM_posR.le hr1
      dsimp only [h₀]
      rw [show (m.val : ℝ) * (1 / (M_mesh : ℝ)) + 1 / (M_mesh : ℝ) = ((m.val : ℝ) + 1) / (M_mesh : ℝ) by ring,
        le_div_iff₀ hM_posR]
      exact h1
  have hw_act : ∀ t, isRelVecActive s t₀ rTilde α_h (w t) := fun t => (Finset.mem_filter.mp (hval.2.2.1 t).1).2
  have hw_prim : ∀ t, IsPrimitive (w t) := fun t => (hw_act t).1
  have hw_tau : ∀ t, (1 : ℝ) / 16 ≤ tauPlusR rTilde (w t) ∧ tauPlusR rTilde (w t) ≤ 16 :=
    fun t => isRelVecActive_tau_bounds hs_lo hs_hi (hw_act t)
  have hdet_bd : ∀ t : Fin (2 * R), |(det2 (w t.castSucc) (w t.succ) : ℝ)| ≤ 2 * C_psi' * D * Y := by
    intro t
    have hst := hval.2.2.2.1 t
    set d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
    have hmul : det2 (w t.castSucc) (w t.succ) = (d : ℤ) * (det2 (w t.castSucc) (w t.succ) / (d : ℤ)) :=
      (Int.mul_ediv_cancel' hst.2.2.2).symm
    rw [hmul, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    have hsup' : |((det2 (w t.castSucc) (w t.succ) / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi' * Y :=
      (hsupp t).trans (mul_le_mul_of_nonneg_right hC_psi_le hY.le)
    calc (d : ℝ) * |((det2 (w t.castSucc) (w t.succ) / (d : ℤ) : ℤ) : ℝ)|
        ≤ (2 * D) * (C_psi' * Y) := mul_le_mul hst.2.2.1.le hsup' (abs_nonneg _) (by positivity)
      _ = 2 * C_psi' * D * Y := by ring
  have htele := telescoping_walk_snd_bound hr0 hr1 (by positivity) w hval.1 hw_tau hdet_bd
  have hw_bd : ∀ t : Fin (2 * R + 1),
      |((w t).2 : ℝ)| ≤ C_pos * (R : ℝ) * D * Y ∧ |((w t).1 : ℝ)| ≤ (B_w : ℝ) + 16 := by
    intro t
    have ht_le : (t.val : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast Nat.le_of_lt_succ t.isLt
    have h1 : 4096 * (t.val : ℝ) * (2 * C_psi' * D * Y) ≤ C_pos * (R : ℝ) * D * Y := by
      calc 4096 * (t.val : ℝ) * (2 * C_psi' * D * Y)
          ≤ 4096 * (2 * (R : ℝ)) * (2 * C_psi' * D * Y) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by norm_num)) (by positivity)
        _ = C_pos * (R : ℝ) * D * Y := by dsimp only [C_pos]; ring
    exact ⟨(htele t).1.trans h1, by linarith [(htele t).2, h1, hBw_ge]⟩
  unfold meshClosedWalks
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_biUnion.mpr ⟨c 0, (hval.2.2.1 0).2.1, ?_⟩⟩
    refine Finset.mem_image.mpr ⟨fun t => (w t, c t), ?_, rfl⟩
    rw [mem_meshWalksFrom_iff]
    refine ⟨Prod.ext hval.1 rfl, fun t => ?_⟩
    have hst := hval.2.2.2.1 t
    let b_vec : Fin k → ℕ := fun i => leftPrime (c t.castSucc i) (c t.succ i)
    let a_vec : Fin k → ℕ := fun i => enteredPrime (c t.castSucc i) (c t.succ i)
    set d := tupleProd (fun i => (c t.castSucc i).erase (b_vec i))
    let t_tilde : ℤ := det2 (w t.castSucc) (w t.succ) / (d : ℤ)
    have hj₁_eq : det2 (w t.castSucc) (w t.succ) = (d : ℤ) * t_tilde := (Int.mul_ediv_cancel' hst.2.2.2).symm
    unfold meshNext
    refine Finset.mem_biUnion.mpr ⟨b_vec, Fintype.mem_piFinset.mpr fun i => (hst.1 i).1, ?_⟩
    rw [ite_eq_left ⟨hst.2.1, hst.2.2.1⟩]
    have ht_mem : t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋) := by
      have hsup' : |(t_tilde : ℝ)| ≤ C_psi' * Y :=
        (hsupp t).trans (mul_le_mul_of_nonneg_right hC_psi_le hY.le)
      rw [abs_le] at hsup'
      refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hsup'.2⟩
      have hneg : (-t_tilde : ℤ) ≤ ⌊C_psi' * Y⌋ := Int.le_floor.mpr (by push_cast; linarith [hsup'.1])
      omega
    refine Finset.mem_biUnion.mpr ⟨t_tilde, ht_mem, Finset.mem_biUnion.mpr ⟨w t.succ, ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨?_, hw_prim t.succ, hj₁_eq⟩
      exact mem_meshStepCandidates (hw_prim t.castSucc) (hw_prim t.succ)
        (det2_bezoutComp (hw_prim t.castSucc)) hj₁_eq
        hC_pos1 hC_psi'_4 hR_ge1 hD hY hh₀_le (hw_bd t.castSucc).1 (by rw [← hj₁_eq]; exact hdet_bd t)
        (hw_tau t.castSucc).1 (hw_tau t.castSucc).2 (hw_tau t.succ).1 (hw_tau t.succ).2
        hr_cell.1 hr_cell.2
    · exact Finset.mem_image.mpr ⟨a_vec, Fintype.mem_piFinset.mpr fun i => (hst.1 i).2.1,
        Prod.ext rfl (funext fun i => (hst.1 i).2.2.symm)⟩
  · exact ⟨hval.1, hval.2.1, fun t => ⟨hw_prim t, (hw_bd t).1.trans hBw_ge, (hw_bd t).2, (hval.2.2.1 t).2.1⟩,
      fun t => ⟨(hval.2.2.2.1 t).1, (hval.2.2.2.1 t).2.1, (hval.2.2.2.1 t).2.2.1,
        (hval.2.2.2.1 t).2.2.2, hsupp t⟩, hval.2.2.2.2⟩

/-- Core kernel `L¹`-cancellation bound:
`∑_{t_tilde ∈ [-⌊C_psi' * Y⌋, ⌊C_psi' * Y⌋]} ‖H_min t_tilde a b‖ ≤ 1 + 12 * C_psi' * L^(3 A₀)`
(the `Y` factor cancels completely via `H_min = H_raw - H_maj`!). -/
lemma sum_norm_H_min_Icc_le {L_val A₀ Y C_psi' : ℝ} {ψ₁ : ℝ → ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hC_psi' : 1 ≤ C_psi')
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) (a b : ℤ) :
    ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
      ‖H_min L_val A₀ Y ψ₁ t_tilde a b‖ ≤ 1 + 12 * C_psi' * L_val ^ (3 * A₀) := by
  have hY_pos : 0 < Y := by linarith
  have htri : ∀ t_tilde : ℤ, ‖H_min L_val A₀ Y ψ₁ t_tilde a b‖ ≤
      (if t_tilde = b - a then (1 : ℝ) else 0) + 4 * L_val ^ (3 * A₀) / Y := by
    intro t_tilde
    rw [H_min_eq_H_raw_sub_H_maj]
    exact (norm_sub_le _ _).trans (add_le_add (H_raw_norm_le hψ_bdd t_tilde a b)
      (H_maj_norm_le t_tilde a b hL hA₀ hY_pos hsep hψ_bdd))
  have hraw : ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
      (if t_tilde = b - a then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hmem : b - a ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)
    · rw [Finset.sum_ite_eq' _ (b - a) (fun _ => (1 : ℝ)), ite_eq_left hmem]
    · rw [Finset.sum_ite_eq' _ (b - a) (fun _ => (1 : ℝ)), ite_eq_right hmem]; norm_num
  have hcard : ((Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).card : ℝ) ≤ 3 * C_psi' * Y := by
    have hfl_nn : (0 : ℤ) ≤ ⌊C_psi' * Y⌋ := Int.floor_nonneg.mpr (by positivity)
    rw [Int.card_Icc]
    have hnn : 0 ≤ ⌊C_psi' * Y⌋ + 1 - (-⌊C_psi' * Y⌋) := by omega
    have hto : (((⌊C_psi' * Y⌋ + 1 - (-⌊C_psi' * Y⌋)).toNat : ℕ) : ℝ) =
        2 * ((⌊C_psi' * Y⌋ : ℤ) : ℝ) + 1 := by
      have hZ : (((⌊C_psi' * Y⌋ + 1 - (-⌊C_psi' * Y⌋)).toNat : ℕ) : ℤ) = 2 * ⌊C_psi' * Y⌋ + 1 := by
        rw [Int.toNat_of_nonneg hnn]; omega
      exact_mod_cast hZ
    rw [hto]
    have hfl_le : ((⌊C_psi' * Y⌋ : ℤ) : ℝ) ≤ C_psi' * Y := Int.floor_le _
    have hCY1 : 1 ≤ C_psi' * Y := one_le_mul_of_one_le_of_one_le hC_psi' hY
    linarith
  calc ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋), ‖H_min L_val A₀ Y ψ₁ t_tilde a b‖
      ≤ ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
          ((if t_tilde = b - a then (1 : ℝ) else 0) + 4 * L_val ^ (3 * A₀) / Y) :=
        Finset.sum_le_sum fun t _ => htri t
    _ = (∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
          if t_tilde = b - a then (1 : ℝ) else 0) +
        ((Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).card : ℝ) * (4 * L_val ^ (3 * A₀) / Y) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 + (3 * C_psi' * Y) * (4 * L_val ^ (3 * A₀) / Y) :=
        add_le_add hraw (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = 1 + 12 * C_psi' * L_val ^ (3 * A₀) := by field_simp [hY_pos.ne']; ring

/-- Per-step absolute row sum bound on `meshNext`: cancels `(shimProd J)⁻¹` and `Y` cleanly! -/
lemma meshNext_row_sum_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i : Fin k → ℝ}
    {L_val A₀ Y D C_psi' r_m : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hD : 0 < D) (hC_psi' : 1 ≤ C_psi')
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hV_pos : ∀ i, 0 < V_i i)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (s : Vec2 × (Fin k → Finset ℕ)) (hc_card : ∀ i, (s.2 i).card = J i + 1) :
    let V : ℝ := ∏ i : Fin k, V_i i
    let edgeW : (Vec2 × (Fin k → Finset ℕ)) → (Vec2 × (Fin k → Finset ℕ)) → ℝ := fun u v =>
      let b_vec := fun i => leftPrime (u.2 i) (v.2 i)
      let a_vec := fun i => enteredPrime (u.2 i) (v.2 i)
      let d := tupleProd (fun i => (u.2 i).erase (b_vec i))
      if isActiveStep P u.2 v.2 ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 u.1 v.1 then
        (1 / (shimProd J : ℝ)) * (1 / V) * (D / (d : ℝ)) *
          (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
          ‖H_min L_val A₀ Y ψ₁ (det2 u.1 v.1 / (d : ℤ))
            ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
      else 0
    ∑ s' ∈ meshNext P C_psi' Y D r_m s, edgeW s s' ≤
      (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) * 259 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) := by
  intro V edgeW
  have hV_pos_prod : 0 < V := Finset.prod_pos fun i _ => hV_pos i
  have hedge_nn : ∀ u v, 0 ≤ edgeW u v := fun u v => by
    dsimp only [edgeW]; split_ifs <;> positivity
  unfold meshNext
  dsimp only
  refine (sum_biUnion_le_of_nonneg fun s' => hedge_nn s s').trans ?_
  have hper_b : ∀ b_vec ∈ Fintype.piFinset s.2,
      (∑ s' ∈ (if D ≤ (tupleProd (fun i => (s.2 i).erase (b_vec i)) : ℝ) ∧
                  (tupleProd (fun i => (s.2 i).erase (b_vec i)) : ℝ) < 2 * D then
                (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
                  ((meshStepCandidates s.1 (bezoutComp s.1)
                      ((tupleProd (fun i => (s.2 i).erase (b_vec i)) : ℤ) * t_tilde) r_m).filter
                      (fun w' => IsPrimitive w' ∧
                        det2 s.1 w' = (tupleProd (fun i => (s.2 i).erase (b_vec i)) : ℤ) * t_tilde)).biUnion
                    fun w' => (Fintype.piFinset (fun i : Fin k => P i \ s.2 i)).image
                      fun a_vec => (w', fun i => insert (a_vec i) ((s.2 i).erase (b_vec i)))
              else ∅), edgeW s s') ≤
        (1 / (shimProd J : ℝ)) * (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) *
          259 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) := by
    intro b_vec hb
    have hb' := Fintype.mem_piFinset.mp hb
    set d := tupleProd (fun i => (s.2 i).erase (b_vec i))
    split_ifs with hd_rng
    · have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hd_rng.1
      have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hDd_le1 : D / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_rng.1
      refine (sum_biUnion_le_of_nonneg fun s' => hedge_nn s s').trans ?_
      have hper_t : ∀ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
          (∑ s' ∈ (((meshStepCandidates s.1 (bezoutComp s.1) ((d : ℤ) * t_tilde) r_m).filter
              (fun w' => IsPrimitive w' ∧ det2 s.1 w' = (d : ℤ) * t_tilde)).biUnion fun w' =>
              (Fintype.piFinset (fun i : Fin k => P i \ s.2 i)).image fun a_vec =>
                (w', fun i => insert (a_vec i) ((s.2 i).erase (b_vec i)))), edgeW s s') ≤
          259 * (1 / (shimProd J : ℝ)) * (1 / V) *
            ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
              ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
        intro t_tilde _
        refine (sum_biUnion_le_of_nonneg fun s' => hedge_nn s s').trans ?_
        have hper_w : ∀ w' ∈ (meshStepCandidates s.1 (bezoutComp s.1) ((d : ℤ) * t_tilde) r_m).filter
            (fun w' => IsPrimitive w' ∧ det2 s.1 w' = (d : ℤ) * t_tilde),
            (∑ s' ∈ (Fintype.piFinset (fun i : Fin k => P i \ s.2 i)).image
                (fun a_vec => (w', fun i => insert (a_vec i) ((s.2 i).erase (b_vec i)))),
                edgeW s s') ≤
            (1 / (shimProd J : ℝ)) * (1 / V) *
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
          intro w' hw'
          have hdet_w : det2 s.1 w' = (d : ℤ) * t_tilde := (Finset.mem_filter.mp hw').2.2
          refine (Finset.sum_image_le_of_nonneg fun a_vec _ => hedge_nn s _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a_vec ha => ?_
          have ha' := Fintype.mem_piFinset.mp ha
          set c' : Fin k → Finset ℕ := fun i => insert (a_vec i) ((s.2 i).erase (b_vec i))
          have hba_pt : ∀ i, leftPrime (s.2 i) (c' i) = b_vec i ∧ enteredPrime (s.2 i) (c' i) = a_vec i := by
            intro i
            have ha_not : a_vec i ∉ s.2 i := (Finset.mem_sdiff.mp (ha' i)).2
            have hne : a_vec i ≠ b_vec i := fun h => ha_not (h ▸ hb' i)
            have hs1 : s.2 i \ c' i = {b_vec i} := by
              ext q; simp only [c', Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hq, hnot⟩; by_contra hqb; exact hnot (Or.inr ⟨hqb, hq⟩)
              · rintro rfl; exact ⟨hb' i, by rintro (h | ⟨h, _⟩); exact hne h.symm; exact h rfl⟩
            have hs2 : c' i \ s.2 i = {a_vec i} := by
              ext q; simp only [c', Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨_, hq⟩, hnot⟩; rfl; exact absurd hq hnot
              · rintro rfl; exact ⟨Or.inl rfl, ha_not⟩
            unfold leftPrime enteredPrime; rw [hs1, hs2]; simp
          dsimp only [edgeW]
          split_ifs with hact
          · simp only [fun i => (hba_pt i).1, fun i => (hba_pt i).2]
            have hdiv : det2 s.1 w' / (d : ℤ) = t_tilde := by rw [hdet_w, Int.mul_ediv_cancel_left t_tilde hdZ_ne]
            rw [hdiv]
            have hη : |η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)| ≤ 1 :=
              (mul_le_mul (hη_bdd _) (hη_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hfac : (D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) ≤ 1 :=
              (mul_le_mul hDd_le1 hη (by positivity) zero_le_one).trans_eq (one_mul 1)
            have hinvV_nn : 0 ≤ (1 / (shimProd J : ℝ)) * (1 / V) :=
              mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg zero_le_one hV_pos_prod.le)
            calc (1 / (shimProd J : ℝ)) * (1 / V) * (D / (d : ℝ)) *
                    (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                = (1 / (shimProd J : ℝ)) * (1 / V) *
                    ((D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|)) *
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by ring
              _ ≤ (1 / (shimProd J : ℝ)) * (1 / V) * 1 *
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hinvV_nn) (norm_nonneg _)
              _ = _ := by ring
          · exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
              (div_nonneg zero_le_one hV_pos_prod.le)) (norm_nonneg _)
        have hcard_w : (((meshStepCandidates s.1 (bezoutComp s.1) ((d : ℤ) * t_tilde) r_m).filter
            (fun w' => IsPrimitive w' ∧ det2 s.1 w' = (d : ℤ) * t_tilde)).card : ℝ) ≤ 259 := by
          have h1 : ((meshStepCandidates s.1 (bezoutComp s.1) ((d : ℤ) * t_tilde) r_m).filter
              (fun w' => IsPrimitive w' ∧ det2 s.1 w' = (d : ℤ) * t_tilde)).card ≤ 259 :=
            (Finset.card_filter_le _ _).trans (card_meshStepCandidates_le_259 _ _ _ _)
          exact_mod_cast h1
        have hinvV_nn : 0 ≤ (1 / (shimProd J : ℝ)) * (1 / V) :=
          mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg zero_le_one hV_pos_prod.le)
        calc ∑ w' ∈ _, _
            ≤ ∑ _w' ∈ _, (1 / (shimProd J : ℝ)) * (1 / V) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
              Finset.sum_le_sum hper_w
          _ = (((meshStepCandidates s.1 (bezoutComp s.1) ((d : ℤ) * t_tilde) r_m).filter _).card : ℝ) *
                ((1 / (shimProd J : ℝ)) * (1 / V) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 259 * ((1 / (shimProd J : ℝ)) * (1 / V) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) :=
              mul_le_mul_of_nonneg_right hcard_w (mul_nonneg hinvV_nn (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          _ = _ := by ring
      have h259_nn : 0 ≤ 259 * (1 / (shimProd J : ℝ)) * (1 / V) :=
        mul_nonneg (mul_nonneg (by norm_num) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
          (div_nonneg zero_le_one hV_pos_prod.le)
      calc ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋), _
          ≤ ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
              259 * (1 / (shimProd J : ℝ)) * (1 / V) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
            Finset.sum_le_sum hper_t
        _ = 259 * (1 / (shimProd J : ℝ)) * (1 / V) *
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 259 * (1 / (shimProd J : ℝ)) * (1 / V) *
              ∑ _a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2 i),
                (1 + 12 * C_psi' * L_val ^ (3 * A₀)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a_vec _ =>
              sum_norm_H_min_Icc_le hL hA₀ hY hC_psi' hsep hψ_bdd _ _) h259_nn
        _ = 259 * (1 / (shimProd J : ℝ)) * (1 / V) *
              (((Fintype.piFinset (fun i : Fin k => P i \ s.2 i)).card : ℝ) *
                (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 259 * (1 / (shimProd J : ℝ)) * (1 / V) *
              ((∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) h259_nn
            rw [Fintype.card_piFinset, Nat.cast_prod]
            exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
        _ = _ := by ring
    · rw [Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg zero_le_one hV_pos_prod.le))
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) (by norm_num)) (by positivity)
  have hcard_b : ((Fintype.piFinset s.2).card : ℝ) = (shimProd J : ℝ) := by
    rw [Fintype.card_piFinset]; unfold shimProd; push_cast
    exact Finset.prod_congr rfl fun i _ => by exact_mod_cast hc_card i
  have hshim_ne : (shimProd J : ℝ) ≠ 0 := by exact_mod_cast (shimProd_pos J).ne'
  calc ∑ b_vec ∈ Fintype.piFinset s.2, _
      ≤ ∑ _b_vec ∈ Fintype.piFinset s.2,
          ((1 / (shimProd J : ℝ)) * (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) *
            259 * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := Finset.sum_le_sum hper_b
    _ = (shimProd J : ℝ) * ((1 / (shimProd J : ℝ)) * (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) *
          259 * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_b]
    _ = (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) * 259 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hshim_ne, one_mul]

/-- **Total 1D-Mesh Active Path Mass Bound (Lemma 2.1(2))**:
`∑ π ∈ meshClosedWalks, ‖closedRelPathWeight π.1 π.2‖ ≤ M_mesh * (∏_i (|P_i| / V_i)^(J_i + 1)) * B_step^(2R)`. -/
lemma sum_closedRelPathWeight_meshClosedWalks_le {k R : ℕ}
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i : Fin k → ℝ}
    {L_val A₀ Y D C_psi C_psi' : ℝ} {B_w M_mesh : ℕ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hD : 0 < D) (hC_psi' : 1 ≤ C_psi')
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hV_pos : ∀ i, 0 < V_i i)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) (hη_bdd : ∀ a, |η_Y a| ≤ 1) :
    let V : ℝ := ∏ i : Fin k, V_i i
    let B_step : ℝ := (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) * 259 * (1 + 12 * C_psi' * L_val ^ (3 * A₀))
    ∑ π ∈ meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh,
        ‖closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2‖ ≤
      (M_mesh : ℝ) * (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) * B_step ^ (2 * R) := by
  intro V B_step
  have hV_pos_prod : 0 < V := Finset.prod_pos fun i _ => hV_pos i
  have hκ_pos : 0 < kappaJHetero J V_i := kappaJHetero_pos J hV_pos
  have hB_nn : 0 ≤ B_step := by dsimp only [B_step]; positivity
  let edgeW : (Vec2 × (Fin k → Finset ℕ)) → (Vec2 × (Fin k → Finset ℕ)) → ℝ := fun u v =>
    let b_vec := fun i => leftPrime (u.2 i) (v.2 i)
    let a_vec := fun i => enteredPrime (u.2 i) (v.2 i)
    let d := tupleProd (fun i => (u.2 i).erase (b_vec i))
    if isActiveStep P u.2 v.2 ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 u.1 v.1 then
      (1 / (shimProd J : ℝ)) * (1 / V) * (D / (d : ℝ)) *
        (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
        ‖H_min L_val A₀ Y ψ₁ (det2 u.1 v.1 / (d : ℤ))
          ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
    else 0
  have hedge_nn : ∀ u v, 0 ≤ edgeW u v := fun u v => by dsimp only [edgeW]; split_ifs <;> positivity
  -- On static valid walks, `‖closedRelPathWeight π.1 π.2‖ = κ_J * ∏ t, edgeW (π t) (π (t+1))`.
  have hnorm_eq : ∀ π ∈ meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh,
      ‖closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2‖ =
        kappaJHetero J V_i * ∏ t : Fin (2 * R), edgeW (π.1 t.castSucc, π.2 t.castSucc) (π.1 t.succ, π.2 t.succ) := by
    intro π hπ
    have hst := (Finset.mem_filter.mp hπ).2
    unfold closedRelPathWeight
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ_pos, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    have ht := hst.2.2.2.1 t
    dsimp only [edgeW]
    rw [ite_eq_left ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set d := tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i)))
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD ht.2.1
    have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos zero_lt_one hshim_pos),
      abs_of_pos (div_pos zero_lt_one hV_pos_prod),
      abs_of_pos (div_pos hD hd_pos)]
  -- Bound initial factor `κ_J * |(activeTuples P J)| ≤ ∏_i (|P_i| / V_i)^(J_i + 1)`.
  have hinit_le : kappaJHetero J V_i * ((activeTuples P J).card : ℝ) ≤
      ∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1) := by
    unfold kappaJHetero activeTuples
    rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hV_pos i).le _)) (Nat.cast_nonneg _))
      fun i _ => ?_
    rw [Finset.card_powersetCard, div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (hV_pos i).le _)
    have hnat : (J i + 1).factorial * (P i).card.choose (J i + 1) ≤ (P i).card ^ (J i + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    exact_mod_cast hnat
  -- Ensure every `s` visited from `((1, 0), c₀)` preserves `(s.2 i).card = J i + 1`.
  let nextC : Fin M_mesh → (Vec2 × (Fin k → Finset ℕ)) → Finset (Vec2 × (Fin k → Finset ℕ)) :=
    fun m s => if ∀ i, (s.2 i).card = J i + 1 then meshNext P C_psi' Y D ((m.val : ℝ) * (1 / (M_mesh : ℝ))) s else ∅
  have hnextC_pres : ∀ (m : Fin M_mesh) (s s' : Vec2 × (Fin k → Finset ℕ)),
      s' ∈ nextC m s → ∀ i, (s'.2 i).card = J i + 1 := by
    intro m s s' hs' i
    dsimp only [nextC] at hs'
    split_ifs at hs' with hcard
    · unfold meshNext at hs'
      dsimp only at hs'
      obtain ⟨b_vec, hb, hs'⟩ := Finset.mem_biUnion.mp hs'
      split_ifs at hs'
      · obtain ⟨_, _, hs'⟩ := Finset.mem_biUnion.mp hs'
        obtain ⟨_, _, hs'⟩ := Finset.mem_biUnion.mp hs'
        obtain ⟨a_vec, ha, rfl⟩ := Finset.mem_image.mp hs'
        have ha_not : a_vec i ∉ (s.2 i).erase (b_vec i) :=
          fun h => (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha i)).2 (Finset.mem_of_mem_erase h)
        rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem (Fintype.mem_piFinset.mp hb i), hcard i]
        omega
      · simp at hs'
    · simp at hs'
  have hwalks_sub : ∀ (m : Fin M_mesh), ∀ c₀ ∈ activeTuples P J,
      meshWalksFrom (meshNext P C_psi' Y D ((m.val : ℝ) * (1 / (M_mesh : ℝ)))) (2 * R) ((1, 0), c₀) ⊆
      meshWalksFrom (nextC m) (2 * R) ((1, 0), c₀) := by
    intro m c₀ hc₀ seq hseq
    have hseq' := (mem_meshWalksFrom_iff _ (2 * R) ((1, 0), c₀) seq).mp hseq
    have hc₀_card : ∀ i, (c₀ i).card = J i + 1 := fun i =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc₀ i)).2
    have hcard_all : ∀ t : Fin (2 * R + 1), ∀ i, ((seq t).2 i).card = J i + 1 := by
      intro t
      induction t using Fin.induction with
      | zero => rw [hseq'.1]; exact hc₀_card
      | succ t ih =>
        have hstep := hseq'.2 t
        exact hnextC_pres m (seq t.castSucc) (seq t.succ) (by dsimp only [nextC]; rw [ite_eq_left ih]; exact hstep)
    exact (mem_meshWalksFrom_iff _ (2 * R) ((1, 0), c₀) seq).mpr ⟨hseq'.1, fun t => by
      dsimp only [nextC]; rw [ite_eq_left (hcard_all t.castSucc)]; exact hseq'.2 t⟩
  -- Sum over `meshClosedWalks` via `Finset.sum_le_sum_of_subset_of_nonneg` + `sum_meshWalksFrom_le` + `weighted_walk_mass_bound`!
  let toPair : (Fin (2 * R + 1) → Vec2 × (Fin k → Finset ℕ)) →
      (Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ) :=
    fun seq => (fun t => (seq t).1, fun t => (seq t).2)
  have hsub_tot : meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh ⊆
      (Finset.univ : Finset (Fin M_mesh)).biUnion fun m =>
        (activeTuples P J).biUnion fun c₀ =>
          (meshWalksFrom (nextC m) (2 * R) ((1, 0), c₀)).image toPair := by
    intro π hπ
    have h1 := (Finset.mem_filter.mp hπ).1
    obtain ⟨m, hm, h1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨c₀, hc₀, h1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨seq, hseq, rfl⟩ := Finset.mem_image.mp h1
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨c₀, hc₀,
      Finset.mem_image.mpr ⟨seq, hwalks_sub m c₀ hc₀ hseq, rfl⟩⟩⟩
  calc ∑ π ∈ meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh,
          ‖closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2‖
      = ∑ π ∈ meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh,
          kappaJHetero J V_i * ∏ t : Fin (2 * R), edgeW (π.1 t.castSucc, π.2 t.castSucc) (π.1 t.succ, π.2 t.succ) :=
        Finset.sum_congr rfl hnorm_eq
    _ ≤ ∑ π ∈ ((Finset.univ : Finset (Fin M_mesh)).biUnion fun m =>
            (activeTuples P J).biUnion fun c₀ =>
              (meshWalksFrom (nextC m) (2 * R) ((1, 0), c₀)).image toPair),
          kappaJHetero J V_i * ∏ t : Fin (2 * R), edgeW (π.1 t.castSucc, π.2 t.castSucc) (π.1 t.succ, π.2 t.succ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_tot
          (fun _ _ _ => mul_nonneg hκ_pos.le (Finset.prod_nonneg fun _ _ => hedge_nn _ _))
    _ ≤ ∑ m : Fin M_mesh, ∑ c₀ ∈ activeTuples P J,
          ∑ seq ∈ meshWalksFrom (nextC m) (2 * R) ((1, 0), c₀),
            kappaJHetero J V_i * ∏ t : Fin (2 * R), edgeW (seq t.castSucc) (seq t.succ) := by
        refine (sum_biUnion_le_of_nonneg fun _ =>
          mul_nonneg hκ_pos.le (Finset.prod_nonneg fun _ _ => hedge_nn _ _)).trans (Finset.sum_le_sum fun m _ => ?_)
        refine (sum_biUnion_le_of_nonneg fun _ =>
          mul_nonneg hκ_pos.le (Finset.prod_nonneg fun _ _ => hedge_nn _ _)).trans (Finset.sum_le_sum fun c₀ _ => ?_)
        exact sum_image_le_of_nonneg fun _ =>
          mul_nonneg hκ_pos.le (Finset.prod_nonneg fun _ _ => hedge_nn _ _)
    _ ≤ ∑ _m : Fin M_mesh, ∑ _c₀ ∈ activeTuples P J, kappaJHetero J V_i * B_step ^ (2 * R) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun c₀ _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hκ_pos.le
        have hrow : ∀ s, ∑ s' ∈ nextC m s, edgeW s s' ≤ B_step := fun s => by
          dsimp only [nextC]; split_ifs with hcard
          · exact meshNext_row_sum_le hL hA₀ hY hD hC_psi' hsep hV_pos hψ_bdd hη_bdd s hcard
          · simp; exact hB_nn
        exact (sum_meshWalksFrom_le (nextC m) edgeW hedge_nn (2 * R) ((1, 0), c₀)).trans
          (weighted_walk_mass_bound (nextC m) edgeW hedge_nn B_step hB_nn hrow (2 * R) ((1, 0), c₀))
    _ = (M_mesh : ℝ) * (kappaJHetero J V_i * ((activeTuples P J).card : ℝ)) * B_step ^ (2 * R) := by
        simp [Finset.sum_const]; ring
    _ ≤ (M_mesh : ℝ) * (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) * B_step ^ (2 * R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinit_le (Nat.cast_nonneg _))
          (pow_nonneg hB_nn _)

/-- Path prime product bound (Lemma 2.1(1)) for any active `n`-step tuple sequence `c`:
`pathPrimeProd c ≤ p_max ^ (∑_i (J i + 1) + n * k)`. -/
lemma pathPrimeProd_le_pow {k n : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {p_max : ℝ}
    (hp_max : 1 ≤ p_max)
    (hP_le : ∀ i, ∀ p ∈ P i, (p : ℝ) ≤ p_max)
    {c : Fin (n + 1) → Fin k → Finset ℕ}
    (hc_act : ∀ t, c t ∈ activeTuples P J)
    (hstep : ∀ t : Fin n, isActiveStep P (c t.castSucc) (c t.succ)) :
    (pathPrimeProd c : ℝ) ≤ p_max ^ ((∑ i : Fin k, (J i + 1)) + n * k) := by
  have hcard_le : (pathPrimesFinset c).card ≤ (∑ i : Fin k, (J i + 1)) + n * k := by
    have hsub : pathPrimesFinset c ⊆
        (Finset.univ.biUnion fun i : Fin k => c 0 i) ∪
          (Finset.univ : Finset (Fin n)).biUnion fun t =>
            (Finset.univ : Finset (Fin k)).image fun i => enteredPrime (c t.castSucc i) (c t.succ i) := by
      intro p hp
      obtain ⟨t, i, hmem⟩ := (mem_pathPrimesFinset_iff c p).mp hp
      induction t using Fin.induction with
      | zero => exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
      | succ t ih =>
        rw [(hstep t i).2.2, Finset.mem_insert] at hmem
        rcases hmem with rfl | her
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
        · exact ih (Finset.mem_of_mem_erase her)
    have hinit : (Finset.univ.biUnion fun i : Fin k => c 0 i).card ≤ ∑ i : Fin k, (J i + 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      exact le_of_eq (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hc_act 0) i)).2
    have hsteps : ((Finset.univ : Finset (Fin n)).biUnion fun t =>
        (Finset.univ : Finset (Fin k)).image fun i => enteredPrime (c t.castSucc i) (c t.succ i)).card ≤ n * k := by
      calc _ ≤ ∑ t : Fin n, ((Finset.univ : Finset (Fin k)).image
                fun i => enteredPrime (c t.castSucc i) (c t.succ i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _t : Fin n, k := Finset.sum_le_sum fun t _ => Finset.card_image_le.trans (by simp)
        _ = n * k := by simp [Finset.sum_const]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hinit hsteps))
  unfold pathPrimeProd
  rw [Nat.cast_prod]
  calc ∏ p ∈ pathPrimesFinset c, (p : ℝ)
      ≤ ∏ _p ∈ pathPrimesFinset c, p_max :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => by
          obtain ⟨t, i, hmem⟩ := (mem_pathPrimesFinset_iff c p).mp hp
          exact hP_le i p ((Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hc_act t) i)).1 hmem)
    _ = p_max ^ (pathPrimesFinset c).card := Finset.prod_const p_max
    _ ≤ p_max ^ ((∑ i : Fin k, (J i + 1)) + n * k) := pow_le_pow_right₀ hp_max hcard_le

/-! ### 3C.4 General `n`-Step Boundary Curves, Lipschitz Constant, Measurability & IVT Constancy -/

/-- Clamped `tauPlusR` bounded below by `1/32` everywhere so boundary curves are globally Lipschitz. -/
noncomputable def tauSafe (w : Vec2) (r : ℝ) : ℝ := max (tauPlusR r w) (1 / 32 : ℝ)

lemma tauSafe_ge (w : Vec2) (r : ℝ) : (1 / 32 : ℝ) ≤ tauSafe w r := le_max_right _ _

lemma tauSafe_pos (w : Vec2) (r : ℝ) : 0 < tauSafe w r := lt_of_lt_of_le (by norm_num) (tauSafe_ge w r)

lemma abs_tauSafe_sub_le (w : Vec2) (r₁ r₂ : ℝ) :
    |tauSafe w r₁ - tauSafe w r₂| ≤ |(w.2 : ℝ)| * |r₁ - r₂| := by
  unfold tauSafe
  have hmax : |max (tauPlusR r₁ w) (1 / 32 : ℝ) - max (tauPlusR r₂ w) (1 / 32 : ℝ)| ≤
      |tauPlusR r₁ w - tauPlusR r₂ w| := abs_max_sub_max_le_abs _ _ _
  calc |max (tauPlusR r₁ w) (1 / 32 : ℝ) - max (tauPlusR r₂ w) (1 / 32 : ℝ)|
      ≤ |tauPlusR r₁ w - tauPlusR r₂ w| := hmax
    _ = |-(r₁ - r₂) * (w.2 : ℝ)| := by rw [tauPlusR_sub_eq]
    _ = |(w.2 : ℝ)| * |r₁ - r₂| := by rw [abs_mul, abs_neg, mul_comm]

/-- `s`-boundary curves `s = 1 / tauSafe (w t) r` and `s = 16 / tauSafe (w t) r`. -/
noncomputable def pathGammaS {n : ℕ} (w : Fin (n + 1) → Vec2) (m : Fin (2 * (n + 1))) (_t₀ r : ℝ) : ℝ :=
  let t : Fin (n + 1) := ⟨m.val / 2, by omega⟩
  if m.val % 2 = 0 then 1 / tauSafe (w t) r else 16 / tauSafe (w t) r

/-- `t₀`-boundary curves `t₀ = (1 - α_h w_2 / s) / tauSafe (w t) r` and `(2 - α_h w_2 / s) / tauSafe (w t) r`. -/
noncomputable def pathGammaT {n : ℕ} (α_h : ℝ) (w : Fin (n + 1) → Vec2)
    (m : Fin (2 * (n + 1))) (s r : ℝ) : ℝ :=
  let t : Fin (n + 1) := ⟨m.val / 2, by omega⟩
  if m.val % 2 = 0 then (1 - α_h * ((w t).2 : ℝ) / s) / tauSafe (w t) r
  else (2 - α_h * ((w t).2 : ℝ) / s) / tauSafe (w t) r

lemma pathGammaS_lipschitz {n : ℕ} {B_w : ℕ} {w : Fin (n + 1) → Vec2}
    (hw2 : ∀ t : Fin (n + 1), |((w t).2 : ℝ)| ≤ (B_w : ℝ))
    (m : Fin (2 * (n + 1))) (t₁ t₂ r₁ r₂ : ℝ) :
    |pathGammaS w m t₁ r₁ - pathGammaS w m t₂ r₂| ≤
      16384 * ((B_w : ℝ) + 2) ^ 2 * (|t₁ - t₂| + |r₁ - r₂|) := by
  set t : Fin (n + 1) := ⟨m.val / 2, by omega⟩
  set C : ℝ := if m.val % 2 = 0 then 1 else 16
  have hC_pos : 0 < C := by dsimp only [C]; split_ifs <;> norm_num
  have hC_le : C ≤ 16 := by dsimp only [C]; split_ifs <;> norm_num
  have hLHS : pathGammaS w m t₁ r₁ - pathGammaS w m t₂ r₂ =
      C * (tauSafe (w t) r₂ - tauSafe (w t) r₁) / (tauSafe (w t) r₁ * tauSafe (w t) r₂) := by
    have h1 : tauSafe (w ⟨m.val / 2, by omega⟩) r₁ ≠ 0 := (tauSafe_pos _ _).ne'
    have h2 : tauSafe (w ⟨m.val / 2, by omega⟩) r₂ ≠ 0 := (tauSafe_pos _ _).ne'
    dsimp only [pathGammaS, C, t]
    split_ifs
    · field_simp [h1, h2]
    · field_simp [h1, h2]
  rw [hLHS, abs_div, abs_mul, abs_of_pos hC_pos,
    abs_of_pos (mul_pos (tauSafe_pos (w t) r₁) (tauSafe_pos (w t) r₂)), abs_sub_comm]
  have hden : (1 : ℝ) / 1024 ≤ tauSafe (w t) r₁ * tauSafe (w t) r₂ := by
    have h1 := tauSafe_ge (w t) r₁; have h2 := tauSafe_ge (w t) r₂; nlinarith
  have hnum : C * |tauSafe (w t) r₁ - tauSafe (w t) r₂| ≤ 16 * (B_w : ℝ) * |r₁ - r₂| := by
    have hlip := (abs_tauSafe_sub_le (w t) r₁ r₂).trans
      (mul_le_mul_of_nonneg_right (hw2 t) (abs_nonneg _))
    calc C * |tauSafe (w t) r₁ - tauSafe (w t) r₂|
        ≤ 16 * ((B_w : ℝ) * |r₁ - r₂|) := mul_le_mul hC_le hlip (abs_nonneg _) (by norm_num)
      _ = 16 * (B_w : ℝ) * |r₁ - r₂| := by ring
  have hB : (B_w : ℝ) ≤ ((B_w : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) B_w]
  calc C * |tauSafe (w t) r₁ - tauSafe (w t) r₂| / (tauSafe (w t) r₁ * tauSafe (w t) r₂)
      ≤ (16 * (B_w : ℝ) * |r₁ - r₂|) / (1 / 1024) := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = 16384 * (B_w : ℝ) * |r₁ - r₂| := by ring
    _ ≤ 16384 * ((B_w : ℝ) + 2) ^ 2 * (|t₁ - t₂| + |r₁ - r₂|) := by
        refine mul_le_mul (by linarith) (by linarith [abs_nonneg (t₁ - t₂)]) (abs_nonneg _) (by positivity)

lemma pathGammaT_lipschitz {n : ℕ} {B_w : ℕ} {α_h : ℝ} {w : Fin (n + 1) → Vec2}
    (hα0 : 0 ≤ α_h) (hα1 : α_h ≤ 1)
    (hw2 : ∀ t : Fin (n + 1), |((w t).2 : ℝ)| ≤ (B_w : ℝ))
    (m : Fin (2 * (n + 1))) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc (1 : ℝ) 16) (hs₂ : s₂ ∈ Set.Icc (1 : ℝ) 16)
    (r₁ r₂ : ℝ) :
    |pathGammaT α_h w m s₁ r₁ - pathGammaT α_h w m s₂ r₂| ≤
      16384 * ((B_w : ℝ) + 2) ^ 2 * (|s₁ - s₂| + |r₁ - r₂|) := by
  set t : Fin (n + 1) := ⟨m.val / 2, by omega⟩
  set C : ℝ := if m.val % 2 = 0 then 1 else 2
  have hC_nn : 0 ≤ C := by dsimp only [C]; split_ifs <;> norm_num
  have hC_le : C ≤ 2 := by dsimp only [C]; split_ifs <;> norm_num
  set f : ℝ → ℝ := fun s => C - α_h * ((w t).2 : ℝ) / s
  have hEq1 : pathGammaT α_h w m s₁ r₁ = f s₁ / tauSafe (w t) r₁ := by
    unfold pathGammaT; dsimp only [f, C]; split_ifs <;> rfl
  have hEq2 : pathGammaT α_h w m s₂ r₂ = f s₂ / tauSafe (w t) r₂ := by
    unfold pathGammaT; dsimp only [f, C]; split_ifs <;> rfl
  rw [hEq1, hEq2]
  have hs₁_pos : 0 < s₁ := by linarith [hs₁.1]
  have hs₂_pos : 0 < s₂ := by linarith [hs₂.1]
  have hτ₁_pos : 0 < tauSafe (w t) r₁ := tauSafe_pos (w t) r₁
  have hτ₂_pos : 0 < tauSafe (w t) r₂ := tauSafe_pos (w t) r₂
  have hsplit : f s₁ / tauSafe (w t) r₁ - f s₂ / tauSafe (w t) r₂ =
      (f s₁ - f s₂) / tauSafe (w t) r₁ +
        f s₂ * (tauSafe (w t) r₂ - tauSafe (w t) r₁) / (tauSafe (w t) r₁ * tauSafe (w t) r₂) := by
    field_simp [hτ₁_pos.ne', hτ₂_pos.ne']; ring
  have hf_diff : |f s₁ - f s₂| ≤ (B_w : ℝ) * |s₁ - s₂| := by
    have hsub : f s₁ - f s₂ = α_h * ((w t).2 : ℝ) * (s₁ - s₂) / (s₁ * s₂) := by
      dsimp only [f]; field_simp [hs₁_pos.ne', hs₂_pos.ne']; ring
    rw [hsub, abs_div, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_pos (mul_pos hs₁_pos hs₂_pos)]
    have hnum : α_h * |((w t).2 : ℝ)| * |s₁ - s₂| ≤ 1 * (B_w : ℝ) * |s₁ - s₂| :=
      mul_le_mul_of_nonneg_right (mul_le_mul hα1 (hw2 t) (abs_nonneg _) zero_le_one) (abs_nonneg _)
    have hden1 : 1 ≤ s₁ * s₂ := one_le_mul_of_one_le_of_one_le hs₁.1 hs₂.1
    exact (div_le_div₀ (by positivity) hnum zero_lt_one hden1).trans_eq (by ring)
  have hf_abs : |f s₂| ≤ (B_w : ℝ) + 2 := by
    dsimp only [f]
    have h2 : |α_h * ((w t).2 : ℝ) / s₂| ≤ (B_w : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg hα0, abs_of_pos hs₂_pos]
      have hnum : α_h * |((w t).2 : ℝ)| ≤ 1 * (B_w : ℝ) :=
        mul_le_mul hα1 (hw2 t) (abs_nonneg _) zero_le_one
      exact (div_le_div₀ (by positivity) hnum zero_lt_one hs₂.1).trans_eq (by ring)
    have htri := abs_sub C (α_h * ((w t).2 : ℝ) / s₂)
    rw [abs_of_nonneg hC_nn] at htri
    linarith
  have hterm1 : |(f s₁ - f s₂) / tauSafe (w t) r₁| ≤ 32 * (B_w : ℝ) * |s₁ - s₂| := by
    rw [abs_div, abs_of_pos hτ₁_pos]
    exact (div_le_div₀ (by positivity) hf_diff (by norm_num) (tauSafe_ge (w t) r₁)).trans_eq (by ring)
  have hterm2 : |f s₂ * (tauSafe (w t) r₂ - tauSafe (w t) r₁) / (tauSafe (w t) r₁ * tauSafe (w t) r₂)| ≤
      1024 * ((B_w : ℝ) + 2) * (B_w : ℝ) * |r₁ - r₂| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hτ₁_pos hτ₂_pos), abs_sub_comm (tauSafe (w t) r₂)]
    have hden : (1 : ℝ) / 1024 ≤ tauSafe (w t) r₁ * tauSafe (w t) r₂ := by
      have h1 := tauSafe_ge (w t) r₁; have h2 := tauSafe_ge (w t) r₂; nlinarith
    have hlip := (abs_tauSafe_sub_le (w t) r₁ r₂).trans
      (mul_le_mul_of_nonneg_right (hw2 t) (abs_nonneg _))
    have hnum := mul_le_mul hf_abs hlip (abs_nonneg _) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 1 / 1024) hden
    have hrew : ((B_w : ℝ) + 2) * ((B_w : ℝ) * |r₁ - r₂|) / (1 / 1024) =
        1024 * ((B_w : ℝ) + 2) * (B_w : ℝ) * |r₁ - r₂| := by ring
    exact hdiv.trans_eq hrew
  have hB1 : 32 * (B_w : ℝ) ≤ 16384 * ((B_w : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) B_w]
  have hB2 : 1024 * ((B_w : ℝ) + 2) * (B_w : ℝ) ≤ 16384 * ((B_w : ℝ) + 2) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) B_w]
  rw [hsplit]
  calc |(f s₁ - f s₂) / tauSafe (w t) r₁ +
          f s₂ * (tauSafe (w t) r₂ - tauSafe (w t) r₁) / (tauSafe (w t) r₁ * tauSafe (w t) r₂)|
      ≤ |(f s₁ - f s₂) / tauSafe (w t) r₁| +
          |f s₂ * (tauSafe (w t) r₂ - tauSafe (w t) r₁) / (tauSafe (w t) r₁ * tauSafe (w t) r₂)| :=
        abs_add_le _ _
    _ ≤ 32 * (B_w : ℝ) * |s₁ - s₂| + 1024 * ((B_w : ℝ) + 2) * (B_w : ℝ) * |r₁ - r₂| :=
        add_le_add hterm1 hterm2
    _ ≤ 16384 * ((B_w : ℝ) + 2) ^ 2 * |s₁ - s₂| + 16384 * ((B_w : ℝ) + 2) ^ 2 * |r₁ - r₂| :=
        add_le_add (mul_le_mul_of_nonneg_right hB1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hB2 (abs_nonneg _))
    _ = 16384 * ((B_w : ℝ) + 2) ^ 2 * (|s₁ - s₂| + |r₁ - r₂|) := by ring

/-- Exact `r̃`-roots where `tauPlusR r̃ w = 1/16` or `tauPlusR r̃ w = 16`. -/
noncomputable def tauThresholdSlices (w : Vec2) : Finset ℝ :=
  if w.2 = 0 then ∅
  else {1 + ((w.1 : ℝ) - 1 / 16) / (w.2 : ℝ), 1 + ((w.1 : ℝ) - 16) / (w.2 : ℝ)}

lemma card_tauThresholdSlices_le (w : Vec2) : (tauThresholdSlices w).card ≤ 2 := by
  unfold tauThresholdSlices
  split_ifs
  · simp
  · exact le_trans (Finset.card_insert_le _ _) (by simp)

/-- Complete finset of vertical slice points `Ξ(w, c)` for an `n`-step path. -/
noncomputable def pathVertSlicesFinset {k n : ℕ} (P : Fin k → Finset ℕ) (lam : Fin k → ℝ) (Y : ℝ)
    (w : Fin (n + 1) → Vec2) (c : Fin (n + 1) → Fin k → Finset ℕ) : Finset ℝ :=
  Finset.univ.biUnion fun t : Fin (n + 1) =>
    tauThresholdSlices (w t) ∪ goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t)

/-- Indexed vertical slices `Ξ : Fin N_v → ℝ`. -/
noncomputable def pathVertSlices {k n : ℕ} (P : Fin k → Finset ℕ) (lam : Fin k → ℝ) (Y : ℝ)
    (w : Fin (n + 1) → Vec2) (c : Fin (n + 1) → Fin k → Finset ℕ) :
    Fin (pathVertSlicesFinset P lam Y w c).card → ℝ :=
  fun idx => ((pathVertSlicesFinset P lam Y w c).equivFin.symm idx).val

/-- Unified path indicator supporting both all-good paths (`some true`), bad-start steps (`some false`),
and unchecked vertices (`none`). -/
noncomputable def pathIndGeneral {k n : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ)
    (Y α_h : ℝ) (phaseMode : Fin (n + 1) → Option Bool)
    (w : Fin (n + 1) → Vec2) (c : Fin (n + 1) → Fin k → Finset ℕ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  if ∀ t : Fin (n + 1),
      isRelVecActive p.1 p.2.1 p.2.2 α_h (w t) ∧
      match phaseMode t with
      | none => True
      | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)
      | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)
  then 1 else 0

lemma pathIndGeneral_measurable_and_bounds {k n : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ)
    {Y : ℝ} (hY : 0 ≤ Y) (α_h : ℝ) (phaseMode : Fin (n + 1) → Option Bool)
    (w : Fin (n + 1) → Vec2) (c : Fin (n + 1) → Fin k → Finset ℕ) :
    Measurable (pathIndGeneral P V_i lam Y α_h phaseMode w c) ∧
    ∀ p : ℝ × ℝ × ℝ, 0 ≤ pathIndGeneral P V_i lam Y α_h phaseMode w c p ∧
      pathIndGeneral P V_i lam Y α_h phaseMode w c p ≤ 1 := by
  refine ⟨?_, fun p => by unfold pathIndGeneral; split_ifs <;> norm_num⟩
  have hset_meas : MeasurableSet {p : ℝ × ℝ × ℝ |
      ∀ t : Fin (n + 1),
        isRelVecActive p.1 p.2.1 p.2.2 α_h (w t) ∧
        match phaseMode t with
        | none => True
        | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)
        | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)} := by
    have hrew : {p : ℝ × ℝ × ℝ |
        ∀ t : Fin (n + 1),
          isRelVecActive p.1 p.2.1 p.2.2 α_h (w t) ∧
          match phaseMode t with
          | none => True
          | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)
          | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)} =
        ⋂ t : Fin (n + 1),
          ({p : ℝ × ℝ × ℝ | isRelVecActive p.1 p.2.1 p.2.2 α_h (w t)} ∩
           {p : ℝ × ℝ × ℝ |
             match phaseMode t with
             | none => True
             | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)
             | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p.2.2)}) := by
      ext p; simp
    rw [hrew]
    refine MeasurableSet.iInter fun t => MeasurableSet.inter ?_ ?_
    · have hcont_tau : Measurable (fun p : ℝ × ℝ × ℝ => tauPlusR p.2.2 (w t)) := by
        unfold tauPlusR
        exact measurable_const.add ((measurable_const.sub (measurable_snd.comp measurable_snd)).mul measurable_const)
      set f1 : ℝ × ℝ × ℝ → ℝ := fun p => p.1 * tauPlusR p.2.2 (w t)
      set f2 : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1 * tauPlusR p.2.2 (w t) + α_h * (((w t).2 : ℝ) / p.1)
      have h1 : Measurable f1 := measurable_fst.mul hcont_tau
      have h2 : Measurable f2 :=
        ((measurable_fst.comp measurable_snd).mul hcont_tau).add
          (measurable_const.mul (measurable_const.div measurable_fst))
      unfold isRelVecActive
      have heq : {p : ℝ × ℝ × ℝ | IsPrimitive (w t) ∧ 1 ≤ p.1 * tauPlusR p.2.2 (w t) ∧
          p.1 * tauPlusR p.2.2 (w t) ≤ 16 ∧
          1 ≤ p.2.1 * tauPlusR p.2.2 (w t) + α_h * (((w t).2 : ℝ) / p.1) ∧
          p.2.1 * tauPlusR p.2.2 (w t) + α_h * (((w t).2 : ℝ) / p.1) ≤ 2} =
        {p : ℝ × ℝ × ℝ | IsPrimitive (w t)} ∩
        ((f1 ⁻¹' Set.Ici 1) ∩ (f1 ⁻¹' Set.Iic 16) ∩ (f2 ⁻¹' Set.Ici 1) ∩ (f2 ⁻¹' Set.Iic 2)) := by
        ext p; simp [f1, f2, and_assoc]
      rw [heq]
      exact (MeasurableSet.const _).inter
        ((((h1 measurableSet_Ici).inter (h1 measurableSet_Iic)).inter (h2 measurableSet_Ici)).inter
          (h2 measurableSet_Iic))
    · have hgood := measurableSet_isGoodPhase_rhoRatio P V_i lam hY (w t) (bezoutComp (w t)) (c t)
      cases hpm : phaseMode t with
      | none => exact MeasurableSet.univ
      | some b =>
        cases b
        · exact (measurable_snd.comp measurable_snd) hgood.compl
        · exact (measurable_snd.comp measurable_snd) hgood
  exact Measurable.ite hset_meas measurable_const measurable_const

/-- Convexity and domain bounds for `RootAverage.gridCell M₁ M₂ cell`. -/
lemma gridCell_bounds_and_convex {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (cell : Fin M₁ × Fin M₁ × Fin M₂) :
    (∀ p ∈ gridCell M₁ M₂ cell,
      p.1 ∈ Set.Icc (1 : ℝ) 16 ∧ p.2.1 ∈ Set.Icc (1 : ℝ) 2 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ p₁ ∈ gridCell M₁ M₂ cell, ∀ p₂ ∈ gridCell M₁ M₂ cell, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ((1 - θ) * p₁.1 + θ * p₂.1, (1 - θ) * p₁.2.1 + θ * p₂.2.1,
        (1 - θ) * p₁.2.2 + θ * p₂.2.2) ∈ gridCell M₁ M₂ cell) := by
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (show 0 < M₁ by omega)
  have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (show 0 < M₂ by omega)
  have hIcc_conv : ∀ {a b x y θ : ℝ}, a ≤ x → x ≤ b → a ≤ y → y ≤ b → 0 ≤ θ → θ ≤ 1 →
      a ≤ (1 - θ) * x + θ * y ∧ (1 - θ) * x + θ * y ≤ b := fun hax hxb hay hyb h0 h1 =>
    ⟨by nlinarith, by nlinarith⟩
  have hIco_conv : ∀ {a b x y θ : ℝ}, a ≤ x → x < b → a ≤ y → y < b → 0 ≤ θ → θ ≤ 1 →
      a ≤ (1 - θ) * x + θ * y ∧ (1 - θ) * x + θ * y < b := by
    intro a b x y θ hax hxb hay hyb h0 h1
    refine ⟨by nlinarith, ?_⟩
    by_cases hθ0 : θ = 0
    · rw [hθ0]; linarith
    · have hθpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
      nlinarith
  constructor
  · rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    have h1 : (cell.1.val + 1 : ℕ) ≤ M₁ := cell.1.isLt
    have h2 : (cell.2.1.val + 1 : ℕ) ≤ M₁ := cell.2.1.isLt
    have h3 : (cell.2.2.val + 1 : ℕ) ≤ M₂ := cell.2.2.isLt
    have hx_sub : x ∈ Set.Icc (gridXLo M₁ cell.1) (gridXHi M₁ cell.1) := by
      unfold gridCellX at hx; split_ifs at hx
      · exact hx
      · exact Set.Ico_subset_Icc_self hx
    have hy_sub : y ∈ Set.Icc (gridYLo M₁ cell.2.1) (gridYHi M₁ cell.2.1) := by
      unfold gridCellY at hy; split_ifs at hy
      · exact hy
      · exact Set.Ico_subset_Icc_self hy
    have hz_sub : z ∈ Set.Icc (gridZLo M₂ cell.2.2) (gridZHi M₂ cell.2.2) :=
      Set.Ico_subset_Icc_self hz
    have hXhi : gridXHi M₁ cell.1 ≤ 16 := by
      unfold gridXHi
      have hle : ((cell.1.val + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast h1
      have : ((cell.1.val + 1 : ℕ) : ℝ) * (15 / (M₁ : ℝ)) ≤ (M₁ : ℝ) * (15 / (M₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      rw [mul_div_cancel₀ _ hM₁_pos.ne'] at this; linarith
    have hYhi : gridYHi M₁ cell.2.1 ≤ 2 := by
      unfold gridYHi
      have hle : ((cell.2.1.val + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast h2
      have : ((cell.2.1.val + 1 : ℕ) : ℝ) * (1 / (M₁ : ℝ)) ≤ (M₁ : ℝ) * (1 / (M₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      rw [mul_div_cancel₀ _ hM₁_pos.ne'] at this; linarith
    have hZhi : gridZHi M₂ cell.2.2 ≤ 1 := by
      unfold gridZHi
      have hle : ((cell.2.2.val + 1 : ℕ) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast h3
      have : ((cell.2.2.val + 1 : ℕ) : ℝ) * (1 / (M₂ : ℝ)) ≤ (M₂ : ℝ) * (1 / (M₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      rw [mul_div_cancel₀ _ hM₂_pos.ne'] at this; linarith
    refine ⟨⟨?_, hx_sub.2.trans hXhi⟩, ⟨?_, hy_sub.2.trans hYhi⟩, ⟨?_, hz_sub.2.trans hZhi⟩⟩
    · unfold gridXLo at hx_sub; linarith [hx_sub.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) cell.1.val) (by positivity : (0 : ℝ) ≤ 15 / (M₁ : ℝ))]
    · unfold gridYLo at hy_sub; linarith [hy_sub.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) cell.2.1.val) (by positivity : (0 : ℝ) ≤ 1 / (M₁ : ℝ))]
    · unfold gridZLo at hz_sub; linarith [hz_sub.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) cell.2.2.val) (by positivity : (0 : ℝ) ≤ 1 / (M₂ : ℝ))]
  · rintro ⟨x₁, y₁, z₁⟩ ⟨hx₁, hy₁, hz₁⟩ ⟨x₂, y₂, z₂⟩ ⟨hx₂, hy₂, hz₂⟩ θ ⟨hθ0, hθ1⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold gridCellX at hx₁ hx₂ ⊢; split_ifs at hx₁ hx₂ ⊢
      · exact hIcc_conv hx₁.1 hx₁.2 hx₂.1 hx₂.2 hθ0 hθ1
      · exact hIco_conv hx₁.1 hx₁.2 hx₂.1 hx₂.2 hθ0 hθ1
    · unfold gridCellY at hy₁ hy₂ ⊢; split_ifs at hy₁ hy₂ ⊢
      · exact hIcc_conv hy₁.1 hy₁.2 hy₂.1 hy₂.2 hθ0 hθ1
      · exact hIco_conv hy₁.1 hy₁.2 hy₂.1 hy₂.2 hθ0 hθ1
    · exact hIco_conv hz₁.1 hz₁.2 hz₂.1 hz₂.2 hθ0 hθ1

/-- Boundary cells intersecting any curve of `pathGammaT`, `pathGammaS`, or `pathVertSlices`. -/
noncomputable def pathBdryCells {k n : ℕ} (M₁ M₂ : ℕ) (P : Fin k → Finset ℕ) (lam : Fin k → ℝ)
    (Y α_h : ℝ) (w : Fin (n + 1) → Vec2) (c : Fin (n + 1) → Fin k → Finset ℕ) :
    Finset (Fin M₁ × Fin M₁ × Fin M₂) :=
  Finset.univ.filter fun cell =>
    (∃ m : Fin (2 * (n + 1)), ∃ p ∈ gridCell M₁ M₂ cell, p.2.1 = pathGammaT α_h w m p.1 p.2.2) ∨
    (∃ m : Fin (2 * (n + 1)), ∃ p ∈ gridCell M₁ M₂ cell, p.1 = pathGammaS w m p.2.1 p.2.2) ∨
    (∃ m : Fin (pathVertSlicesFinset P lam Y w c).card,
      ∃ p ∈ gridCell M₁ M₂ cell, p.2.2 = pathVertSlices P lam Y w c m)

/-- **IVT Cell Constancy Off `pathBdryCells`**:
if `cell ∉ pathBdryCells`, then `pathIndGeneral` is CONSTANT on `gridCell M₁ M₂ cell`! -/
lemma pathIndGeneral_const_off_bdryCells {k n M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {P : Fin k → Finset ℕ} {V_i lam : Fin k → ℝ} {Y α_h : ℝ} (hY : 0 < Y)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (phaseMode : Fin (n + 1) → Option Bool)
    {w : Fin (n + 1) → Vec2} {c : Fin (n + 1) → Fin k → Finset ℕ}
    (hc_sub : ∀ t i, c t i ⊆ P i)
    {cell : Fin M₁ × Fin M₁ × Fin M₂}
    (hnotB : cell ∉ pathBdryCells M₁ M₂ P lam Y α_h w c) :
    ∃ v : ℝ, ∀ p ∈ gridCell M₁ M₂ cell, pathIndGeneral P V_i lam Y α_h phaseMode w c p = v := by
  by_cases hne : (gridCell M₁ M₂ cell).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine ⟨pathIndGeneral P V_i lam Y α_h phaseMode w c p₀, fun p hp => ?_⟩
    have hcell_info := gridCell_bounds_and_convex hM₁ hM₂ cell
    have hno_curve :
        (∀ m : Fin (2 * (n + 1)), ∀ q ∈ gridCell M₁ M₂ cell, q.2.1 ≠ pathGammaT α_h w m q.1 q.2.2) ∧
        (∀ m : Fin (2 * (n + 1)), ∀ q ∈ gridCell M₁ M₂ cell, q.1 ≠ pathGammaS w m q.2.1 q.2.2) ∧
        (∀ x ∈ pathVertSlicesFinset P lam Y w c, ∀ q ∈ gridCell M₁ M₂ cell, q.2.2 ≠ x) := by
      unfold pathBdryCells at hnotB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hnotB
      refine ⟨hnotB.1, hnotB.2.1, fun x hx q hq hqx => ?_⟩
      let idx := (pathVertSlicesFinset P lam Y w c).equivFin ⟨x, hx⟩
      have hval : pathVertSlices P lam Y w c idx = x := by
        unfold pathVertSlices; simp [idx]
      exact hnotB.2.2 idx q hq (hqx.trans hval.symm)
    -- Symmetric implication: if the predicate holds at `p₁ ∈ cell`, it holds at `p₂ ∈ cell`!
    have himp : ∀ p₁ ∈ gridCell M₁ M₂ cell, ∀ p₂ ∈ gridCell M₁ M₂ cell,
        (∀ t : Fin (n + 1), isRelVecActive p₁.1 p₁.2.1 p₁.2.2 α_h (w t) ∧
          match phaseMode t with
          | none => True
          | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₁.2.2)
          | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₁.2.2)) →
        (∀ t : Fin (n + 1), isRelVecActive p₂.1 p₂.2.1 p₂.2.2 α_h (w t) ∧
          match phaseMode t with
          | none => True
          | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₂.2.2)
          | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₂.2.2)) := by
      intro p₁ hp₁ p₂ hp₂ h1 t
      have ht1 := h1 t
      have hp₁_b := hcell_info.1 p₁ hp₁
      have hp₂_b := hcell_info.1 p₂ hp₂
      have htau1 := isRelVecActive_tau_bounds hp₁_b.1.1 hp₁_b.1.2 ht1.1
      let r_lo : ℝ := min p₁.2.2 p₂.2.2
      let r_hi : ℝ := max p₁.2.2 p₂.2.2
      have hr_le : r_lo ≤ r_hi := min_le_max
      have hr_sub01 : Set.Icc r_lo r_hi ⊆ Set.Icc (0 : ℝ) 1 := fun r hr =>
        ⟨le_trans (le_min hp₁_b.2.2.1 hp₂_b.2.2.1) hr.1,
         hr.2.trans (max_le hp₁_b.2.2.2 hp₂_b.2.2.2)⟩
      have hr_in_cell : ∀ r ∈ Set.Icc r_lo r_hi, ∃ q ∈ gridCell M₁ M₂ cell, q.2.2 = r := by
        intro r hr
        by_cases heq : p₁.2.2 = p₂.2.2
        · have hr_eq : r = p₁.2.2 := le_antisymm (hr.2.trans (by simp [r_hi, heq]))
            ((by simp [r_lo, heq] : p₁.2.2 ≤ r_lo).trans hr.1)
          exact ⟨p₁, hp₁, hr_eq.symm⟩
        · rcases lt_or_gt_of_ne heq with hlt | hgt
          · have hlo : r_lo = p₁.2.2 := min_eq_left hlt.le
            have hhi : r_hi = p₂.2.2 := max_eq_right hlt.le
            let θ : ℝ := (r - p₁.2.2) / (p₂.2.2 - p₁.2.2)
            have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (sub_nonneg.mpr (hlo ▸ hr.1)) (sub_pos.mpr hlt).le,
               (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hhi ▸ hr.2])⟩
            refine ⟨_, hcell_info.2 p₁ hp₁ p₂ hp₂ θ hθ, ?_⟩
            dsimp only [θ]; field_simp [(sub_pos.mpr hlt).ne']; ring
          · have hlo : r_lo = p₂.2.2 := min_eq_right hgt.le
            have hhi : r_hi = p₁.2.2 := max_eq_left hgt.le
            let θ : ℝ := (p₁.2.2 - r) / (p₁.2.2 - p₂.2.2)
            have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨div_nonneg (sub_nonneg.mpr (hhi ▸ hr.2)) (sub_pos.mpr hgt).le,
               (div_le_one (sub_pos.mpr hgt)).mpr (by linarith [hlo ▸ hr.1])⟩
            refine ⟨_, hcell_info.2 p₁ hp₁ p₂ hp₂ θ hθ, ?_⟩
            dsimp only [θ]; field_simp [(sub_pos.mpr hgt).ne']; ring
      have hdisj_slices : ∀ x ∈ pathVertSlicesFinset P lam Y w c, x ∉ Set.Icc r_lo r_hi := by
        intro x hx hmem
        obtain ⟨q, hq, hqx⟩ := hr_in_cell x hmem
        exact hno_curve.2.2 x hx q hq hqx
      -- Step A: `tauPlusR r (w t) ∈ [1/16, 16]` for EVERY `r ∈ [r_lo, r_hi]`!
      have htau_seg : ∀ r ∈ Set.Icc r_lo r_hi, (1 : ℝ) / 16 ≤ tauPlusR r (w t) ∧ tauPlusR r (w t) ≤ 16 := by
        intro r hr
        by_cases hw2_0 : (w t).2 = 0
        · have hconst : tauPlusR r (w t) = tauPlusR p₁.2.2 (w t) := by unfold tauPlusR; rw [hw2_0]; simp
          rw [hconst]; exact htau1
        · have hw2_neR : ((w t).2 : ℝ) ≠ 0 := by exact_mod_cast hw2_0
          have hcont_tau : ContinuousOn (fun x => tauPlusR x (w t)) (Set.Icc r_lo r_hi) := by
            unfold tauPlusR
            exact continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
          have hno_root : ∀ (c_val : ℝ), c_val ∈ ({(1 : ℝ) / 16, 16} : Finset ℝ) →
              ∀ r_star ∈ Set.Icc r_lo r_hi, tauPlusR r_star (w t) ≠ c_val := by
            intro c_val hc_val r_star hr_star heq
            have hr_eq : r_star = 1 + (((w t).1 : ℝ) - c_val) / ((w t).2 : ℝ) := by
              unfold tauPlusR at heq
              have h1 : (r_star - 1) * ((w t).2 : ℝ) = ((w t).1 : ℝ) - c_val := by linarith
              have h2 := eq_div_of_mul_eq hw2_neR h1
              linarith
            have hmem_sl : r_star ∈ pathVertSlicesFinset P lam Y w c := by
              unfold pathVertSlicesFinset
              refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_union_left _ ?_⟩
              unfold tauThresholdSlices
              rw [ite_eq_right hw2_0, hr_eq]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_val ⊢
              rcases hc_val with rfl | rfl <;> simp
            exact hdisj_slices r_star hmem_sl hr_star
          have hp1_in : p₁.2.2 ∈ Set.Icc r_lo r_hi := ⟨min_le_left _ _, le_max_left _ _⟩
          constructor
          · by_contra hlt
            push Not at hlt
            rcases le_total p₁.2.2 r with hpr | hrp
            · obtain ⟨r_star, hr_s, heq⟩ := intermediate_value_Icc' hpr
                (hcont_tau.mono (Set.Icc_subset_Icc hp1_in.1 hr.2)) ⟨hlt.le, htau1.1⟩
              exact hno_root (1 / 16) (by simp) r_star (Set.Icc_subset_Icc hp1_in.1 hr.2 hr_s) heq
            · obtain ⟨r_star, hr_s, heq⟩ := intermediate_value_Icc hrp
                (hcont_tau.mono (Set.Icc_subset_Icc hr.1 hp1_in.2)) ⟨hlt.le, htau1.1⟩
              exact hno_root (1 / 16) (by simp) r_star (Set.Icc_subset_Icc hr.1 hp1_in.2 hr_s) heq
          · by_contra hgt
            push Not at hgt
            rcases le_total p₁.2.2 r with hpr | hrp
            · obtain ⟨r_star, hr_s, heq⟩ := intermediate_value_Icc hpr
                (hcont_tau.mono (Set.Icc_subset_Icc hp1_in.1 hr.2)) ⟨htau1.2, hgt.le⟩
              exact hno_root 16 (by simp) r_star (Set.Icc_subset_Icc hp1_in.1 hr.2 hr_s) heq
            · obtain ⟨r_star, hr_s, heq⟩ := intermediate_value_Icc' hrp
                (hcont_tau.mono (Set.Icc_subset_Icc hr.1 hp1_in.2)) ⟨htau1.2, hgt.le⟩
              exact hno_root 16 (by simp) r_star (Set.Icc_subset_Icc hr.1 hp1_in.2 hr_s) heq
      -- Step B: Good-phase constancy on `[r_lo, r_hi]` via `isGoodPhase_rhoRatio_const_of_disjoint_slices`!
      have hphase_iff :
          isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₁.2.2) ↔
          isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₂.2.2) := by
        have hdisj_gp : ∀ x ∈ goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t),
            x ∉ Set.Icc r_lo r_hi := fun x hx =>
          hdisj_slices x (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_union_right _ hx⟩)
        have hconst := isGoodPhase_rhoRatio_const_of_disjoint_slices V_i lam hY hP_prime (hc_sub t)
          (det2_bezoutComp ht1.1.1) hr_le hr_sub01 htau_seg hdisj_gp
        rcases le_total p₁.2.2 p₂.2.2 with hle | hge
        · have h1' : r_lo = p₁.2.2 := min_eq_left hle
          have h2' : r_hi = p₂.2.2 := max_eq_right hle
          rwa [h1', h2'] at hconst
        · have h1' : r_lo = p₂.2.2 := min_eq_right hge
          have h2' : r_hi = p₁.2.2 := max_eq_left hge
          rw [h1', h2'] at hconst; exact hconst.symm
      -- Step C: Segment IVT along `seg(θ) = (1 - θ) p₁ + θ p₂ ∈ gridCell M₁ M₂ cell` for all 4 inequalities!
      let seg : ℝ → ℝ × ℝ × ℝ := fun θ =>
        ((1 - θ) * p₁.1 + θ * p₂.1, (1 - θ) * p₁.2.1 + θ * p₂.2.1, (1 - θ) * p₁.2.2 + θ * p₂.2.2)
      have hseg_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, seg θ ∈ gridCell M₁ M₂ cell :=
        fun θ hθ => hcell_info.2 p₁ hp₁ p₂ hp₂ θ hθ
      have hseg_tau_eq : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          tauSafe (w t) (seg θ).2.2 = tauPlusR (seg θ).2.2 (w t) ∧
          (1 : ℝ) / 16 ≤ tauPlusR (seg θ).2.2 (w t) := by
        intro θ hθ
        have hr_m : (seg θ).2.2 ∈ Set.Icc r_lo r_hi :=
          ⟨by dsimp [seg]; nlinarith [min_le_left p₁.2.2 p₂.2.2, min_le_right p₁.2.2 p₂.2.2, hθ.1, hθ.2],
           by dsimp [seg]; nlinarith [le_max_left p₁.2.2 p₂.2.2, le_max_right p₁.2.2 p₂.2.2, hθ.1, hθ.2]⟩
        have ht_b := htau_seg _ hr_m
        exact ⟨max_eq_left (by linarith [ht_b.1]), ht_b.1⟩
      have hcont_s : ContinuousOn (fun θ => (seg θ).1) (Set.Icc 0 1) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
      have hcont_t0 : ContinuousOn (fun θ => (seg θ).2.1) (Set.Icc 0 1) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
      have hcont_r : ContinuousOn (fun θ => (seg θ).2.2) (Set.Icc 0 1) :=
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
      have hcont_tauS : ContinuousOn (fun θ => tauSafe (w t) (seg θ).2.2) (Set.Icc 0 1) := by
        unfold tauSafe tauPlusR
        exact ContinuousOn.sup (continuousOn_const.add ((continuousOn_const.sub hcont_r).mul continuousOn_const))
          continuousOn_const
      -- Indices `m_s0 = 2*t`, `m_s1 = 2*t+1`.
      let m0 : Fin (2 * (n + 1)) := ⟨2 * t.val, by omega⟩
      let m1 : Fin (2 * (n + 1)) := ⟨2 * t.val + 1, by omega⟩
      have hm0_div : (⟨m0.val / 2, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by simp [m0])
      have hm1_div : (⟨m1.val / 2, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by simp [m1]; omega)
      have hm0_mod : m0.val % 2 = 0 := by simp [m0]
      have hm1_mod : m1.val % 2 ≠ 0 := by simp [m1]
      have hseg0 : seg 0 = p₁ := by ext <;> simp [seg]
      have hseg1 : seg 1 = p₂ := by ext <;> simp [seg]
      have htau2_pos : 0 < tauPlusR p₂.2.2 (w t) := by
        have := (hseg_tau_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).2; rw [hseg1] at this; linarith
      have htau1_pos : 0 < tauPlusR p₁.2.2 (w t) := by linarith [htau1.1]
      have hs_lo2 : 1 ≤ p₂.1 * tauPlusR p₂.2.2 (w t) := by
        by_contra hlt; push Not at hlt
        let g : ℝ → ℝ := fun θ => (seg θ).1 - pathGammaS w m0 (seg θ).2.1 (seg θ).2.2
        have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
          hcont_s.sub (by
            have : (fun θ => pathGammaS w m0 (seg θ).2.1 (seg θ).2.2) = fun θ => 1 / tauSafe (w t) (seg θ).2.2 := by
              funext θ; unfold pathGammaS; rw [ite_eq_left hm0_mod, hm0_div]
            rw [this]; exact continuousOn_const.div hcont_tauS fun θ _ => (tauSafe_pos _ _).ne')
        have hg0 : 0 ≤ g 0 := by
          dsimp only [g]; rw [hseg0]; unfold pathGammaS; rw [ite_eq_left hm0_mod, hm0_div]
          have hts := (hseg_tau_eq 0 (Set.left_mem_Icc.mpr zero_le_one)).1; rw [hseg0] at hts; rw [hts]
          rw [sub_nonneg, div_le_iff₀ htau1_pos]; linarith [ht1.1.2.1]
        have hg1 : g 1 < 0 := by
          dsimp only [g]; rw [hseg1]; unfold pathGammaS; rw [ite_eq_left hm0_mod, hm0_div]
          have hts := (hseg_tau_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).1; rw [hseg1] at hts; rw [hts]
          rw [sub_lt_zero, lt_div_iff₀ htau2_pos]; linarith
        obtain ⟨θ_s, hθ_s, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont ⟨hg1.le, hg0⟩
        exact hno_curve.2.1 m0 (seg θ_s) (hseg_mem θ_s hθ_s) (sub_eq_zero.mp hgs)
      have hs_hi2 : p₂.1 * tauPlusR p₂.2.2 (w t) ≤ 16 := by
        by_contra hgt; push Not at hgt
        let g : ℝ → ℝ := fun θ => (seg θ).1 - pathGammaS w m1 (seg θ).2.1 (seg θ).2.2
        have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
          hcont_s.sub (by
            have : (fun θ => pathGammaS w m1 (seg θ).2.1 (seg θ).2.2) = fun θ => 16 / tauSafe (w t) (seg θ).2.2 := by
              funext θ; unfold pathGammaS; rw [ite_eq_right hm1_mod, hm1_div]
            rw [this]; exact continuousOn_const.div hcont_tauS fun θ _ => (tauSafe_pos _ _).ne')
        have hg0 : g 0 ≤ 0 := by
          dsimp only [g]; rw [hseg0]; unfold pathGammaS; rw [ite_eq_right hm1_mod, hm1_div]
          have hts := (hseg_tau_eq 0 (Set.left_mem_Icc.mpr zero_le_one)).1; rw [hseg0] at hts; rw [hts]
          rw [sub_nonpos, le_div_iff₀ htau1_pos]; linarith [ht1.1.2.2.1]
        have hg1 : 0 < g 1 := by
          dsimp only [g]; rw [hseg1]; unfold pathGammaS; rw [ite_eq_right hm1_mod, hm1_div]
          have hts := (hseg_tau_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).1; rw [hseg1] at hts; rw [hts]
          rw [sub_pos, div_lt_iff₀ htau2_pos]; linarith
        obtain ⟨θ_s, hθ_s, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0, hg1.le⟩
        exact hno_curve.2.1 m1 (seg θ_s) (hseg_mem θ_s hθ_s) (sub_eq_zero.mp hgs)
      have hseg_s_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (seg θ).1 ≠ 0 := fun θ hθ =>
        by linarith [(hcell_info.1 (seg θ) (hseg_mem θ hθ)).1.1]
      have ht_lo2 : 1 ≤ p₂.2.1 * tauPlusR p₂.2.2 (w t) + α_h * (((w t).2 : ℝ) / p₂.1) := by
        by_contra hlt; push Not at hlt
        let g : ℝ → ℝ := fun θ => (seg θ).2.1 - pathGammaT α_h w m0 (seg θ).1 (seg θ).2.2
        have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
          hcont_t0.sub (by
            have : (fun θ => pathGammaT α_h w m0 (seg θ).1 (seg θ).2.2) =
                fun θ => (1 - α_h * ((w t).2 : ℝ) / (seg θ).1) / tauSafe (w t) (seg θ).2.2 := by
              funext θ; unfold pathGammaT; rw [ite_eq_left hm0_mod, hm0_div]
            rw [this]
            exact (continuousOn_const.sub (continuousOn_const.div hcont_s hseg_s_ne)).div
              hcont_tauS fun θ _ => (tauSafe_pos _ _).ne')
        have hg0 : 0 ≤ g 0 := by
          dsimp only [g]; rw [hseg0]; unfold pathGammaT; rw [ite_eq_left hm0_mod, hm0_div]
          have hts := (hseg_tau_eq 0 (Set.left_mem_Icc.mpr zero_le_one)).1; rw [hseg0] at hts; rw [hts]
          rw [sub_nonneg, div_le_iff₀ htau1_pos]
          have hrew : α_h * ((w t).2 : ℝ) / p₁.1 = α_h * (((w t).2 : ℝ) / p₁.1) := by ring
          linarith [ht1.1.2.2.2.1]
        have hg1 : g 1 < 0 := by
          dsimp only [g]; rw [hseg1]; unfold pathGammaT; rw [ite_eq_left hm0_mod, hm0_div]
          have hts := (hseg_tau_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).1; rw [hseg1] at hts; rw [hts]
          rw [sub_lt_zero, lt_div_iff₀ htau2_pos]
          have hrew : α_h * ((w t).2 : ℝ) / p₂.1 = α_h * (((w t).2 : ℝ) / p₂.1) := by ring
          linarith
        obtain ⟨θ_s, hθ_s, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont ⟨hg1.le, hg0⟩
        exact hno_curve.1 m0 (seg θ_s) (hseg_mem θ_s hθ_s) (sub_eq_zero.mp hgs)
      have ht_hi2 : p₂.2.1 * tauPlusR p₂.2.2 (w t) + α_h * (((w t).2 : ℝ) / p₂.1) ≤ 2 := by
        by_contra hgt; push Not at hgt
        let g : ℝ → ℝ := fun θ => (seg θ).2.1 - pathGammaT α_h w m1 (seg θ).1 (seg θ).2.2
        have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
          hcont_t0.sub (by
            have : (fun θ => pathGammaT α_h w m1 (seg θ).1 (seg θ).2.2) =
                fun θ => (2 - α_h * ((w t).2 : ℝ) / (seg θ).1) / tauSafe (w t) (seg θ).2.2 := by
              funext θ; unfold pathGammaT; rw [ite_eq_right hm1_mod, hm1_div]
            rw [this]
            exact (continuousOn_const.sub (continuousOn_const.div hcont_s hseg_s_ne)).div
              hcont_tauS fun θ _ => (tauSafe_pos _ _).ne')
        have hg0 : g 0 ≤ 0 := by
          dsimp only [g]; rw [hseg0]; unfold pathGammaT; rw [ite_eq_right hm1_mod, hm1_div]
          have hts := (hseg_tau_eq 0 (Set.left_mem_Icc.mpr zero_le_one)).1; rw [hseg0] at hts; rw [hts]
          rw [sub_nonpos, le_div_iff₀ htau1_pos]
          have hrew : α_h * ((w t).2 : ℝ) / p₁.1 = α_h * (((w t).2 : ℝ) / p₁.1) := by ring
          linarith [ht1.1.2.2.2.2]
        have hg1 : 0 < g 1 := by
          dsimp only [g]; rw [hseg1]; unfold pathGammaT; rw [ite_eq_right hm1_mod, hm1_div]
          have hts := (hseg_tau_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).1; rw [hseg1] at hts; rw [hts]
          rw [sub_pos, div_lt_iff₀ htau2_pos]
          have hrew : α_h * ((w t).2 : ℝ) / p₂.1 = α_h * (((w t).2 : ℝ) / p₂.1) := by ring
          linarith
        obtain ⟨θ_s, hθ_s, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0, hg1.le⟩
        exact hno_curve.1 m1 (seg θ_s) (hseg_mem θ_s hθ_s) (sub_eq_zero.mp hgs)
      refine ⟨⟨ht1.1.1, hs_lo2, hs_hi2, ht_lo2, ht_hi2⟩, ?_⟩
      have hpm2 := ht1.2
      cases hpm : phaseMode t with
      | none => trivial
      | some b =>
        rw [hpm] at hpm2
        cases b
        · exact fun h => hpm2 (hphase_iff.mpr h)
        · exact hphase_iff.mp hpm2
    unfold pathIndGeneral
    by_cases h0 : ∀ t : Fin (n + 1), isRelVecActive p₀.1 p₀.2.1 p₀.2.2 α_h (w t) ∧
        match phaseMode t with
        | none => True
        | some true => isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₀.2.2)
        | some false => ¬ isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) p₀.2.2)
    · rw [ite_eq_left h0, ite_eq_left (himp p₀ hp₀ p hp h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun hp' => h0 (himp p hp p₀ hp₀ hp'))]
  · refine ⟨0, fun p hp => absurd ⟨p, hp⟩ hne⟩

/-- Cardinality bound on `pathVertSlicesFinset` for any `n`-step path. -/
lemma card_pathVertSlicesFinset_le {k n : ℕ} {J : Fin k → ℕ}
    {P : Fin k → Finset ℕ} (lam : Fin k → ℝ) {Y D_max S_card S_prod : ℝ}
    (hY : 1 ≤ Y) (hD : 1 ≤ D_max) (hSc : 1 ≤ S_card) (hSp : 1 ≤ S_prod)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hP_ne : ∀ i, (P i).Nonempty)
    (hP_prod_card : (∏ i : Fin k, ((P i).card : ℝ)) ≤ S_card)
    (hP_prod_max : ∀ S : Finset (Fin k), ∀ x : (i : S) → ℕ, (∀ i, x i ∈ P i.1) →
      ((∏ i, x i : ℕ) : ℝ) ≤ S_prod)
    {w : Fin (n + 1) → Vec2} {c : Fin (n + 1) → Fin k → Finset ℕ}
    (hc_act : ∀ t, c t ∈ activeTuples P J)
    (hd_le : ∀ t, ∀ d ∈ D_set_of (c t), (d : ℝ) ≤ 2 * D_max) :
    ((pathVertSlicesFinset P lam Y w c).card : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (2 + 4096 * (shimProd J : ℝ) * D_max * Y ^ 2 +
        (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D_max * S_card ^ 3 * S_prod ^ 2) := by
  unfold pathVertSlicesFinset
  have h1 : ((Finset.univ.biUnion fun t : Fin (n + 1) =>
      tauThresholdSlices (w t) ∪ goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t)).card : ℝ) ≤
      ∑ t : Fin (n + 1), (((tauThresholdSlices (w t)).card : ℝ) +
        ((goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t)).card : ℝ)) := by
    have hnat : (Finset.univ.biUnion fun t : Fin (n + 1) =>
        tauThresholdSlices (w t) ∪ goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t)).card ≤
        ∑ t : Fin (n + 1), ((tauThresholdSlices (w t)).card +
          (goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t)).card) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => Finset.card_union_le _ _)
    exact_mod_cast hnat
  refine h1.trans ?_
  calc ∑ t : Fin (n + 1), (((tauThresholdSlices (w t)).card : ℝ) +
          ((goodPhaseSlicePoints P lam Y (w t) (bezoutComp (w t)) (c t)).card : ℝ))
      ≤ ∑ _t : Fin (n + 1), (2 + 4096 * (shimProd J : ℝ) * D_max * Y ^ 2 +
          (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D_max * S_card ^ 3 * S_prod ^ 2) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have ht1 : ((tauThresholdSlices (w t)).card : ℝ) ≤ 2 := by exact_mod_cast card_tauThresholdSlices_le (w t)
        have hc_card : ∀ i, (c t i).card = J i + 1 := fun i =>
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hc_act t) i)).2
        have ht2 := card_goodPhaseSlicePoints_le lam (w t) (bezoutComp (w t)) hY hD hSc hSp
          hlam_nn hP_ne hc_card (hd_le t) hP_prod_card hP_prod_max
        linarith
    _ = ((n + 1 : ℕ) : ℝ) * (2 + 4096 * (shimProd J : ℝ) * D_max * Y ^ 2 +
          (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D_max * S_card ^ 3 * S_prod ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 3C.5 Physical Moment Trace Identity, Integrand Identification & Proposition 3.3 -/

/-- Exact trace identity equating the physical `2R`-step basepoint moment trace to the
`meshClosedWalks`-summed `pathBasepoints` average. -/
private lemma physMomentTrace_eq_sum_meshClosedWalks {k R h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i lam : Fin k → ℝ}
    {L_val A₀ Y D A B₀ C_psi C_psi' : ℝ} {B_w M_mesh : ℕ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hR : 1 ≤ R) (hY : 0 < Y) (hD : 0 < D) (hA : 2 ≤ A) (hB₀ : 2 ≤ B₀) (hC_psi : 0 ≤ C_psi)
    (hC_psi'_ge : max C_psi 4 ≤ C_psi')
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_cop_h : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    (hBw_ge : 16384 * C_psi' * (R : ℝ) * D * Y ≤ (B_w : ℝ))
    (hM_ge : 2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y ≤ (M_mesh : ℝ)) :
    let A_D := goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ (isGoodPhysState P J A B₀ V_i lam Y)
    let α_h : ℝ := (h : ℝ) / (A * B₀)
    let P_set := meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh
    ((∑ v ∈ physVecsInBox h A B₀,
        physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A B₀ v)) : ℝ) : ℂ) =
      ∑ π ∈ P_set, closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
        ((∑ uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀,
            pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2
              ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ) := by
  intro A_D α_h P_set
  have hC_psi_le : C_psi ≤ C_psi' := le_trans (le_max_left _ _) hC_psi'_ge
  have hBw_base : 16384 * C_psi * (R : ℝ) * D * Y ≤ (B_w : ℝ) := by
    have h1 : 16384 * C_psi * (R : ℝ) * D * Y ≤ 16384 * C_psi' * (R : ℝ) * D * Y := by
      have : 0 ≤ 16384 * (R : ℝ) * D * Y := by positivity
      nlinarith
    exact h1.trans hBw_ge
  rw [Complex.ofReal_sum]
  -- Biject `v ∈ physVecsInBox h A B₀` with `uv ∈ pathBasepoints h 1 1 0 A B₀`.
  have hphys_bij :
      (∑ v ∈ physVecsInBox h A B₀,
          ((physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A B₀ v)) : ℝ) : ℂ)) =
      ∑ uv ∈ pathBasepoints h 1 1 0 A B₀,
          ((physWeightedNormSq (kappaJHetero J V_i)
            ((A_D ^ R) (basepointIndicator h P J A B₀ ((uv.1 : ℤ), (uv.2 : ℤ)))) : ℝ) : ℂ) := by
    symm
    refine Finset.sum_bij (fun uv _ => ((uv.1 : ℤ), (uv.2 : ℤ))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro uv huv
      unfold pathBasepoints at huv
      rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))] at huv
      exact (mem_physVecsInBox_of_basepoint hA hB₀).mpr ⟨huv.1, huv.2.1, huv.2.2.1⟩
    · intro uv₁ _ uv₂ _ heq
      exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst heq)) (Int.ofNat.inj (congrArg Prod.snd heq))
    · intro v hv
      have hbox := mem_physBox_iff.mp (by unfold physVecsInBox at hv; exact (Finset.mem_filter.mp hv).1)
      have hv1_nn : 0 ≤ v.1 := by
        have : (0 : ℝ) ≤ (v.1 : ℝ) := by linarith
        exact_mod_cast this
      have hv2_nn : 0 ≤ v.2 := by
        have : (0 : ℝ) ≤ (v.2 : ℝ) := by linarith
        exact_mod_cast this
      let uv : ℕ × ℕ := (v.1.toNat, v.2.toNat)
      have huv_eq : ((uv.1 : ℤ), (uv.2 : ℤ)) = v :=
        Prod.ext (Int.toNat_of_nonneg hv1_nn) (Int.toNat_of_nonneg hv2_nn)
      have hbase := (mem_physVecsInBox_of_basepoint hA hB₀).mp (huv_eq.symm ▸ hv)
      refine ⟨uv, ?_, huv_eq⟩
      unfold pathBasepoints
      rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))]
      have hwr_Ico : (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        have hu_pos : (0 : ℝ) < (uv.1 : ℝ) := by exact_mod_cast (show 0 < uv.1 by linarith [hbase.1.1])
        exact ⟨by positivity, (div_lt_one hu_pos).mpr (by exact_mod_cast w_r_lt_u hbase.1.1)⟩
      exact ⟨hbase.1, hbase.2.1, hbase.2.2, hwr_Ico, one_dvd _, Subsingleton.elim _ _⟩
  rw [hphys_bij]
  -- Expand each `uv` term into a sum over `π ∈ P_set`!
  have hper_uv : ∀ uv ∈ pathBasepoints h 1 1 0 A B₀,
      ((physWeightedNormSq (kappaJHetero J V_i)
        ((A_D ^ R) (basepointIndicator h P J A B₀ ((uv.1 : ℤ), (uv.2 : ℤ)))) : ℝ) : ℂ) =
      ∑ π ∈ P_set,
        if uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ then
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
            ((pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2
              ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro uv huv
    have huv_box : ((uv.1 : ℤ), (uv.2 : ℤ)) ∈ physVecsInBox h A B₀ := by
      unfold pathBasepoints at huv
      rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))] at huv
      exact (mem_physVecsInBox_of_basepoint hA hB₀).mpr ⟨huv.1, huv.2.1, huv.2.2.1⟩
    have hv : IsPhysical h ((uv.1 : ℤ), (uv.2 : ℤ)) := by
      unfold physVecsInBox at huv_box; exact (Finset.mem_filter.mp huv_box).2
    let B : ReflectedBasis h := mkReflectedBasis h ((uv.1 : ℤ), (uv.2 : ℤ)) hv
    have hbase := (mem_physVecsInBox_of_basepoint hA hB₀).mp huv_box
    have hB_wr : B.wr = (w_r h uv.1 uv.2 : ℤ) := (lemmaP_reflectedBasis_eq hbase.1 B rfl).1
    have hB_rTilde : B.rTilde = (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ) := by
      unfold ReflectedBasis.rTilde; rw [hB_wr]; rfl
    set s : ℝ := (uv.1 : ℝ) / A
    set t₀ : ℝ := (uv.2 : ℝ) / B₀
    set W_v : Finset Vec2 := activeRelVecs s t₀ B.rTilde α_h B_w
    rw [physMomentTerm_eq_sum_relWalks hR hY hD hA hB₀ hC_psi hψ_even hψ_supp hP_prime hP_cop_h hBw_base huv_box]
    dsimp only
    -- Convert double sum over `piFinset W_v × piFinset (activeTuples P J)` to sum over `P_set`.
    rw [← Finset.sum_product']
    set Dom := Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_v) ×ˢ
        Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J)
    have hfilt_L :
        (∑ π ∈ Dom,
          if isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde π.1 π.2 ∧
              (∀ t : Fin (2 * R + 1), ((tupleProd (π.2 t) : ℕ) : ℤ) ∣ (B.Gplus.apply (π.1 t)).1) then
            closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2
          else 0) =
        ∑ π ∈ Dom.filter (fun π =>
            isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde π.1 π.2 ∧
            (∀ t : Fin (2 * R + 1), ((tupleProd (π.2 t) : ℕ) : ℤ) ∣ (B.Gplus.apply (π.1 t)).1) ∧
            (∀ t : Fin (2 * R),
              |((det2 (π.1 t.castSucc) (π.1 t.succ) /
                (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℤ) : ℤ) : ℝ)| ≤
                C_psi * Y)),
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases h1 : isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde π.1 π.2 ∧
          (∀ t : Fin (2 * R + 1), ((tupleProd (π.2 t) : ℕ) : ℤ) ∣ (B.Gplus.apply (π.1 t)).1)
      · by_cases h2 : ∀ t : Fin (2 * R),
            |((det2 (π.1 t.castSucc) (π.1 t.succ) /
              (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℤ) : ℤ) : ℝ)| ≤
              C_psi * Y
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2, h2⟩]
        · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2.2)]
          push Not at h2; obtain ⟨t₀', ht₀'⟩ := h2
          unfold closedRelPathWeight; dsimp only
          have h0 :
              ∏ t : Fin (2 * R),
                (((1 / (shimProd J : ℝ) * (1 / ∏ i : Fin k, V_i i) *
                  (D / (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℝ)) *
                  (η_Y (∏ i, enteredPrime (π.2 t.castSucc i) (π.2 t.succ i)) *
                    η_Y (∏ i, leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℝ) : ℂ) *
                H_min L_val A₀ Y ψ₁
                  (det2 (π.1 t.castSucc) (π.1 t.succ) /
                    (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℤ))
                  ((∏ i, enteredPrime (π.2 t.castSucc i) (π.2 t.succ i) : ℕ) : ℤ)
                  ((∏ i, leftPrime (π.2 t.castSucc i) (π.2 t.succ i) : ℕ) : ℤ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t₀') (by rw [H_min_eq_zero_of_abs_gt hY hψ_supp ht₀', mul_zero])
          rw [h0, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
    have hfilt_R :
        (∑ π ∈ P_set,
          if uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ then
            closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
              ((pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2
                (s, t₀, B.rTilde) : ℝ) : ℂ)
          else 0) =
        ∑ π ∈ P_set.filter (fun π =>
            uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ ∧
            (∀ t : Fin (2 * R + 1), isRelVecActive s t₀ B.rTilde α_h (π.1 t) ∧
              isGoodPhase P V_i lam Y (π.2 t) (rhoRatio (π.1 t) (bezoutComp (π.1 t)) B.rTilde))),
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      unfold pathIndGeneral
      by_cases h1 : uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀
      · by_cases h2 : ∀ t : Fin (2 * R + 1), isRelVecActive s t₀ B.rTilde α_h (π.1 t) ∧
            isGoodPhase P V_i lam Y (π.2 t) (rhoRatio (π.1 t) (bezoutComp (π.1 t)) B.rTilde)
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, Complex.ofReal_one, mul_one]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2), Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    change (∑ π ∈ Dom,
        if isValidClosedRelWalk P J W_v V_i lam Y D B.rTilde π.1 π.2 ∧
            (∀ t : Fin (2 * R + 1), ((tupleProd (π.2 t) : ℕ) : ℤ) ∣ (B.Gplus.apply (π.1 t)).1) then
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2
        else 0) = _
    rw [hfilt_L, ← hB_rTilde, hfilt_R]
    congr 1
    ext π
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hval, hdiv, hsupp⟩
      have hmemP : π ∈ P_set := mem_meshClosedWalks_of_valid hR hY hD hC_psi hC_psi'_ge
        hbase.2.1.1 hbase.2.1.2 B.rTilde_mem_Ioo.1.le B.rTilde_mem_Ioo.2.le hBw_ge hM_ge hval hsupp
      have hst := (Finset.mem_filter.mp hmemP).2
      have hbase_mem : uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ :=
        (mem_pathBasepoints_iff_divisible hA hB₀ hP_prime hP_disj hP_cop_h
          (fun t => (hst.2.2.1 t).1)
          (fun t i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)).1)
          hst.2.2.2.2 huv_box).mpr hdiv
      refine ⟨hmemP, hbase_mem, fun t => ⟨(Finset.mem_filter.mp (hval.2.2.1 t).1).2, (hval.2.2.1 t).2.2⟩⟩
    · rintro ⟨hmemP, hbase_mem, hind⟩
      have hst := (Finset.mem_filter.mp hmemP).2
      have hw_mem_Wv : ∀ t : Fin (2 * R + 1), π.1 t ∈ W_v := by
        intro t
        have htb := hst.2.2.1 t
        have hw2_Z : -(B_w : ℤ) ≤ (π.1 t).2 ∧ (π.1 t).2 ≤ (B_w : ℤ) := by
          have hR := abs_le.mp htb.2.1; exact ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2⟩
        have hw1_Z : -(B_w : ℤ) - 16 ≤ (π.1 t).1 ∧ (π.1 t).1 ≤ (B_w : ℤ) + 16 := by
          have hR := abs_le.mp htb.2.2.1
          have hL : ((-(B_w : ℤ) - 16 : ℤ) : ℝ) ≤ ((π.1 t).1 : ℝ) := by push_cast; linarith
          exact ⟨Int.cast_le.mp hL, by exact_mod_cast hR.2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hw1_Z, Finset.mem_Icc.mpr hw2_Z⟩,
          (hind t).1⟩
      have hdiv : ∀ t : Fin (2 * R + 1), ((tupleProd (π.2 t) : ℕ) : ℤ) ∣ (B.Gplus.apply (π.1 t)).1 :=
        (mem_pathBasepoints_iff_divisible hA hB₀ hP_prime hP_disj hP_cop_h
          (fun t => (hst.2.2.1 t).1)
          (fun t i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)).1)
          hst.2.2.2.2 huv_box).mp hbase_mem
      refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hw_mem_Wv,
        Fintype.mem_piFinset.mpr fun t => (hst.2.2.1 t).2.2.2⟩,
        ⟨hst.1, hst.2.1, fun t => ⟨hw_mem_Wv t, (hst.2.2.1 t).2.2.2, (hind t).2⟩,
         fun t => ⟨(hst.2.2.2.1 t).1, (hst.2.2.2.1 t).2.1, (hst.2.2.2.1 t).2.2.1, (hst.2.2.2.1 t).2.2.2.1⟩,
         hst.2.2.2.2⟩, hdiv, fun t => (hst.2.2.2.1 t).2.2.2.2⟩
  rw [Finset.sum_congr rfl hper_uv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum]
  have hsub_bp : pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ ⊆
      pathBasepoints h 1 1 0 A B₀ := by
    intro uv huv
    unfold pathBasepoints at huv ⊢
    rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))] at huv ⊢
    exact ⟨huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.1, one_dvd _, Subsingleton.elim _ _⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext uv
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => hsub_bp h

/-- Pointwise identification of the averaged integrand with `contModelMoment`, plus triple-integral
exchange and norm bound `≤ 15 * M_bound`. -/
private lemma integral_meshClosedWalks_norm_le {k R : ℕ}
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i lam : Fin k → ℝ}
    {L_val A₀ Y D α_h C_psi C_psi' M_bound : ℝ} {B_w M_mesh : ℕ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hR : 1 ≤ R) (hY : 0 < Y) (hD : 0 < D) (hC_psi : 0 ≤ C_psi)
    (hC_psi'_ge : max C_psi 4 ≤ C_psi') (_hM_nn : 0 ≤ M_bound)
    (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hBw_ge : 16384 * C_psi' * (R : ℝ) * D * Y ≤ (B_w : ℝ))
    (hM_ge : 2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y ≤ (M_mesh : ℝ))
    (hcont_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rTilde ∈ Set.Icc (0 : ℝ) 1,
      ‖contModelMoment (R := R) P J (activeRelVecs s t₀ rTilde α_h B_w) V_i lam L_val A₀ Y D rTilde η_Y ψ₁‖ ≤
        M_bound) :
    let P_set := meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh
    ‖∑ π ∈ P_set,
        closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
          ((∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
          ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
              pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2 (x, y, z) : ℝ) : ℂ)‖ ≤
      15 * M_bound := by
  intro P_set
  -- Step 1: Pointwise equality `∑ π ∈ P_set, w(π) * euler(π) * ind(π, (s,t₀,rTilde)) = contModelMoment`.
  have hpt_eq : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rTilde ∈ Set.Icc (0 : ℝ) 1,
      (∑ π ∈ P_set,
        closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
          ((∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
          ((pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2 (s, t₀, rTilde) : ℝ) : ℂ)) =
      contModelMoment (R := R) P J (activeRelVecs s t₀ rTilde α_h B_w) V_i lam L_val A₀ Y D rTilde η_Y ψ₁ := by
    intro s hs t₀ _ rTilde hr
    set W_v := activeRelVecs s t₀ rTilde α_h B_w
    unfold contModelMoment
    rw [← Finset.sum_product']
    set Dom := Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_v) ×ˢ
        Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J)
    have hL :
        (∑ π ∈ P_set,
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
            ((∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
            ((pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2 (s, t₀, rTilde) : ℝ) : ℂ)) =
        ∑ π ∈ P_set.filter (fun π =>
            ∀ t : Fin (2 * R + 1), isRelVecActive s t₀ rTilde α_h (π.1 t) ∧
              isGoodPhase P V_i lam Y (π.2 t) (rhoRatio (π.1 t) (bezoutComp (π.1 t)) rTilde)),
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
            ((∏ i : Fin k, ∏ p ∈ pathVisitedPrimes π.2 i, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hst := (Finset.mem_filter.mp hπ).2
      have hc_sub : ∀ t i, π.2 t i ⊆ P i := fun t i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)).1
      rw [pathPrimeProd_euler_eq hP_prime hP_disj hc_sub]
      unfold pathIndGeneral
      split_ifs <;> simp
    have hR_eq :
        (∑ π ∈ Dom,
          if isValidClosedRelWalk P J W_v V_i lam Y D rTilde π.1 π.2 then
            closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
              ((∏ i : Fin k, ∏ p ∈ pathVisitedPrimes π.2 i, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ)
          else 0) =
        ∑ π ∈ Dom.filter (fun π =>
            isValidClosedRelWalk P J W_v V_i lam Y D rTilde π.1 π.2 ∧
            (∀ t : Fin (2 * R),
              |((det2 (π.1 t.castSucc) (π.1 t.succ) /
                (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℤ) : ℤ) : ℝ)| ≤
                C_psi * Y)),
          closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
            ((∏ i : Fin k, ∏ p ∈ pathVisitedPrimes π.2 i, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases h1 : isValidClosedRelWalk P J W_v V_i lam Y D rTilde π.1 π.2
      · by_cases h2 : ∀ t : Fin (2 * R),
            |((det2 (π.1 t.castSucc) (π.1 t.succ) /
              (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℤ) : ℤ) : ℝ)| ≤
              C_psi * Y
        · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_left h1, ite_eq_right (fun h => h2 h.2)]
          push Not at h2; obtain ⟨t₀', ht₀'⟩ := h2
          unfold closedRelPathWeight; dsimp only
          have h0 :
              ∏ t : Fin (2 * R),
                (((1 / (shimProd J : ℝ) * (1 / ∏ i : Fin k, V_i i) *
                  (D / (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℝ)) *
                  (η_Y (∏ i, enteredPrime (π.2 t.castSucc i) (π.2 t.succ i)) *
                    η_Y (∏ i, leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℝ) : ℂ) *
                H_min L_val A₀ Y ψ₁
                  (det2 (π.1 t.castSucc) (π.1 t.succ) /
                    (tupleProd (fun i => (π.2 t.castSucc i).erase (leftPrime (π.2 t.castSucc i) (π.2 t.succ i))) : ℤ))
                  ((∏ i, enteredPrime (π.2 t.castSucc i) (π.2 t.succ i) : ℕ) : ℤ)
                  ((∏ i, leftPrime (π.2 t.castSucc i) (π.2 t.succ i) : ℕ) : ℤ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t₀') (by rw [H_min_eq_zero_of_abs_gt hY hψ_supp ht₀', mul_zero])
          rw [h0, mul_zero, zero_mul]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    rw [hL, hR_eq]
    congr 1
    ext π
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmemP, hind⟩
      have hst := (Finset.mem_filter.mp hmemP).2
      have hw_mem_Wv : ∀ t : Fin (2 * R + 1), π.1 t ∈ W_v := by
        intro t
        have htb := hst.2.2.1 t
        have hw2_Z : -(B_w : ℤ) ≤ (π.1 t).2 ∧ (π.1 t).2 ≤ (B_w : ℤ) := by
          have hR := abs_le.mp htb.2.1; exact ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2⟩
        have hw1_Z : -(B_w : ℤ) - 16 ≤ (π.1 t).1 ∧ (π.1 t).1 ≤ (B_w : ℤ) + 16 := by
          have hR := abs_le.mp htb.2.2.1
          have hL : ((-(B_w : ℤ) - 16 : ℤ) : ℝ) ≤ ((π.1 t).1 : ℝ) := by push_cast; linarith
          exact ⟨Int.cast_le.mp hL, by exact_mod_cast hR.2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hw1_Z, Finset.mem_Icc.mpr hw2_Z⟩,
          (hind t).1⟩
      refine ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hw_mem_Wv,
        Fintype.mem_piFinset.mpr fun t => (hst.2.2.1 t).2.2.2⟩,
        ⟨hst.1, hst.2.1, fun t => ⟨hw_mem_Wv t, (hst.2.2.1 t).2.2.2, (hind t).2⟩,
         fun t => ⟨(hst.2.2.2.1 t).1, (hst.2.2.2.1 t).2.1, (hst.2.2.2.1 t).2.2.1, (hst.2.2.2.1 t).2.2.2.1⟩,
         hst.2.2.2.2⟩, fun t => (hst.2.2.2.1 t).2.2.2.2⟩
    · rintro ⟨_, hval, hsupp⟩
      have hmemP := mem_meshClosedWalks_of_valid hR hY hD hC_psi hC_psi'_ge hs.1 hs.2 hr.1 hr.2 hBw_ge hM_ge hval hsupp
      exact ⟨hmemP, fun t => ⟨(Finset.mem_filter.mp (hval.2.2.1 t).1).2, (hval.2.2.1 t).2.2⟩⟩
  -- Step 2: Pull `∑ π ∈ P_set` inside the triple `intervalIntegral` (each indicator is measurable & bounded by 1!).
  let coef : ((Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ)) → ℂ := fun π =>
    closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
      ((∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ)
  let ind : ((Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ)) → ℝ × ℝ × ℝ → ℝ := fun π =>
    pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2
  have hind_meas : ∀ π, Measurable (ind π) ∧ ∀ p, 0 ≤ ind π p ∧ ind π p ≤ 1 := fun π =>
    pathIndGeneral_measurable_and_bounds P V_i lam hY.le α_h (fun _ => some true) π.1 π.2
  have hind_int_z : ∀ π x y, IntervalIntegrable (fun z => (ind π (x, y, z) : ℂ)) volume 0 1 := fun π x y => by
    have hm : Measurable (fun z : ℝ => (ind π (x, y, z) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((hind_meas π).1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hind_meas π).2 _).1]
    exact ((hind_meas π).2 _).2
  have hind_int_y : ∀ π x, IntervalIntegrable (fun y => ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ)) volume 1 2 := fun π x => by
    have hm_pair : Measurable (fun p : ℝ × ℝ => (ind π (x, p.1, p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((hind_meas π).1.comp (measurable_const.prodMk measurable_id))
    have hm : StronglyMeasurable (fun y : ℝ => ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => (ind π (x, p.1, p.2) : ℂ)) hm_pair.stronglyMeasurable
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
    filter_upwards with y
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun z => (ind π (x, y, z) : ℂ))
      fun z _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hind_meas π).2 _).1]
        exact ((hind_meas π).2 _).2
    exact hle.trans_eq (by norm_num)
  have hind_int_x : ∀ π, IntervalIntegrable
      (fun x => ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ)) volume 1 16 := fun π => by
    have hm_triple : Measurable (fun p : (ℝ × ℝ) × ℝ => (ind π (p.1.1, p.1.2, p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((hind_meas π).1.comp
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hm_xy : StronglyMeasurable (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..1, (ind π (p.1, p.2, z) : ℂ)) := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact StronglyMeasurable.integral_prod_right' hm_triple.stronglyMeasurable
    have hm : StronglyMeasurable (fun x : ℝ => ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      exact StronglyMeasurable.integral_prod_right' hm_xy
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
    filter_upwards with x
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2) (C := 1)
      (f := fun y => ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ))
      fun y _ => by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
          (f := fun z => (ind π (x, y, z) : ℂ))
          fun z _ => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hind_meas π).2 _).1]
            exact ((hind_meas π).2 _).2
        exact h1.trans_eq (by norm_num)
    exact hle.trans_eq (by norm_num)
  have hcast_int : ∀ π,
      ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind π (x, y, z) : ℝ) : ℂ) =
      ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ) := fun π => by
    simp_rw [← intervalIntegral.integral_ofReal]
  have hswap :
      (∑ π ∈ P_set, coef π * ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind π (x, y, z) : ℝ) : ℂ)) =
      ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ∑ π ∈ P_set, coef π * (ind π (x, y, z) : ℂ) := by
    have h1 : (∑ π ∈ P_set, coef π * ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind π (x, y, z) : ℝ) : ℂ)) =
        ∑ π ∈ P_set, ∫ x in (1 : ℝ)..16, coef π * (∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ)) :=
      Finset.sum_congr rfl fun π _ => by rw [hcast_int, ← intervalIntegral.integral_const_mul]
    rw [h1, ← intervalIntegral.integral_finsetSum fun π _ => (hind_int_x π).const_mul (coef π)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 : (∑ π ∈ P_set, coef π * (∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ))) =
        ∑ π ∈ P_set, ∫ y in (1 : ℝ)..2, coef π * (∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ)) :=
      Finset.sum_congr rfl fun π _ => by rw [← intervalIntegral.integral_const_mul]
    rw [h2, ← intervalIntegral.integral_finsetSum fun π _ => (hind_int_y π x).const_mul (coef π)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have h3 : (∑ π ∈ P_set, coef π * (∫ z in (0 : ℝ)..1, (ind π (x, y, z) : ℂ))) =
        ∑ π ∈ P_set, ∫ z in (0 : ℝ)..1, coef π * (ind π (x, y, z) : ℂ) :=
      Finset.sum_congr rfl fun π _ => by rw [← intervalIntegral.integral_const_mul]
    rw [h3, ← intervalIntegral.integral_finsetSum fun π _ => (hind_int_z π x y).const_mul (coef π)]
  change ‖∑ π ∈ P_set, coef π * ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind π (x, y, z) : ℝ) : ℂ)‖ ≤ _
  rw [hswap]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 16) (C := M_bound)
    (f := fun x => ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ∑ π ∈ P_set, coef π * (ind π (x, y, z) : ℂ))
    fun x hx => by
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 16)] at hx
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2) (C := M_bound)
        (f := fun y => ∫ z in (0 : ℝ)..1, ∑ π ∈ P_set, coef π * (ind π (x, y, z) : ℂ))
        fun y hy => by
          rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
          have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M_bound)
            (f := fun z => ∑ π ∈ P_set, coef π * (ind π (x, y, z) : ℂ))
            fun z hz => by
              rw [Set.uIoc_of_le zero_le_one] at hz
              rw [hpt_eq x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩ z ⟨hz.1.le, hz.2⟩]
              exact hcont_bd x ⟨hx.1.le, hx.2⟩ y ⟨hy.1.le, hy.2⟩ z ⟨hz.1.le, hz.2⟩
          exact h3.trans_eq (by norm_num)
      exact h2.trans_eq (by norm_num)
  have h15 : |(16 : ℝ) - 1| = 15 := by norm_num
  linarith [show M_bound * |(16 : ℝ) - 1| = 15 * M_bound by rw [h15]; ring]

/-- Elementary asymptotic helper: for `C ≥ 0`, `a : ℝ`, `γ > 0`, `C * L^a ≤ exp(L^γ)` for large `L`. -/
lemma eventually_mul_rpow_le_exp_rpow {C a γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ L₁ : ℝ, 4 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L → C * L ^ a ≤ Real.exp (L ^ γ) := by
  by_cases hC0 : C = 0
  · refine ⟨4, le_rfl, fun L _ => by rw [hC0, zero_mul]; exact (Real.exp_pos _).le⟩
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    set η : ℝ := γ / 2
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    let L_a : ℝ := (2 * max (Real.log C) 0 + 1) ^ (1 / γ)
    let L_b : ℝ := (2 * |a| / η + 1) ^ (1 / η)
    refine ⟨max 4 (max L_a L_b), le_max_left _ _, fun L hL => ?_⟩
    have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL
    have hL1 : 1 ≤ L := by linarith
    have hL_pos : 0 < L := by linarith
    have hL_ga : L_a ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
    have hL_gb : L_b ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
    have ht1 : Real.log C ≤ L ^ γ / 2 := by
      have hb : 0 ≤ 2 * max (Real.log C) 0 + 1 := by positivity
      have hp : 2 * max (Real.log C) 0 + 1 ≤ L ^ γ := by
        calc 2 * max (Real.log C) 0 + 1
            = ((2 * max (Real.log C) 0 + 1) ^ (1 / γ)) ^ γ := by
                rw [← Real.rpow_mul hb, one_div_mul_cancel hγ.ne', Real.rpow_one]
          _ ≤ L ^ γ := Real.rpow_le_rpow (Real.rpow_nonneg hb _) hL_ga hγ.le
      linarith [le_max_left (Real.log C) 0]
    have ht2 : a * Real.log L ≤ L ^ γ / 2 := by
      have hb : 0 ≤ 2 * |a| / η + 1 := by positivity
      have hp : 2 * |a| / η + 1 ≤ L ^ η := by
        calc 2 * |a| / η + 1
            = ((2 * |a| / η + 1) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul hb, one_div_mul_cancel hη_pos.ne', Real.rpow_one]
          _ ≤ L ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hb _) hL_gb hη_pos.le
      have hlog : Real.log L ≤ L ^ η / η := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos η)
        rw [Real.log_rpow hL_pos] at h
        rw [le_div_iff₀ hη_pos]; linarith
      have hLγ : L ^ η * L ^ η = L ^ γ := by rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [η]; ring
      calc a * Real.log L ≤ |a| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self a) (Real.log_nonneg hL1)
        _ ≤ |a| * (L ^ η / η) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
        _ = (|a| / η) * L ^ η := by ring
        _ ≤ (L ^ η / 2) * L ^ η := by
            have hrew : 2 * |a| / η = 2 * (|a| / η) := by ring
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ γ / 2 := by rw [div_mul_eq_mul_div, hLγ]
    rw [← Real.exp_log hC_pos, Real.rpow_def_of_pos hL_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- **Proposition 3.3 — Full Physical `2R`-Step Basepoint Moment Bound (`final-paper.md` Eq. `(3.6)`)**:
for arbitrary `k ≥ 1`, heterogeneous shims `J : Fin k → ℕ` with `E₀ < E₁ < (∑ j_i - ρ)/2`,
and ANY `R ≥ 1` with `R ≤ L^ρ`, for all sufficiently large `h ≥ h₀`:
`T_{R, D} / (D * Y * M * N₀) ≤ 16 * (Real.log h) ^ (-(2 * R * E₀))`! -/
theorem proposition_3_3_physical_moment_bound (k : ℕ) (hk : 1 ≤ k) (j_exp : Fin k → ℝ)
    {δ₁ V_min V_max α β ρ A₀ E₀ E₁ C_psi C_log C_F c_max C_DY : ℝ}
    (hδ₁ : 0 < δ₁) (hV_min : 0 < V_min) (hV_mm : V_min ≤ V_max)
    (hα : 0 < α) (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρβ : ρ + β < 1)
    (hE₀ : 0 < E₀) (hE₀₁ : E₀ < E₁)
    (hA₀_pos : 0 < A₀) (hA₀ : E₁ + β < A₀)
    (hlink : E₁ < ((∑ i : Fin k, j_exp i) - ρ) / 2)
    (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log) (hCF_pos : 0 < C_F)
    (hc_max : 0 ≤ c_max) (hC_DY : 0 ≤ C_DY) :
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧
      ∀ {h R : ℕ} [NeZero h]
        {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {lam : Fin k → ℝ}
        {Y D M N₀ lam₁ p_min : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ},
        let L : ℝ := Real.log (h : ℝ)
        let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let A : ℝ := D * Y * M
        h₀ ≤ h →
        1 ≤ R → (R : ℝ) ≤ L ^ ρ →
        (∑ i : Fin k, ((J i + 1 : ℕ) : ℝ)) ≤ (k : ℝ) * L ^ ρ →
        L ^ (∑ i : Fin k, j_exp i) ≤ (shimProd J : ℝ) →
        Real.exp (L ^ α) ≤ Y →
        16 ≤ Y → 4 * L ^ (3 * A₀) < Y → L ^ A₀ ≤ Y →
        1 + Real.log Y ≤ C_log * L ^ β →
        1 ≤ D → D * Y ≤ Real.exp (C_DY * L ^ (ρ + β)) →
        2 ≤ A → 2 ≤ N₀ → A ≤ (h : ℝ) → N₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * N₀ →
        (h : ℝ) ^ δ₁ ≤ min A N₀ →
        L ^ α ≤ lam₁ → (∀ i, lam₁ ≤ lam i) → (∀ i, 0 ≤ lam i) →
        Real.exp (L ^ α) ≤ p_min → 1 ≤ p_min →
        (∀ i, ∀ p ∈ P i, p_min ≤ (p : ℝ)) →
        (∀ i, ∀ p ∈ P i, (p : ℝ) ≤ Real.exp (C_log * L ^ β)) →
        (∀ i, ((P i).card : ℝ) ≤ Real.exp (c_max * L ^ β)) →
        (∀ i, V_min ≤ V_i i) → (∀ i, V_i i ≤ V_max) →
        Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))) →
        (∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x)) →
        (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖) ≤ 2 * Real.pi * C_F →
        (∀ U : ℝ, 1 ≤ U → ∫ v in {v : ℝ | U < |v|}, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖ ≤ C_F / U ^ 2) →
        (∀ x, ψ₁ (-x) = ψ₁ x) → (∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) →
        (∀ x : ℝ, C_psi < |x| → ψ₁ x = 0) →
        (∀ a, |η_Y a| ≤ 1) → (∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
        (∀ i, ∀ p ∈ P i, p.Prime ∧ 16 < p ∧ Real.exp (lam i) < (p : ℝ) ∧ Nat.Coprime p h) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        let A_D := goodTransferOpD h P J A N₀ V_i L A₀ Y D η_Y ψ₁
          (isGoodPhysState P J A N₀ V_i lam Y)
        (∑ v ∈ physVecsInBox h A N₀,
          physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A N₀ v))) /
            (A * N₀) ≤
          16 * L ^ (-(2 * (R : ℝ) * E₀)) := by
  let C_psi' : ℝ := max C_psi 4
  have hC_psi'_ge : max C_psi 4 ≤ C_psi' := le_rfl
  have hC_psi'_4 : 4 ≤ C_psi' := le_max_right _ _
  have hC_psi'_1 : 1 ≤ C_psi' := by linarith
  -- Subexponential exponent constants depending ONLY on `(k, C_log, c_max, C_DY)`.
  let C_S : ℝ := 3 * (k : ℝ) * C_log
  let C_W : ℝ := C_DY + 3 * (k : ℝ) * c_max + (k : ℝ) + 4
  let C_G : ℝ := 2 * C_DY + 3
  let C_N_exp : ℝ := 3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log + 3
  have hCS_nn : 0 ≤ C_S := by dsimp only [C_S]; positivity
  have hCW_nn : 0 ≤ C_W := by dsimp only [C_W]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
  have hCN_nn : 0 ≤ C_N_exp := by dsimp only [C_N_exp]; positivity
  -- Threshold 1: `continuous_model_moment_bound`.
  obtain ⟨L_mod, hL_mod4, hmod_asymp⟩ := continuous_model_moment_bound k hk j_exp
    hV_min hV_mm hα hβ.le hρ0 hρ1 hE₀ hE₀₁ hA₀_pos hA₀ hlink hC_psi hC_log hCF_pos
  -- Threshold 2: `TransferOperator.lemma21_root_average_error` with `E = E₀ + 1`, `C_R = 1`.
  obtain ⟨h_l21, hh_l21, hl21_asymp⟩ := lemma21_root_average_error
    (δ₁ := δ₁) (ρ := ρ) (β := β) (C_R := 1) (C_S := C_S) (C_W := C_W) (C_G := C_G)
    (C_N := 1) (C_N_exp := C_N_exp) (E := E₀ + 1)
    hδ₁ hρ1 hρβ zero_le_one hCS_nn hCW_nn hCG_nn zero_le_one (by linarith)
  -- Threshold 3: elementary subexponential-growth thresholds in `L`.
  have hρβ_pos : 0 < ρ + β := by linarith
  obtain ⟨L_step, hL_step4, hstep_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := V_min⁻¹ ^ k * 259 * (1 + 12 * C_psi')) (a := 3 * A₀) (γ := β) (by positivity) hβ
  obtain ⟨L_init, hL_init4, hinit_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := max V_min⁻¹ 1) (a := 0) (γ := β) (by positivity) hβ
  obtain ⟨L_mesh, hL_mesh4, hmesh_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := 2000 * (16384 * C_psi') * C_psi' + 1) (a := ρ) (γ := ρ + β) (by positivity) hρβ_pos
  obtain ⟨L_glip, hL_glip4, hglip_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := 16384 * (16384 * C_psi' + 3) ^ 2) (a := 2 * ρ) (γ := ρ + β) (by positivity) hρβ_pos
  let C_nv_poly : ℝ := 12 + 3 * (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k))
  obtain ⟨L_nv, hL_nv4, hnv_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := C_nv_poly) (a := (2 * (k : ℝ) + 1) * ρ) (γ := ρ + β) (by dsimp only [C_nv_poly]; positivity) hρβ_pos
  -- Threshold 4: `C_S * L^(ρ + β) ≤ L` (so `S_max ≤ h`).
  let L_Smax : ℝ := max 4 ((C_S + 1) ^ (1 / (1 - (ρ + β))))
  let L_thr : ℝ := max (max L_mod L_Smax) (max (max L_step L_init) (max (max L_mesh L_glip) L_nv))
  let h₀ : ℕ := max h_l21 (max 3 ⌈Real.exp L_thr⌉₊)
  refine ⟨h₀, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro h R _ P J lam Y D M N₀ lam₁ p_min η_Y ψ₁
  dsimp only
  intro hh hR hR_le hJ_sum hJ_shim hY_exp hY16 hsep hLQY hlogY hD1 hDY_le
    hA2 hN₀2 hAh hN₀h hh_le hmin_ge hlam_lo hlam_ge hlam_nn hp_exp hp_min hP_min hP_max hP_card
    hV_lo hV_hi hF_int hF_inv hF_l1 hF_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp hP_all hP_disj
  set L : ℝ := Real.log (h : ℝ)
  set V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  set A : ℝ := D * Y * M
  set α_h : ℝ := (h : ℝ) / (A * N₀)
  have hh_l21' : h_l21 ≤ h := le_trans (le_max_left _ _) hh
  have hh_exp : Real.exp L_thr ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hh))
  have hL_ge : L_thr ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hh_exp; rwa [Real.log_exp] at this
  have hL_mod' : L_mod ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_Smax' : L_Smax ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL_step' : L_step ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL_ge
  have hL_init' : L_init ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL_ge
  have hL_mesh' : L_mesh ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
  have hL_glip' : L_glip ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL_ge
  have hL_nv' : L_nv ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL_ge
  have hL4 : 4 ≤ L := le_trans hL_mod4 hL_mod'
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hD_pos : 0 < D := by linarith
  have hA_pos : 0 < A := by linarith
  have hN₀_pos : 0 < N₀ := by linarith
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hP_prime : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => (hP_all i p hp).1
  have hP_cop : ∀ i, ∀ p ∈ P i, Nat.Coprime p h := fun i p hp => (hP_all i p hp).2.2.2
  have hP_ne : ∀ i, (P i).Nonempty := fun i => by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hV_pos i; dsimp only [V_i] at h0; rw [hemp] at h0; simp at h0
  have hα_h_bounds : 0 ≤ α_h ∧ α_h ≤ 1 := ⟨by positivity, (div_le_one (mul_pos hA_pos hN₀_pos)).mpr hh_le⟩
  have hLρ_ge1 : 1 ≤ L ^ ρ := Real.one_le_rpow hL1 hρ0
  have hLβ_ge1 : 1 ≤ L ^ β := Real.one_le_rpow hL1 hβ.le
  have hLρβ_ge1 : 1 ≤ L ^ (ρ + β) := Real.one_le_rpow hL1 hρβ_pos.le
  have hLρ_le_ρβ : L ^ ρ ≤ L ^ (ρ + β) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLβ_le_ρβ : L ^ β ≤ L ^ (ρ + β) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  -- Mesh parameters `B_w`, `M_mesh`, `S_max`, `G_lip`.
  let B_w : ℕ := ⌈16384 * C_psi' * (R : ℝ) * D * Y⌉₊
  let M_mesh : ℕ := ⌈2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y⌉₊
  have hBw_ge : 16384 * C_psi' * (R : ℝ) * D * Y ≤ (B_w : ℝ) := Nat.le_ceil _
  have hM_ge : 2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y ≤ (M_mesh : ℝ) := Nat.le_ceil _
  let P_set := meshClosedWalks R P J C_psi C_psi' Y D B_w M_mesh
  let S_max : ℕ := ⌊Real.exp (C_S * L ^ (ρ + β))⌋₊
  let G_lip : ℝ := 16384 * ((B_w : ℝ) + 2) ^ 2
  -- Verify all hypotheses of `lemma21_root_average_error`:
  have hSmax_exp : (S_max : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) := Nat.floor_le (Real.exp_pos _).le
  have hSmax_le_h : S_max ≤ h := by
    have hdiff : 0 < 1 - (ρ + β) := by linarith
    have hb : 0 ≤ C_S + 1 := by positivity
    have hpow : C_S + 1 ≤ L ^ (1 - (ρ + β)) := by
      calc C_S + 1 = ((C_S + 1) ^ (1 / (1 - (ρ + β)))) ^ (1 - (ρ + β)) := by
              rw [← Real.rpow_mul hb, one_div_mul_cancel hdiff.ne', Real.rpow_one]
        _ ≤ L ^ (1 - (ρ + β)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hb _) (le_trans (le_max_right _ _) hL_Smax') hdiff.le
    have hCS_le : C_S * L ^ (ρ + β) ≤ L := by
      calc C_S * L ^ (ρ + β) ≤ L ^ (1 - (ρ + β)) * L ^ (ρ + β) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (1 : ℝ) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
        _ = L := Real.rpow_one L
    have hR_le_h : (S_max : ℝ) ≤ (h : ℝ) := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne h))
      calc (S_max : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) := hSmax_exp
        _ ≤ Real.exp L := Real.exp_le_exp.mpr hCS_le
        _ = (h : ℝ) := Real.exp_log hh_pos
    exact_mod_cast hR_le_h
  have hS_path_le : ∀ π ∈ P_set, pathPrimeProd π.2 ≤ S_max := by
    intro π hπ
    have hst := (Finset.mem_filter.mp hπ).2
    have hp1 : 1 ≤ Real.exp (C_log * L ^ β) := Real.one_le_exp (by positivity)
    have hpp := pathPrimeProd_le_pow hp1 hP_max (fun t => (hst.2.2.1 t).2.2.2) (fun t => (hst.2.2.2.1 t).1)
    have hexp_n : ((∑ i : Fin k, (J i + 1) + 2 * R * k : ℕ) : ℝ) ≤ 3 * (k : ℝ) * L ^ ρ := by
      push_cast at hJ_sum ⊢
      have h2k : 2 * (R : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) * L ^ ρ := by
        have := mul_le_mul_of_nonneg_left hR_le (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity); linarith
      linarith
    have hbound : (pathPrimeProd π.2 : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) := by
      calc (pathPrimeProd π.2 : ℝ)
          ≤ (Real.exp (C_log * L ^ β)) ^ ((∑ i : Fin k, (J i + 1)) + 2 * R * k) := hpp
        _ = Real.exp (((∑ i : Fin k, (J i + 1) + 2 * R * k : ℕ) : ℝ) * (C_log * L ^ β)) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((3 * (k : ℝ) * L ^ ρ) * (C_log * L ^ β)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_n (by positivity))
        _ = Real.exp (C_S * L ^ (ρ + β)) := by
            congr 1; dsimp only [C_S]; rw [Real.rpow_add hL_pos]; ring
    exact Nat.le_floor hbound
  -- Weight sum bound `∑ π ∈ P_set, ‖w_path π‖ ≤ exp (C_W * L ^ (ρ + β))`.
  have hW_exp : (∑ π ∈ P_set, ‖closedRelPathWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2‖) ≤
      Real.exp (C_W * L ^ (ρ + β)) := by
    have hV_prod_pos : 0 < ∏ i : Fin k, V_i i := Finset.prod_pos fun i _ => hV_pos i
    have hbase := sum_closedRelPathWeight_meshClosedWalks_le (R := R) (P := P) (J := J)
      (C_psi := C_psi) (B_w := B_w) (M_mesh := M_mesh)
      hL1 hA₀_pos.le hY1 hD_pos hC_psi'_1 hsep hV_pos hψ_bdd hη_bdd
    have hPcard_prod : (∏ i : Fin k, ((P i).card : ℝ)) ≤ Real.exp ((k : ℝ) * c_max * L ^ β) := by
      calc ∏ i : Fin k, ((P i).card : ℝ)
          ≤ ∏ _i : Fin k, Real.exp (c_max * L ^ β) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hP_card i
        _ = (Real.exp (c_max * L ^ β)) ^ k := by simp
        _ = Real.exp ((k : ℝ) * c_max * L ^ β) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hVinv_le : 1 / (∏ i : Fin k, V_i i) ≤ V_min⁻¹ ^ k := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (pow_pos hV_min k)
        ((by simp : V_min ^ k = ∏ _i : Fin k, V_min).trans_le
          (Finset.prod_le_prod₀ (fun _ _ => hV_min.le) fun i _ => hV_lo i))
    have hBstep_nn : 0 ≤ (1 / ∏ i : Fin k, V_i i) * (∏ i : Fin k, ((P i).card : ℝ)) *
        259 * (1 + 12 * C_psi' * L ^ (3 * A₀)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_one hV_prod_pos.le)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) (by norm_num)) (by positivity)
    have hBstep_le :
        (1 / ∏ i : Fin k, V_i i) * (∏ i : Fin k, ((P i).card : ℝ)) * 259 * (1 + 12 * C_psi' * L ^ (3 * A₀)) ≤
        Real.exp (((k : ℝ) * c_max + 1) * L ^ β) := by
      have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by positivity)
      have h12 : 1 + 12 * C_psi' * L ^ (3 * A₀) ≤ (1 + 12 * C_psi') * L ^ (3 * A₀) := by linarith
      have hel := hstep_el L hL_step'
      calc _ ≤ (V_min⁻¹ ^ k * 259 * (1 + 12 * C_psi') * L ^ (3 * A₀)) * Real.exp ((k : ℝ) * c_max * L ^ β) := by
              have h1 := mul_le_mul hVinv_le hPcard_prod (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 259)
              have h3 := mul_le_mul h2 h12 (by positivity) (by positivity)
              linarith
        _ ≤ Real.exp (L ^ β) * Real.exp ((k : ℝ) * c_max * L ^ β) := by
              have : V_min⁻¹ ^ k * 259 * (1 + 12 * C_psi') * L ^ (3 * A₀) ≤ Real.exp (L ^ β) := by
                simpa [mul_assoc] using hel
              exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = Real.exp (((k : ℝ) * c_max + 1) * L ^ β) := by rw [← Real.exp_add]; congr 1; ring
    have hBpow :
        ((1 / ∏ i : Fin k, V_i i) * (∏ i : Fin k, ((P i).card : ℝ)) * 259 * (1 + 12 * C_psi' * L ^ (3 * A₀))) ^ (2 * R) ≤
        Real.exp ((2 * (k : ℝ) * c_max + 2) * L ^ (ρ + β)) := by
      calc _ ≤ (Real.exp (((k : ℝ) * c_max + 1) * L ^ β)) ^ (2 * R) :=
              pow_le_pow_left₀ hBstep_nn hBstep_le _
        _ = Real.exp ((2 * (R : ℝ)) * (((k : ℝ) * c_max + 1) * L ^ β)) := by
              rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ Real.exp ((2 * L ^ ρ) * (((k : ℝ) * c_max + 1) * L ^ β)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = Real.exp ((2 * (k : ℝ) * c_max + 2) * L ^ (ρ + β)) := by
              congr 1; rw [Real.rpow_add hL_pos]; ring
    have hinit_nn : 0 ≤ ∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1) :=
      Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (hV_pos i).le) _
    have hinit_exp :
        (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) ≤
        Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) := by
      have hel := hinit_el L hL_init'
      rw [Real.rpow_zero, mul_one] at hel
      have hper : ∀ i : Fin k, ((P i).card : ℝ) / V_i i ≤ Real.exp ((c_max + 1) * L ^ β) := fun i => by
        calc ((P i).card : ℝ) / V_i i = ((P i).card : ℝ) * (V_i i)⁻¹ := div_eq_mul_inv _ _
          _ ≤ Real.exp (c_max * L ^ β) * max V_min⁻¹ 1 :=
              mul_le_mul (hP_card i) ((inv_anti₀ hV_min (hV_lo i)).trans (le_max_left _ _))
                (inv_nonneg.mpr (hV_pos i).le) (Real.exp_pos _).le
          _ ≤ Real.exp (c_max * L ^ β) * Real.exp (L ^ β) :=
              mul_le_mul_of_nonneg_left hel (Real.exp_pos _).le
          _ = Real.exp ((c_max + 1) * L ^ β) := by rw [← Real.exp_add]; congr 1; ring
      calc ∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)
          ≤ ∏ i : Fin k, (Real.exp ((c_max + 1) * L ^ β)) ^ (J i + 1) :=
            Finset.prod_le_prod₀ (fun i _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (hV_pos i).le) _)
              fun i _ => pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (hV_pos i).le) (hper i) _
        _ = Real.exp ((∑ i : Fin k, ((J i + 1 : ℕ) : ℝ)) * ((c_max + 1) * L ^ β)) := by
            simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum, ← Finset.sum_mul]
        _ ≤ Real.exp (((k : ℝ) * L ^ ρ) * ((c_max + 1) * L ^ β)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ_sum (by positivity))
        _ = Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) := by congr 1; rw [Real.rpow_add hL_pos]; ring
    have hM_exp : (M_mesh : ℝ) ≤ Real.exp ((C_DY + 1) * L ^ (ρ + β)) := by
      have hceil : (M_mesh : ℝ) < 2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ L ^ ρ * Real.exp (C_DY * L ^ (ρ + β)) :=
        one_le_mul_of_one_le_of_one_le hLρ_ge1 (Real.one_le_exp (by positivity))
      have hRDY : (R : ℝ) * (D * Y) ≤ L ^ ρ * Real.exp (C_DY * L ^ (ρ + β)) :=
        mul_le_mul hR_le hDY_le (by positivity) (Real.rpow_nonneg hL_pos.le _)
      have hM_mul : 2000 * (16384 * C_psi') * C_psi' * ((R : ℝ) * (D * Y)) ≤
          2000 * (16384 * C_psi') * C_psi' * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) :=
        mul_le_mul_of_nonneg_left hRDY (by positivity)
      have hel := hmesh_el L hL_mesh'
      calc (M_mesh : ℝ)
          ≤ (2000 * (16384 * C_psi') * C_psi' + 1) * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) := by
              have hrew : 2000 * (16384 * C_psi') * C_psi' * (R : ℝ) * D * Y =
                  2000 * (16384 * C_psi') * C_psi' * ((R : ℝ) * (D * Y)) := by ring
              have hrew2 : (2000 * (16384 * C_psi') * C_psi' + 1) * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) =
                  2000 * (16384 * C_psi') * C_psi' * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) +
                  L ^ ρ * Real.exp (C_DY * L ^ (ρ + β)) := by ring
              linarith
        _ = ((2000 * (16384 * C_psi') * C_psi' + 1) * L ^ ρ) * Real.exp (C_DY * L ^ (ρ + β)) := by ring
        _ ≤ Real.exp (L ^ (ρ + β)) * Real.exp (C_DY * L ^ (ρ + β)) :=
            mul_le_mul_of_nonneg_right hel (Real.exp_pos _).le
        _ = Real.exp ((C_DY + 1) * L ^ (ρ + β)) := by rw [← Real.exp_add]; congr 1; ring
    refine hbase.trans ?_
    calc (M_mesh : ℝ) * (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) * _
        ≤ Real.exp ((C_DY + 1) * L ^ (ρ + β)) * Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) *
            Real.exp ((2 * (k : ℝ) * c_max + 2) * L ^ (ρ + β)) :=
          mul_le_mul (mul_le_mul hM_exp hinit_exp hinit_nn (Real.exp_pos _).le)
            hBpow (pow_nonneg hBstep_nn _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp ((C_DY + 3 * (k : ℝ) * c_max + (k : ℝ) + 3) * L ^ (ρ + β)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C_W * L ^ (ρ + β)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by dsimp only [C_W]; linarith) (Real.rpow_nonneg hL_pos.le _))
  -- `G_lip ≤ exp (C_G * L ^ (ρ + β))`.
  have hG_exp : G_lip ≤ Real.exp (C_G * L ^ (ρ + β)) := by
    have hceil : (B_w : ℝ) < 16384 * C_psi' * (R : ℝ) * D * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ L ^ ρ * Real.exp (C_DY * L ^ (ρ + β)) :=
      one_le_mul_of_one_le_of_one_le hLρ_ge1 (Real.one_le_exp (by positivity))
    have hRDY : (R : ℝ) * (D * Y) ≤ L ^ ρ * Real.exp (C_DY * L ^ (ρ + β)) :=
      mul_le_mul hR_le hDY_le (by positivity) (Real.rpow_nonneg hL_pos.le _)
    have hBw_mul : 16384 * C_psi' * ((R : ℝ) * (D * Y)) ≤
        16384 * C_psi' * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) :=
      mul_le_mul_of_nonneg_left hRDY (by positivity)
    have hBw2 : (B_w : ℝ) + 2 ≤ (16384 * C_psi' + 3) * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) := by
      have hrew : 16384 * C_psi' * (R : ℝ) * D * Y = 16384 * C_psi' * ((R : ℝ) * (D * Y)) := by ring
      have hrew2 : (16384 * C_psi' + 3) * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) =
          16384 * C_psi' * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) +
          3 * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β))) := by ring
      linarith
    have hel := hglip_el L hL_glip'
    have hsqL : (L ^ ρ) ^ 2 = L ^ (2 * ρ) := by rw [sq, ← Real.rpow_add hL_pos]; congr 1; ring
    have hsqE : (Real.exp (C_DY * L ^ (ρ + β))) ^ 2 = Real.exp (2 * C_DY * L ^ (ρ + β)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc G_lip ≤ 16384 * ((16384 * C_psi' + 3) * (L ^ ρ * Real.exp (C_DY * L ^ (ρ + β)))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBw2 2) (by norm_num)
      _ = (16384 * (16384 * C_psi' + 3) ^ 2 * (L ^ ρ) ^ 2) * (Real.exp (C_DY * L ^ (ρ + β))) ^ 2 := by ring
      _ = (16384 * (16384 * C_psi' + 3) ^ 2 * L ^ (2 * ρ)) * Real.exp (2 * C_DY * L ^ (ρ + β)) := by
            rw [hsqL, hsqE]
      _ ≤ Real.exp (L ^ (ρ + β)) * Real.exp (2 * C_DY * L ^ (ρ + β)) :=
            mul_le_mul_of_nonneg_right hel (Real.exp_pos _).le
      _ = Real.exp ((2 * C_DY + 1) * L ^ (ρ + β)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C_G * L ^ (ρ + β)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by dsimp only [C_G]; linarith) (Real.rpow_nonneg hL_pos.le _))
  -- Curve count bound `N_t + N_s + N_v ≤ exp (C_N_exp * L ^ (ρ + β))`.
  have hcurve_cnt : ∀ π ∈ P_set,
      ((2 * (2 * R + 1) : ℕ) : ℝ) + ((2 * (2 * R + 1) : ℕ) : ℝ) +
        ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ) ≤
        1 * Real.exp (C_N_exp * L ^ (ρ + β)) := by
    intro π hπ
    have hst := (Finset.mem_filter.mp hπ).2
    let D_max : ℝ := Real.exp ((k : ℝ) * C_log * L ^ (ρ + β))
    let S_card : ℝ := Real.exp ((k : ℝ) * c_max * L ^ β)
    let S_prod : ℝ := Real.exp ((k : ℝ) * C_log * L ^ β)
    have hDmax1 : 1 ≤ D_max := Real.one_le_exp (by positivity)
    have hSc1 : 1 ≤ S_card := Real.one_le_exp (by positivity)
    have hSp1 : 1 ≤ S_prod := Real.one_le_exp (by positivity)
    have hPcard_prod : (∏ i : Fin k, ((P i).card : ℝ)) ≤ S_card := by
      calc ∏ i : Fin k, ((P i).card : ℝ)
          ≤ ∏ _i : Fin k, Real.exp (c_max * L ^ β) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hP_card i
        _ = (Real.exp (c_max * L ^ β)) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp ((k : ℝ) * c_max * L ^ β) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hPprod_max : ∀ S : Finset (Fin k), ∀ x : (i : S) → ℕ, (∀ i, x i ∈ P i.1) →
        ((∏ i, x i : ℕ) : ℝ) ≤ S_prod := by
      intro S x hx
      rw [Nat.cast_prod]
      calc ∏ i : S, (x i : ℝ)
          ≤ ∏ _i : S, Real.exp (C_log * L ^ β) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hP_max i.1 (x i) (hx i)
        _ = (Real.exp (C_log * L ^ β)) ^ S.card := by simp
        _ ≤ (Real.exp (C_log * L ^ β)) ^ k :=
            pow_le_pow_right₀ (Real.one_le_exp (by positivity))
              ((Finset.card_le_univ S).trans_eq (Fintype.card_fin k))
        _ = S_prod := by dsimp only [S_prod]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hd_le : ∀ t : Fin (2 * R + 1), ∀ d ∈ D_set_of (π.2 t), (d : ℝ) ≤ 2 * D_max := by
      intro t d hd
      obtain ⟨b_vec, _, rfl⟩ := Finset.mem_image.mp hd
      have hd_le_c : tupleProd (fun i => (π.2 t i).erase (b_vec i)) ≤ tupleProd (π.2 t) := by
        unfold tupleProd
        refine Finset.prod_le_prod fun i _ => ?_
        exact Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _)
          (fun p hp _ => (hP_prime i p ((Finset.mem_powersetCard.mp
            (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)).1 hp)).one_le)
      have hc_le_Dmax : (tupleProd (π.2 t) : ℝ) ≤ D_max := by
        unfold tupleProd; rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((∏ p ∈ π.2 t i, p : ℕ) : ℝ)
            ≤ ∏ i : Fin k, (Real.exp (C_log * L ^ β)) ^ (J i + 1) := by
              refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
              have hci := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)
              rw [Nat.cast_prod]
              calc ∏ p ∈ π.2 t i, (p : ℝ)
                  ≤ ∏ _p ∈ π.2 t i, Real.exp (C_log * L ^ β) :=
                    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => hP_max i p (hci.1 hp)
                _ = (Real.exp (C_log * L ^ β)) ^ (J i + 1) := by rw [Finset.prod_const, hci.2]
          _ = Real.exp ((∑ i : Fin k, ((J i + 1 : ℕ) : ℝ)) * (C_log * L ^ β)) := by
              simp_rw [← Real.exp_nat_mul]; rw [← Real.exp_sum, ← Finset.sum_mul]
          _ ≤ Real.exp (((k : ℝ) * L ^ ρ) * (C_log * L ^ β)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ_sum (by positivity))
          _ = D_max := by dsimp only [D_max]; congr 1; rw [Real.rpow_add hL_pos]; ring
      have hcast : (tupleProd (fun i => (π.2 t i).erase (b_vec i)) : ℝ) ≤ (tupleProd (π.2 t) : ℝ) := by
        exact_mod_cast hd_le_c
      linarith [hDmax1]
    have hcard_vs := card_pathVertSlicesFinset_le (w := π.1) lam hY1 hDmax1 hSc1 hSp1 hlam_nn hP_ne hPcard_prod
      hPprod_max (fun t => (hst.2.2.1 t).2.2.2) hd_le
    have hshim_le : (shimProd J : ℝ) ≤ (k : ℝ) ^ k * L ^ ((k : ℝ) * ρ) := by
      unfold shimProd; rw [Nat.cast_prod]
      have hper : ∀ i : Fin k, ((J i + 1 : ℕ) : ℝ) ≤ (k : ℝ) * L ^ ρ := fun i =>
        (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (α := ℝ) (J j + 1)) (Finset.mem_univ i)).trans hJ_sum
      calc ∏ i : Fin k, ((J i + 1 : ℕ) : ℝ)
          ≤ ∏ _i : Fin k, ((k : ℝ) * L ^ ρ) := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hper i
        _ = ((k : ℝ) * L ^ ρ) ^ k := by simp
        _ = (k : ℝ) ^ k * (L ^ ρ) ^ k := mul_pow _ _ _
        _ = (k : ℝ) ^ k * L ^ ((k : ℝ) * ρ) := by
            rw [← Real.rpow_natCast (L ^ ρ), ← Real.rpow_mul hL_pos.le]; congr 2; ring
    have hY_le_exp : Y ≤ Real.exp (C_log * L ^ β) := by
      rw [← Real.exp_log hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
    set E_big : ℝ := Real.exp ((3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log) * L ^ (ρ + β))
    have hE_big_ge1 : 1 ≤ E_big := Real.one_le_exp (by positivity)
    have hDY2_le : D_max * Y ^ 2 ≤ E_big := by
      calc D_max * Y ^ 2 ≤ D_max * (Real.exp (C_log * L ^ β)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY_pos.le hY_le_exp 2) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * C_log * L ^ (ρ + β) + 2 * C_log * L ^ β) := by
            dsimp only [D_max]; rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ E_big := Real.exp_le_exp.mpr (by
            have h1 : 2 * C_log * L ^ β ≤ 2 * C_log * L ^ (ρ + β) :=
              mul_le_mul_of_nonneg_left hLβ_le_ρβ (by positivity)
            have h2 : 0 ≤ (2 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max) * L ^ (ρ + β) := by positivity
            have hrew : (3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log) * L ^ (ρ + β) =
                (k : ℝ) * C_log * L ^ (ρ + β) + 2 * C_log * L ^ (ρ + β) +
                (2 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max) * L ^ (ρ + β) := by ring
            linarith)
    have hDS32_le : D_max * S_card ^ 3 * S_prod ^ 2 ≤ E_big := by
      have hrew : D_max * S_card ^ 3 * S_prod ^ 2 =
          Real.exp ((k : ℝ) * C_log * L ^ (ρ + β) + (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ β) := by
        dsimp only [D_max, S_card, S_prod]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hrew]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ β ≤
          (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ (ρ + β) :=
        mul_le_mul_of_nonneg_left hLβ_le_ρβ (by positivity)
      have h2 : 0 ≤ 2 * C_log * L ^ (ρ + β) := by positivity
      have hrew2 : (3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log) * L ^ (ρ + β) =
          (k : ℝ) * C_log * L ^ (ρ + β) + (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ (ρ + β) +
          2 * C_log * L ^ (ρ + β) := by ring
      linarith
    have h2R1 : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * L ^ ρ := by push_cast; linarith
    have hLpow1 : 1 ≤ L ^ ((2 * (k : ℝ) + 1) * ρ) := Real.one_le_rpow hL1 (by positivity)
    have hLρ_k1 : L ^ ρ ≤ L ^ ((2 * (k : ℝ) + 1) * ρ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by
        have h2k : (0 : ℝ) ≤ 2 * (k : ℝ) * ρ := by positivity
        have hrew : (2 * (k : ℝ) + 1) * ρ = ρ + 2 * (k : ℝ) * ρ := by ring
        linarith)
    have hLkρ : L ^ ((k : ℝ) * ρ) ≤ L ^ (2 * (k : ℝ) * ρ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by
        have hkρ : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
        have hrew : 2 * (k : ℝ) * ρ = (k : ℝ) * ρ + (k : ℝ) * ρ := by ring
        linarith)
    have hshim_sq : (shimProd J : ℝ) ^ 2 ≤ (k : ℝ) ^ (2 * k) * L ^ (2 * (k : ℝ) * ρ) := by
      calc (shimProd J : ℝ) ^ 2 ≤ ((k : ℝ) ^ k * L ^ ((k : ℝ) * ρ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hshim_le 2
        _ = ((k : ℝ) ^ k) ^ 2 * (L ^ ((k : ℝ) * ρ)) ^ 2 := mul_pow _ _ _
        _ = (k : ℝ) ^ (2 * k) * L ^ (2 * (k : ℝ) * ρ) := by
            rw [← pow_mul, mul_comm k 2, sq, ← Real.rpow_add hL_pos]; congr 2; ring
    have hprod_L : L ^ ρ * L ^ (2 * (k : ℝ) * ρ) = L ^ ((2 * (k : ℝ) + 1) * ρ) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hinner :
        2 + 4096 * (shimProd J : ℝ) * D_max * Y ^ 2 +
          (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D_max * S_card ^ 3 * S_prod ^ 2 ≤
        (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k)) *
          L ^ (2 * (k : ℝ) * ρ) * E_big := by
      have hL2k1 : 1 ≤ L ^ (2 * (k : ℝ) * ρ) := Real.one_le_rpow hL1 (by positivity)
      have ha : (2 : ℝ) ≤ 2 * L ^ (2 * (k : ℝ) * ρ) * E_big := by
        have := one_le_mul_of_one_le_of_one_le hL2k1 hE_big_ge1; linarith
      have hb : 4096 * (shimProd J : ℝ) * D_max * Y ^ 2 ≤
          4096 * (k : ℝ) ^ k * L ^ (2 * (k : ℝ) * ρ) * E_big := by
        have h1 : (shimProd J : ℝ) ≤ (k : ℝ) ^ k * L ^ (2 * (k : ℝ) * ρ) :=
          hshim_le.trans (mul_le_mul_of_nonneg_left hLkρ (by positivity))
        have h2 := mul_le_mul h1 hDY2_le (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4096)
        linarith
      have hc : (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D_max * S_card ^ 3 * S_prod ^ 2 ≤
          (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k) * L ^ (2 * (k : ℝ) * ρ) * E_big := by
        have h2 := mul_le_mul hshim_sq hDS32_le (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ) * 4096)
        linarith
      linarith
    have h4R : ((2 * (2 * R + 1) : ℕ) : ℝ) + ((2 * (2 * R + 1) : ℕ) : ℝ) ≤
        12 * L ^ ((2 * (k : ℝ) + 1) * ρ) * E_big := by
      have h1 : ((2 * (2 * R + 1) : ℕ) : ℝ) + ((2 * (2 * R + 1) : ℕ) : ℝ) ≤ 12 * L ^ ρ := by
        push_cast; linarith
      have h2 : L ^ ρ ≤ L ^ ((2 * (k : ℝ) + 1) * ρ) * E_big :=
        hLρ_k1.trans (le_mul_of_one_le_right (Real.rpow_nonneg hL_pos.le _) hE_big_ge1)
      linarith
    have hvs_tot : ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ) ≤
        3 * (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k)) *
          L ^ ((2 * (k : ℝ) + 1) * ρ) * E_big := by
      calc ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ)
          ≤ (3 * L ^ ρ) * ((2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k)) *
              L ^ (2 * (k : ℝ) * ρ) * E_big) :=
            hcard_vs.trans (mul_le_mul h2R1 hinner (by positivity) (by positivity))
        _ = 3 * (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k)) *
              (L ^ ρ * L ^ (2 * (k : ℝ) * ρ)) * E_big := by ring
        _ = _ := by rw [hprod_L]
    have hel := hnv_el L hL_nv'
    rw [one_mul]
    calc ((2 * (2 * R + 1) : ℕ) : ℝ) + ((2 * (2 * R + 1) : ℕ) : ℝ) +
            ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ)
        ≤ (C_nv_poly * L ^ ((2 * (k : ℝ) + 1) * ρ)) * E_big := by dsimp only [C_nv_poly]; linarith
      _ ≤ Real.exp (L ^ (ρ + β)) * E_big := mul_le_mul_of_nonneg_right hel (Real.exp_pos _).le
      _ = Real.exp ((3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log + 1) * L ^ (ρ + β)) := by
          dsimp only [E_big]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C_N_exp * L ^ (ρ + β)) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by dsimp only [C_N_exp]; linarith) (Real.rpow_nonneg hL_pos.le _))
  -- Apply `TransferOperator.lemma21_root_average_error`!
  set M₁ : ℕ := ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊
  set M₂ : ℕ := ⌈(h : ℝ) ^ (δ₁ / 100)⌉₊
  have hh_posR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne h))
  have hM₁_pos : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hh_posR _)).ne'
  have hM₂_pos : 1 ≤ M₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hh_posR _)).ne'
  have hl21 := hl21_asymp P_set (h := h) (S_max := S_max) (A := A) (B₀ := N₀)
    (R_val := (R : ℝ)) (G_lip := G_lip)
    (fun π => closedRelPathWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2)
    (fun π => pathPrimeProd π.2) (fun π => pathS0 π.1 π.2) (fun π => pathS2 π.1 π.2)
    (fun π => pathLCrt π.1 π.2)
    (fun π => pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2)
    (fun π => pathBdryCells M₁ M₂ P lam Y α_h π.1 π.2)
    (fun _ => 2 * (2 * R + 1)) (fun _ => 2 * (2 * R + 1))
    (fun π => (pathVertSlicesFinset P lam Y π.1 π.2).card)
    (fun π => pathGammaT α_h π.1) (fun π => pathGammaS π.1)
    (fun π => pathVertSlices P lam Y π.1 π.2)
    hh_l21' hA2 hN₀2 hAh hN₀h hh_le hmin_ge hSmax_le_h hSmax_exp hW_exp
    (by dsimp only [G_lip]; positivity) hG_exp (Nat.cast_nonneg R) (by simpa using hR_le)
    (fun π hπ => by
      have hst := (Finset.mem_filter.mp hπ).2
      have hc_sub : ∀ t i, π.2 t i ⊆ P i := fun t i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)).1
      exact ⟨pathPrimeProd_squarefree hP_prime hc_sub, hS_path_le π hπ,
        pathPrimeProd_coprime hP_cop hc_sub, pathS0_mul_pathS2 hP_prime hc_sub,
        pathS0_coprime_pathS2 hP_prime hc_sub⟩)
    (fun π _ => pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h (fun _ => some true) π.1 π.2)
    (fun π hπ => by
      have hst := (Finset.mem_filter.mp hπ).2
      have hc_sub : ∀ t i, π.2 t i ⊆ P i := fun t i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hst.2.2.1 t).2.2.2 i)).1
      refine ⟨hcurve_cnt π hπ,
        fun m s₁ hs₁ s₂ hs₂ r₁ _ r₂ _ => pathGammaT_lipschitz hα_h_bounds.1 hα_h_bounds.2
          (fun t => (hst.2.2.1 t).2.1) m hs₁ hs₂ r₁ r₂,
        fun m t₁ _ t₂ _ r₁ _ r₂ _ => pathGammaS_lipschitz (fun t => (hst.2.2.1 t).2.1) m t₁ t₂ r₁ r₂,
        fun cell hcell => (Finset.mem_filter.mp hcell).2,
        fun cell hnotB => pathIndGeneral_const_off_bdryCells hM₁_pos hM₂_pos hY_pos hP_prime _ hc_sub hnotB⟩)
  -- Identify `T_sum` with `T_{R, D}` and bound the main integral via `continuous_model_moment_bound`!
  dsimp only at hl21 ⊢
  set A_D := goodTransferOpD h P J A N₀ V_i L A₀ Y D η_Y ψ₁ (isGoodPhysState P J A N₀ V_i lam Y)
  set T_RD : ℝ := ∑ v ∈ physVecsInBox h A N₀,
    physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A N₀ v))
  have hT_nn : 0 ≤ T_RD := Finset.sum_nonneg fun _ _ => physWeightedNormSq_nonneg (kappaJHetero_nonneg J fun i => (hV_pos i).le) _
  have hT_eq := physMomentTrace_eq_sum_meshClosedWalks (J := J) (V_i := V_i) (lam := lam)
    (L_val := L) (A₀ := A₀) (η_Y := η_Y)
    hR hY_pos hD_pos hA2 hN₀2 (by linarith) hC_psi'_ge hψ_even hψ_supp hP_prime hP_disj hP_cop hBw_ge hM_ge
  have hcont_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rTilde ∈ Set.Icc (0 : ℝ) 1,
      ‖contModelMoment (R := R) P J (activeRelVecs s t₀ rTilde α_h B_w) V_i lam L A₀ Y D rTilde η_Y ψ₁‖ ≤
        L ^ (-(2 * (R : ℝ) * E₀)) := fun s hs t₀ _ rTilde _ =>
    hmod_asymp hL_mod' hR hR_le hJ_sum hY_exp hY16 hsep hLQY hlogY hD_pos hs.1 hs.2
      hlam_lo hlam_ge hp_exp hp_min hP_min hJ_shim hV_lo hV_hi (fun _ => rfl)
      hF_int hF_inv hF_l1 hF_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp
      (fun i p hp => ⟨(hP_all i p hp).1, (hP_all i p hp).2.1, (hP_all i p hp).2.2.1⟩)
      hP_disj (fun w hw => by
        have hact := (Finset.mem_filter.mp hw).2
        exact ⟨hact.1, hact.2.1, hact.2.2.1⟩)
  have hint_bd := integral_meshClosedWalks_norm_le hR hY_pos hD_pos (by linarith) hC_psi'_ge
    (Real.rpow_nonneg hL_pos.le _) hψ_supp hP_prime hP_disj hBw_ge hM_ge hcont_bd
  have hT_div_norm : ‖((T_RD : ℂ) / ((A * N₀ : ℝ) : ℂ))‖ = T_RD / (A * N₀) := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hT_nn (by positivity))]
  have herr_le : L ^ (-(2 * (E₀ + 1) * (R : ℝ))) ≤ L ^ (-(2 * (R : ℝ) * E₀)) := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  set MainTerm : ℂ :=
    ((kappaH h * zeta2Inv : ℝ) : ℂ) *
      ∑ π ∈ P_set, closedRelPathWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 *
        ((∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
        ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
            pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2 (x, y, z) : ℝ) : ℂ)
  have hmain_le : ‖MainTerm‖ ≤ 15 * L ^ (-(2 * (R : ℝ) * E₀)) := by
    dsimp only [MainTerm]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (kappaH_nonneg h) zeta2Inv_pos.le)]
    have hk1 : kappaH h * zeta2Inv ≤ 1 :=
      (mul_le_mul (kappaH_le_one h) zeta2Inv_le_one zeta2Inv_pos.le zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul hk1 hint_bd (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hl21' : ‖(T_RD : ℂ) / ((A * N₀ : ℝ) : ℂ) - MainTerm‖ ≤ L ^ (-(2 * (E₀ + 1) * (R : ℝ))) := by
    have hTeq' : ((T_RD : ℂ)) =
        ∑ π ∈ P_set, closedRelPathWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 *
          ((∑ uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A N₀,
              pathIndGeneral P V_i lam Y α_h (fun _ => some true) π.1 π.2
                ((uv.1 : ℝ) / A, (uv.2 : ℝ) / N₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ) := hT_eq
    rw [hTeq']
    exact hl21
  rw [← hT_div_norm]
  calc ‖(T_RD : ℂ) / ((A * N₀ : ℝ) : ℂ)‖
      ≤ ‖(T_RD : ℂ) / ((A * N₀ : ℝ) : ℂ) - MainTerm‖ + ‖MainTerm‖ := norm_le_norm_sub_add _ _
    _ ≤ L ^ (-(2 * (E₀ + 1) * (R : ℝ))) + 15 * L ^ (-(2 * (R : ℝ) * E₀)) := add_le_add hl21' hmain_le
    _ ≤ L ^ (-(2 * (R : ℝ) * E₀)) + 15 * L ^ (-(2 * (R : ℝ) * E₀)) := add_le_add herr_le le_rfl
    _ = 16 * L ^ (-(2 * (R : ℝ) * E₀)) := by ring

end PhysicalMomentBound

end GoldbachE9
