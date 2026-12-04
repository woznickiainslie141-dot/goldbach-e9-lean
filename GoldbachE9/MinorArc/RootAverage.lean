import GoldbachE9.MinorArc.Kloosterman
import GoldbachE9.MinorArc.Lattice
import GoldbachE9.MinorArc.PathMesh
import GoldbachE9.Parameters
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Basepoint Parametrization, Mean Values, Equidistribution, and Anisotropic Grid Averaging

This module formalizes `rev1` §§4.5–4.6 using `GoldbachE9.lemmaK_modular_hyperbola`:
1. Elementary divisor power bound `card_divisors_le_rpow` (`τ(n) ≤ C_ε n^ε`).
2. Lemma P: Exact parametrization (`basepointSet`, `w_r`, `k_r`, `lemmaP_identities`,
   `lemmaP_bij_fixed_u`, `lemmaP_bij_fixed_v`, `lemmaP_line_equiv`, prescribed mod-`p` lines).
3. Euler constant identity `(4.3)` (`kappaH`, `zeta2Inv`, `localC`, `localC_identity`) and
   Lemma M (`lemmaM_avg_one`, `lemmaM_avg_two`).
4. Lemma 4.4' (`lemma44_basepoint_equidist`) with `q^{3/4}` Kloosterman bound.
5. Proposition 4.8 (`prop48_anisotropic_grid_average`) and Lipschitz boundary-cell bound
   (`boundary_cells_lipschitz_le`).
-/

namespace GoldbachE9

open scoped BigOperators Classical ArithmeticFunction ArithmeticFunction.Moebius
open Real Finset Filter Topology

/-! ## Section 1: Elementary Divisor and Logarithm Power Bounds -/

private lemma nat_add_one_le_two_pow (a : ℕ) : (a + 1 : ℝ) ≤ (2 : ℝ) ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ']
    linarith

private lemma one_add_mul_le_pow_real {δ : ℝ} (hδ : 0 ≤ δ) (a : ℕ) :
    1 + (a : ℝ) * δ ≤ (1 + δ) ^ a := by
  induction a with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ']
    have hnn : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
    nlinarith

/-- **Elementary Divisor Power Bound**: for every `ε > 0`, there exists `C > 0` such that
`τ(n) ≤ C * n^ε` for all `n ≥ 1`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  have h2ε_gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  let δ : ℝ := (2 : ℝ) ^ ε - 1
  have hδ_pos : 0 < δ := sub_pos.mpr h2ε_gt
  let M : ℝ := 1 + 1 / δ
  have hM_ge1 : 1 ≤ M := by
    have : 0 < 1 / δ := one_div_pos.mpr hδ_pos
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  refine ⟨M ^ B, pow_pos hM_pos B, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hn0
    conv_lhs => rw [hnat]
    push_cast
    rfl
  have hrpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    rw [hn_prod, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  have hstep_factor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p ≤ B then M else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    let a : ℕ := n.factorization p
    have hpow_eq : ((p : ℝ) ^ a) ^ ε = ((p : ℝ) ^ ε) ^ a := by
      rw [← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le, mul_comm,
        Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    rw [hpow_eq]
    split_ifs with hle
    · -- Small prime `p ≤ B`: `(a + 1) ≤ M * (2^ε)^a ≤ M * (p^ε)^a`.
      have h1 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp_ge2 hε.le
      have h2 : ((2 : ℝ) ^ ε) ^ a ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by positivity) h1 a
      have h3 : 1 + (a : ℝ) * δ ≤ ((2 : ℝ) ^ ε) ^ a := by
        have h1d : 1 + δ = (2 : ℝ) ^ ε := by dsimp only [δ]; ring
        rw [← h1d]
        exact one_add_mul_le_pow_real hδ_pos.le a
      have h4 : ((a + 1 : ℕ) : ℝ) ≤ M * (1 + (a : ℝ) * δ) := by
        push_cast
        have hprod : M * (1 + (a : ℝ) * δ) = (a : ℝ) + 1 + ((a : ℝ) * δ + 1 / δ) := by
          dsimp only [M]
          field_simp [hδ_pos.ne']
          ring
        rw [hprod]
        have hnn : 0 ≤ (a : ℝ) * δ + 1 / δ := by positivity
        linarith
      calc ((a + 1 : ℕ) : ℝ)
          ≤ M * (1 + (a : ℝ) * δ) := h4
        _ ≤ M * ((2 : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left h3 hM_pos.le
        _ ≤ M * ((p : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left h2 hM_pos.le
    · -- Large prime `p > B`: `p ≥ 2^(1/ε)`, so `p^ε ≥ 2`, hence `(p^ε)^a ≥ 2^a ≥ a + 1`.
      rw [one_mul]
      have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hlt : B < p := Nat.lt_of_not_ge hle
        have hceil : (2 : ℝ) ^ (1 / ε) ≤ (B : ℝ) := Nat.le_ceil _
        have hBp : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlt.le
        linarith
      have hpe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
          Real.rpow_le_rpow (by positivity) hp_ge hε.le
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
          Real.rpow_one] at h1
        exact h1
      have h2a : (2 : ℝ) ^ a ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) hpe a
      have ha1 : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        push_cast
        exact nat_add_one_le_two_pow a
      exact ha1.trans h2a
  have hprod_le :
      (n.divisors.card : ℝ) ≤
        (∏ p ∈ n.primeFactors, if p ≤ B then M else 1) * (n : ℝ) ^ ε := by
    rw [hcard, hrpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hstep_factor
  have hsmall : (∏ p ∈ n.primeFactors, if p ≤ B then M else 1) ≤ M ^ B := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : n.primeFactors.filter (· ≤ B) ⊆ Finset.Icc 1 B := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp'.1).pos, hp'.2⟩
    have hcard_le : (n.primeFactors.filter (· ≤ B)).card ≤ B := by
      calc (n.primeFactors.filter (· ≤ B)).card
          ≤ (Finset.Icc 1 B).card := Finset.card_le_card hsub
        _ = B := by simp
    exact pow_le_pow_right₀ hM_ge1 hcard_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))

/-- Elementary log power bound: for `ε > 0` and `x ≥ 1`, `log x ≤ (1 / ε) * x ^ ε`. -/
lemma log_le_div_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (1 / ε) * x ^ ε := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
  rw [Real.log_rpow hx_pos] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  calc Real.log x = (1 / ε) * (ε * Real.log x) := by field_simp [hε.ne']
    _ ≤ (1 / ε) * x ^ ε := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Elementary `1 + log x` power bound: for `ε > 0` and `x ≥ 1`, `1 + log x ≤ (1 + 1 / ε) * x ^ ε`. -/
lemma one_add_log_le_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have h2 : Real.log x ≤ (1 / ε) * x ^ ε := log_le_div_rpow hε hx
  linarith

/-! ## Section 2: Lemma P — Exact Parametrization and Mod-`p` Line Equivalence -/

/-- The basepoint set `𝒱_h = {(u, v) ∈ ℕ² : u ≥ 2, v ≥ 1, gcd(u, v) = 1, gcd(uv, h) = 1}`. -/
def basepointSet (h : ℕ) : Set (ℕ × ℕ) :=
  {uv : ℕ × ℕ | 2 ≤ uv.1 ∧ 1 ≤ uv.2 ∧ Nat.Coprime uv.1 uv.2 ∧ Nat.Coprime (uv.1 * uv.2) h}

/-- Minimal non-negative residue `w_r(h, u, v) = (h * v⁻¹ mod u).val ∈ [0, u)`. -/
noncomputable def w_r (h u v : ℕ) : ℕ :=
  ((h : ZMod u) * (v : ZMod u)⁻¹).val

/-- Second-row entry `k_r(h, u, v) = (v * w_r - h) / u ∈ ℤ`. -/
noncomputable def k_r (h u v : ℕ) : ℤ :=
  ((v : ℤ) * (w_r h u v : ℤ) - (h : ℤ)) / (u : ℤ)

lemma w_r_lt_u {h u v : ℕ} (hu : 2 ≤ u) : w_r h u v < u := by
  have : NeZero u := ⟨by omega⟩
  exact ZMod.val_lt _

lemma lemmaP_v_mul_wr {h u v : ℕ} (hu : 2 ≤ u) (hcop_uv : Nat.Coprime u v) :
    (v : ZMod u) * (w_r h u v : ZMod u) = (h : ZMod u) := by
  have : NeZero u := ⟨by omega⟩
  unfold w_r
  rw [ZMod.natCast_zmod_val]
  have hv : (v : ZMod u) * (v : ZMod u)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one v hcop_uv.symm
  calc (v : ZMod u) * ((h : ZMod u) * (v : ZMod u)⁻¹)
      = (h : ZMod u) * ((v : ZMod u) * (v : ZMod u)⁻¹) := by ring
    _ = (h : ZMod u) := by rw [hv, mul_one]

lemma lemmaP_u_mul_kr {h u v : ℕ} (hu : 2 ≤ u) (hcop_uv : Nat.Coprime u v) :
    (u : ℤ) * k_r h u v = (v : ℤ) * (w_r h u v : ℤ) - (h : ℤ) := by
  unfold k_r
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [lemmaP_v_mul_wr hu hcop_uv, sub_self]

/-- **Lemma P(1) (Identities)**: for every `(u, v) ∈ basepointSet h`,
`v * w_r ≡ h (mod u)`, `gcd(w_r, u) = 1`, `u * k_r ≡ -h (mod v)`, and
`w_r / u = k_r / v + h / (u * v)`. -/
theorem lemmaP_identities {h u v : ℕ} (huv : (u, v) ∈ basepointSet h) :
    (v : ZMod u) * (w_r h u v : ZMod u) = (h : ZMod u) ∧
    Nat.Coprime (w_r h u v) u ∧
    (u : ZMod v) * (k_r h u v : ZMod v) = -(h : ZMod v) ∧
    (w_r h u v : ℝ) / (u : ℝ) = (k_r h u v : ℝ) / (v : ℝ) + (h : ℝ) / ((u : ℝ) * (v : ℝ)) := by
  rcases huv with ⟨hu, hv, hcop_uv, hcop_h⟩
  have hcop_uh : Nat.Coprime u h := Nat.Coprime.coprime_mul_right hcop_h
  have hmul_wr : (v : ZMod u) * (w_r h u v : ZMod u) = (h : ZMod u) := lemmaP_v_mul_wr hu hcop_uv
  have huk : (u : ℤ) * k_r h u v = (v : ℤ) * (w_r h u v : ℤ) - (h : ℤ) := lemmaP_u_mul_kr hu hcop_uv
  refine ⟨hmul_wr, ?_, ?_, ?_⟩
  · -- `Nat.Coprime (w_r h u v) u`
    apply Nat.coprime_of_dvd
    intro p hp hpw hpu
    have hph_Z : (p : ℤ) ∣ (h : ℤ) := by
      have hp_u : (p : ℤ) ∣ (u : ℤ) := Int.ofNat_dvd.mpr hpu
      have hp_w : (p : ℤ) ∣ (w_r h u v : ℤ) := Int.ofNat_dvd.mpr hpw
      have heq : (h : ℤ) = (v : ℤ) * (w_r h u v : ℤ) - (u : ℤ) * k_r h u v := by linarith
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hp_w _) (dvd_mul_of_dvd_left hp_u _)
    have hph : p ∣ h := Int.ofNat_dvd.mp hph_Z
    exact hp.not_dvd_one (hcop_uh ▸ Nat.dvd_gcd hpu hph)
  · -- `(u : ZMod v) * (k_r h u v : ZMod v) = -(h : ZMod v)`
    have hdvd : (v : ℤ) ∣ (u : ℤ) * k_r h u v - (-(h : ℤ)) :=
      ⟨(w_r h u v : ℤ), by linarith⟩
    have h0 : (((u : ℤ) * k_r h u v - (-(h : ℤ)) : ℤ) : ZMod v) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  · -- `(w_r : ℝ) / u = k_r / v + h / (u * v)`
    have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hukR : (u : ℝ) * (k_r h u v : ℝ) = (v : ℝ) * (w_r h u v : ℝ) - (h : ℝ) := by
      exact_mod_cast huk
    field_simp [huR, hvR]
    linarith

/-- **Lemma P(2) (Fixed `u` Bijection)**: for fixed `u ≥ 2` with `Nat.Coprime u h`,
`v ↦ (v, w_r h u v)` is a bijection between `{v ≥ 1 | Nat.Coprime v (u * h)}` and
`{(v, w) | 1 ≤ v ∧ Nat.Coprime v h ∧ w < u ∧ (v * w : ZMod u) = h}`. -/
theorem lemmaP_bij_fixed_u {h u : ℕ} (hu : 2 ≤ u) (hcop_uh : Nat.Coprime u h) :
    Set.BijOn (fun v => (v, w_r h u v))
      {v : ℕ | 1 ≤ v ∧ Nat.Coprime v (u * h)}
      {vw : ℕ × ℕ | 1 ≤ vw.1 ∧ Nat.Coprime vw.1 h ∧ vw.2 < u ∧
        (vw.1 : ZMod u) * (vw.2 : ZMod u) = (h : ZMod u)} := by
  have : NeZero u := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases hv with ⟨hv1, hcop⟩
    have hcop_vu : Nat.Coprime v u := (Nat.Coprime.coprime_mul_right hcop.symm).symm
    have hcop_vh : Nat.Coprime v h := (Nat.Coprime.coprime_mul_left hcop.symm).symm
    exact ⟨hv1, hcop_vh, w_r_lt_u hu, lemmaP_v_mul_wr hu hcop_vu.symm⟩
  · intro v₁ _ v₂ _ heq
    exact congrArg Prod.fst heq
  · rintro ⟨v, w⟩ ⟨hv1, hcop_vh, hwu, hmul⟩
    have hcop_vu : Nat.Coprime v u := by
      apply Nat.coprime_of_dvd
      intro p hp hpv hpu
      have hdvd_u : (u : ℤ) ∣ (v : ℤ) * (w : ℤ) - (h : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hmul, sub_self]
      obtain ⟨q, hq⟩ := hdvd_u
      have hph_Z : (p : ℤ) ∣ (h : ℤ) := by
        have heq : (h : ℤ) = (v : ℤ) * (w : ℤ) - (u : ℤ) * q := by linarith
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpv) _)
          (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpu) _)
      exact hp.not_dvd_one (hcop_uh ▸ Nat.dvd_gcd hpu (Int.ofNat_dvd.mp hph_Z))
    have hcop_vuh : Nat.Coprime v (u * h) := hcop_vu.mul_right hcop_vh
    have hw_eq : w_r h u v = w := by
      have hv_inv : (v : ZMod u)⁻¹ * (v : ZMod u) = 1 := by
        rw [mul_comm, ZMod.coe_mul_inv_eq_one v hcop_vu]
      have hz : (h : ZMod u) * (v : ZMod u)⁻¹ = (w : ZMod u) := by
        calc (h : ZMod u) * (v : ZMod u)⁻¹
            = ((v : ZMod u) * (w : ZMod u)) * (v : ZMod u)⁻¹ := by rw [← hmul]
          _ = ((v : ZMod u)⁻¹ * (v : ZMod u)) * (w : ZMod u) := by ring
          _ = (w : ZMod u) := by rw [hv_inv, one_mul]
      unfold w_r
      rw [hz, ZMod.val_natCast_of_lt hwu]
    exact ⟨v, ⟨hv1, hcop_vuh⟩, Prod.ext rfl hw_eq⟩

/-- **Lemma P(2) (Fixed `v` Bijection)**: for fixed `v ≥ 1` with `Nat.Coprime v h`,
`u ↦ (u, k_r h u v)` is a bijection between `{u ≥ 2 | Nat.Coprime u (v * h)}` and
`{(u, k) | 2 ≤ u ∧ Nat.Coprime u h ∧ (u * k : ZMod v) = -h ∧ 0 ≤ k/v + h/(uv) < 1}`. -/
theorem lemmaP_bij_fixed_v {h v : ℕ} (hv : 1 ≤ v) (hcop_vh : Nat.Coprime v h) :
    Set.BijOn (fun u => (u, k_r h u v))
      {u : ℕ | 2 ≤ u ∧ Nat.Coprime u (v * h)}
      {uk : ℕ × ℤ | 2 ≤ uk.1 ∧ Nat.Coprime uk.1 h ∧
        (uk.1 : ZMod v) * (uk.2 : ZMod v) = -(h : ZMod v) ∧
        0 ≤ (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / ((uk.1 : ℝ) * (v : ℝ)) ∧
        (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / ((uk.1 : ℝ) * (v : ℝ)) < 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases hu with ⟨hu2, hcop⟩
    have hcop_uv : Nat.Coprime u v := (Nat.Coprime.coprime_mul_right hcop.symm).symm
    have hcop_uh : Nat.Coprime u h := (Nat.Coprime.coprime_mul_left hcop.symm).symm
    have huv : (u, v) ∈ basepointSet h := ⟨hu2, hv, hcop_uv, hcop_uh.mul_left hcop_vh⟩
    have ⟨_, _, hmod, hreal⟩ := lemmaP_identities huv
    refine ⟨hu2, hcop_uh, hmod, ?_, ?_⟩
    · rw [← hreal]; positivity
    · rw [← hreal]
      have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_lt_one huR).mpr (by exact_mod_cast w_r_lt_u hu2)
  · intro u₁ _ u₂ _ heq
    exact congrArg Prod.fst heq
  · rintro ⟨u, k⟩ ⟨hu2, hcop_uh, hmod, hlo, hhi⟩
    have : NeZero u := ⟨by omega⟩
    have hdvd_v : (v : ℤ) ∣ (u : ℤ) * k + (h : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hmod, neg_add_cancel]
    let wZ : ℤ := ((u : ℤ) * k + (h : ℤ)) / (v : ℤ)
    have hwZ_eq : (v : ℤ) * wZ = (u : ℤ) * k + (h : ℤ) := Int.mul_ediv_cancel' hdvd_v
    have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hvR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos huR hvR
    have hsum_R : (u : ℝ) * (k : ℝ) + (h : ℝ) =
        ((k : ℝ) / (v : ℝ) + (h : ℝ) / ((u : ℝ) * (v : ℝ))) * ((u : ℝ) * (v : ℝ)) := by
      field_simp [huR.ne', hvR.ne']
    have hwZ_lo_R : (0 : ℝ) ≤ (v : ℝ) * (wZ : ℝ) := by
      have : (v : ℝ) * (wZ : ℝ) = (u : ℝ) * (k : ℝ) + (h : ℝ) := by exact_mod_cast hwZ_eq
      rw [this, hsum_R]
      exact mul_nonneg hlo huv_pos.le
    have hwZ_hi_R : (v : ℝ) * (wZ : ℝ) < (u : ℝ) * (v : ℝ) := by
      have : (v : ℝ) * (wZ : ℝ) = (u : ℝ) * (k : ℝ) + (h : ℝ) := by exact_mod_cast hwZ_eq
      rw [this, hsum_R]
      calc ((k : ℝ) / (v : ℝ) + (h : ℝ) / ((u : ℝ) * (v : ℝ))) * ((u : ℝ) * (v : ℝ))
          < 1 * ((u : ℝ) * (v : ℝ)) := mul_lt_mul_of_pos_right hhi huv_pos
        _ = (u : ℝ) * (v : ℝ) := one_mul _
    have hwZ_lo : 0 ≤ wZ := by
      have : (0 : ℝ) ≤ (wZ : ℝ) := nonneg_of_mul_nonneg_right hwZ_lo_R hvR
      exact_mod_cast this
    have hwZ_hi : wZ < (u : ℤ) := by
      have : (wZ : ℝ) < (u : ℝ) := by nlinarith
      exact_mod_cast this
    let w : ℕ := wZ.toNat
    have hw_cast : (w : ℤ) = wZ := Int.toNat_of_nonneg hwZ_lo
    have hwu : w < u := by omega
    have hvw_eq : (v : ℤ) * (w : ℤ) = (u : ℤ) * k + (h : ℤ) := by rw [hw_cast, hwZ_eq]
    have hcop_uv : Nat.Coprime u v := by
      apply Nat.coprime_of_dvd
      intro p hp hpu hpv
      have hph_Z : (p : ℤ) ∣ (h : ℤ) := by
        have heq : (h : ℤ) = (v : ℤ) * (w : ℤ) - (u : ℤ) * k := by linarith
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpv) _)
          (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpu) _)
      exact hp.not_dvd_one (hcop_vh ▸ Nat.dvd_gcd hpv (Int.ofNat_dvd.mp hph_Z))
    have hcop_uvh : Nat.Coprime u (v * h) := hcop_uv.mul_right hcop_uh
    have hmul_u : (v : ZMod u) * (w : ZMod u) = (h : ZMod u) := by
      have hdvd_u : (u : ℤ) ∣ (v : ℤ) * (w : ℤ) - (h : ℤ) := ⟨k, by linarith⟩
      have h0 : (((v : ℤ) * (w : ℤ) - (h : ℤ) : ℤ) : ZMod u) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mpr hdvd_u
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hw_eq : w_r h u v = w := by
      have hv_inv : (v : ZMod u)⁻¹ * (v : ZMod u) = 1 := by
        rw [mul_comm, ZMod.coe_mul_inv_eq_one v hcop_uv.symm]
      have hz : (h : ZMod u) * (v : ZMod u)⁻¹ = (w : ZMod u) := by
        calc (h : ZMod u) * (v : ZMod u)⁻¹
            = ((v : ZMod u) * (w : ZMod u)) * (v : ZMod u)⁻¹ := by rw [← hmul_u]
          _ = ((v : ZMod u)⁻¹ * (v : ZMod u)) * (w : ZMod u) := by ring
          _ = (w : ZMod u) := by rw [hv_inv, one_mul]
      unfold w_r
      rw [hz, ZMod.val_natCast_of_lt hwu]
    have hk_eq : k_r h u v = k := by
      unfold k_r
      rw [hw_eq]
      have hu0 : (u : ℤ) ≠ 0 := by omega
      have hnum : (v : ℤ) * (w : ℤ) - (h : ℤ) = (u : ℤ) * k := by linarith
      rw [hnum, Int.mul_ediv_cancel_left k hu0]
    exact ⟨u, ⟨hu2, hcop_uvh⟩, Prod.ext rfl hk_eq⟩

/-- Automatic coprimality: if `(u, v) ∈ basepointSet h` and `w_r ≡ l_crt * u (mod S₂)`,
then `Nat.Coprime u S₂`. -/
lemma lemmaP_coprime_u_S2 {h u v S₂ : ℕ} {l_crt : ℤ}
    (huv : (u, v) ∈ basepointSet h)
    (hw : (w_r h u v : ZMod S₂) = (l_crt * (u : ℤ) : ZMod S₂)) :
    Nat.Coprime u S₂ := by
  have hcop_wu : Nat.Coprime (w_r h u v) u := (lemmaP_identities huv).2.1
  apply Nat.coprime_of_dvd
  intro p hp hpu hpS2
  have hdvd_S2 : (S₂ : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using sub_eq_zero.mpr hw
  have hp_sub : (p : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) :=
    dvd_trans (Int.ofNat_dvd.mpr hpS2) hdvd_S2
  have hp_lu : (p : ℤ) ∣ l_crt * (u : ℤ) := dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hpu) _
  have hp_wZ : (p : ℤ) ∣ (w_r h u v : ℤ) := by
    have : (w_r h u v : ℤ) = ((w_r h u v : ℤ) - l_crt * (u : ℤ)) + l_crt * (u : ℤ) := by ring
    rw [this]
    exact dvd_add hp_sub hp_lu
  exact hp.not_dvd_one (hcop_wu ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp hp_wZ) hpu)

/-- Automatic coprimality: if `(u, v) ∈ basepointSet h` and `S₀ ∣ u`, then `Nat.Coprime v S₀`. -/
lemma lemmaP_coprime_v_S0 {h u v S₀ : ℕ} (huv : (u, v) ∈ basepointSet h) (hS0 : S₀ ∣ u) :
    Nat.Coprime v S₀ :=
  Nat.Coprime.coprime_dvd_right hS0 huv.2.2.1.symm

/-- **Lemma P(3) (Line Congruence Equivalence `(b) ↔ (c)`)**: for squarefree `S = S₀ * S₂`
with `Nat.Coprime S h` and `Nat.Coprime S₀ S₂`, any `l_crt : ℤ`, and any `(u, v) ∈ basepointSet h`:
`S₀ ∣ u ∧ (w_r : ZMod S₂) = l_crt * u ↔ S₀ ∣ u ∧ u * (k_r - l_crt * v) ≡ -h (mod S₂ * v)`. -/
theorem lemmaP_line_equiv {h S S₀ S₂ : ℕ} (_hS_sqf : Squarefree S) (_hS_cop : Nat.Coprime S h)
    (_hS_eq : S = S₀ * S₂) (_hS02 : Nat.Coprime S₀ S₂) (l_crt : ℤ)
    {u v : ℕ} (huv : (u, v) ∈ basepointSet h) :
    (S₀ ∣ u ∧ (w_r h u v : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂)) ↔
    (S₀ ∣ u ∧ (((u : ℤ) * (k_r h u v - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
      ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))) := by
  have hu : 2 ≤ u := huv.1
  have hv : 1 ≤ v := huv.2.1
  have hcop_uv : Nat.Coprime u v := huv.2.2.1
  have huk : (u : ℤ) * k_r h u v = (v : ℤ) * (w_r h u v : ℤ) - (h : ℤ) := lemmaP_u_mul_kr hu hcop_uv
  have hkey : (u : ℤ) * (k_r h u v - l_crt * (v : ℤ)) - (-(h : ℤ)) =
      (v : ℤ) * ((w_r h u v : ℤ) - l_crt * (u : ℤ)) := by
    linear_combination huk
  have hv0 : (v : ℤ) ≠ 0 := by omega
  apply and_congr_right
  intro _
  constructor
  · intro hw
    have hdvd : (S₂ : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [Int.cast_sub] using sub_eq_zero.mpr hw
    have hdvd2 : ((S₂ * v : ℕ) : ℤ) ∣ (u : ℤ) * (k_r h u v - l_crt * (v : ℤ)) - (-(h : ℤ)) := by
      rw [hkey, Nat.cast_mul, mul_comm (S₂ : ℤ) (v : ℤ)]
      exact mul_dvd_mul_left (v : ℤ) hdvd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (S₂ * v)).mpr hdvd2
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  · intro hk
    have hdvd2 : ((S₂ * v : ℕ) : ℤ) ∣ (u : ℤ) * (k_r h u v - l_crt * (v : ℤ)) - (-(h : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      exact sub_eq_zero.mpr hk
    rw [hkey, Nat.cast_mul, mul_comm (S₂ : ℤ) (v : ℤ)] at hdvd2
    have hdvd : (S₂ : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) :=
      (mul_dvd_mul_iff_left hv0).mp hdvd2
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S₂).mpr hdvd
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp (by simpa using h0)

/-- Helper: for squarefree `m`, an integer is divisible by `m` iff it is divisible by every
prime factor of `m`. -/
lemma squarefree_int_dvd_iff_forall_primeFactors {m : ℕ} (hm : Squarefree m) (x : ℤ) :
    (m : ℤ) ∣ x ↔ ∀ p ∈ m.primeFactors, (p : ℤ) ∣ x := by
  constructor
  · intro h p hp
    exact dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)) h
  · intro hall
    have hnat : m ∣ x.natAbs := by
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      have haux : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → (∀ p ∈ t, p ∣ x.natAbs) →
          (∏ p ∈ t, p) ∣ x.natAbs := by
        intro t
        induction t using Finset.induction with
        | empty => intro _ _; simp
        | @insert q s hqs ih =>
          intro hpr hdvd
          rw [Finset.prod_insert hqs]
          have hq := hpr q (Finset.mem_insert_self q s)
          have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
            apply Nat.Coprime.prod_right
            intro p hp
            exact (Nat.coprime_primes hq (hpr p (Finset.mem_insert_of_mem hp))).mpr
              (fun h => hqs (h ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q s))
            (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
      exact haux m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
        (fun p hp => Int.ofNat_dvd_left.mp (hall p hp))
    exact Int.ofNat_dvd_left.mpr hnat

/-- **Lemma P(3) (Prescribed Mod-`p` Lines Equivalence `(a) ↔ (b)`)**:
Given squarefree `S` with `Nat.Coprime S h` and nondegenerate mod-`p` lines
`(a_p p, b_p p)` for `p ∈ S.primeFactors`, splitting `S = S₀ * S₂` where `S₀` collects primes
with `a_p ≡ 0 (mod p)` and `S₂` collects primes with `a_p ≢ 0 (mod p)`, with `l_crt : ℤ`
satisfying `a_p * l_crt ≡ b_p (mod p)` for `p ∣ S₂`:
`(u, w_r)` matches every prescribed mod-`p` line iff `S₀ ∣ u ∧ w_r ≡ l_crt * u (mod S₂)`. -/
theorem lemmaP_prescribed_lines_equiv {h S : ℕ} (hS_sqf : Squarefree S)
    (a_p b_p : ℕ → ℤ)
    (hnondeg : ∀ p ∈ S.primeFactors, (a_p p : ZMod p) ≠ 0 ∨ (b_p p : ZMod p) ≠ 0)
    (l_crt : ℤ)
    (hl : ∀ p ∈ S.primeFactors, (a_p p : ZMod p) ≠ 0 →
      (a_p p : ZMod p) * (l_crt : ZMod p) = (b_p p : ZMod p))
    {u v : ℕ} (_huv : (u, v) ∈ basepointSet h) :
    let S₀ := ∏ p ∈ S.primeFactors.filter (fun p => (a_p p : ZMod p) = 0), p
    let S₂ := ∏ p ∈ S.primeFactors.filter (fun p => (a_p p : ZMod p) ≠ 0), p
    (∀ p ∈ S.primeFactors,
      (b_p p : ZMod p) * (u : ZMod p) = (a_p p : ZMod p) * (w_r h u v : ZMod p)) ↔
    (S₀ ∣ u ∧ (w_r h u v : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂)) := by
  intro S₀ S₂
  have hS_eq : S₀ * S₂ = S := by
    dsimp only [S₀, S₂]
    rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hS_sqf]
  have hS0_sqf : Squarefree S₀ := hS_sqf.squarefree_of_dvd ⟨S₂, hS_eq.symm⟩
  have hS2_sqf : Squarefree S₂ := hS_sqf.squarefree_of_dvd ⟨S₀, by rw [mul_comm]; exact hS_eq.symm⟩
  have hpf_S0 : S₀.primeFactors = S.primeFactors.filter (fun p => (a_p p : ZMod p) = 0) := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpS0, _⟩
      have hdvd_fin := (hp.prime.dvd_finsetProd_iff _).mp hpS0
      obtain ⟨q, hq, hpq⟩ := hdvd_fin
      have hq' := Finset.mem_filter.mp hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq'.1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
      subst heq
      exact ⟨hq'.1, hq'.2⟩
    · rintro ⟨hpS, ha0⟩
      have hp := Nat.prime_of_mem_primeFactors hpS
      refine ⟨hp, Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpS, ha0⟩), hS0_sqf.ne_zero⟩
  have hpf_S2 : S₂.primeFactors = S.primeFactors.filter (fun p => (a_p p : ZMod p) ≠ 0) := by
    ext p
    rw [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpS2, _⟩
      have hdvd_fin := (hp.prime.dvd_finsetProd_iff _).mp hpS2
      obtain ⟨q, hq, hpq⟩ := hdvd_fin
      have hq' := Finset.mem_filter.mp hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq'.1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
      subst heq
      exact ⟨hq'.1, hq'.2⟩
    · rintro ⟨hpS, ha_ne⟩
      have hp := Nat.prime_of_mem_primeFactors hpS
      refine ⟨hp, Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpS, ha_ne⟩), hS2_sqf.ne_zero⟩
  constructor
  · intro hall
    constructor
    · -- `S₀ ∣ u`
      have hZ : (S₀ : ℤ) ∣ (u : ℤ) := by
        rw [squarefree_int_dvd_iff_forall_primeFactors hS0_sqf]
        intro p hp
        rw [hpf_S0, Finset.mem_filter] at hp
        have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp.1⟩
        have hb_ne : (b_p p : ZMod p) ≠ 0 := (hnondeg p hp.1).resolve_left (not_not.mpr hp.2)
        have hline := hall p hp.1
        rw [hp.2, zero_mul] at hline
        have hu0 : (u : ZMod p) = 0 := (mul_eq_zero.mp hline).resolve_left hb_ne
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u : ℤ) p).mp (by simpa using hu0)
      exact Int.ofNat_dvd.mp hZ
    · -- `(w_r : ZMod S₂) = (l_crt * u : ZMod S₂)`
      have hZ : (S₂ : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) := by
        rw [squarefree_int_dvd_iff_forall_primeFactors hS2_sqf]
        intro p hp
        rw [hpf_S2, Finset.mem_filter] at hp
        have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp.1⟩
        have hline := hall p hp.1
        rw [← hl p hp.1 hp.2] at hline
        have heq : (a_p p : ZMod p) * ((w_r h u v : ZMod p) - (l_crt : ZMod p) * (u : ZMod p)) = 0 := by
          linear_combination -hline
        have hw0 : (w_r h u v : ZMod p) - (l_crt : ZMod p) * (u : ZMod p) = 0 :=
          (mul_eq_zero.mp heq).resolve_left hp.2
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact hw0)
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S₂).mpr hZ
      rw [Int.cast_sub] at h0
      exact sub_eq_zero.mp (by simpa using h0)
  · rintro ⟨hS0u, hwS2⟩ p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    by_cases ha : (a_p p : ZMod p) = 0
    · have hpS0 : p ∣ S₀ := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, ha⟩)
      have hpu : p ∣ u := dvd_trans hpS0 hS0u
      have hu0 : (u : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff u p).mpr hpu
      rw [ha, hu0, mul_zero, zero_mul]
    · have hpS2 : p ∣ S₂ := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, ha⟩)
      have hS2_dvd : (S₂ : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [Int.cast_sub] using sub_eq_zero.mpr hwS2
      have hp_dvd : (p : ℤ) ∣ (w_r h u v : ℤ) - l_crt * (u : ℤ) :=
        dvd_trans (Int.ofNat_dvd.mpr hpS2) hS2_dvd
      have hwp : (w_r h u v : ZMod p) = (l_crt : ZMod p) * (u : ZMod p) := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
        push_cast at h0
        exact sub_eq_zero.mp h0
      rw [← hl p hp ha, hwp]
      ring

/-- CRT existence of `l_crt : ℤ` matching `a_p * l_crt ≡ b_p (mod p)` for all `p ∈ S.primeFactors`
with `a_p ≢ 0 (mod p)`. -/
lemma lemmaP_exists_line_crt {S : ℕ} (a_p b_p : ℕ → ℤ) :
    ∃ l_crt : ℤ, ∀ p ∈ S.primeFactors, (a_p p : ZMod p) ≠ 0 →
      (a_p p : ZMod p) * (l_crt : ZMod p) = (b_p p : ZMod p) := by
  let P := S.primeFactors.filter (fun p => (a_p p : ZMod p) ≠ 0)
  have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∃ l : ℤ, ∀ p ∈ T, (a_p p : ZMod p) ≠ 0 →
        (a_p p : ZMod p) * (l : ZMod p) = (b_p p : ZMod p) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      exact ⟨0, by simp⟩
    | @insert q s hqs ih =>
      intro hprimes
      have hq_prime : q.Prime := hprimes q (Finset.mem_insert_self q s)
      have hs_primes : ∀ p ∈ s, p.Prime := fun p hp => hprimes p (Finset.mem_insert_of_mem hp)
      obtain ⟨l₀, hl₀⟩ := ih hs_primes
      let M : ℕ := ∏ p ∈ s, p
      have hcop_qM : Nat.Coprime q M := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_prime := hs_primes p hp
        exact (Nat.coprime_primes hq_prime hp_prime).mpr (fun h => hqs (h ▸ hp))
      have : Fact q.Prime := ⟨hq_prime⟩
      let target : ZMod q := (b_p q : ZMod q) * (a_p q : ZMod q)⁻¹
      let t : ℤ := (((target - (l₀ : ZMod q)) * (M : ZMod q)⁻¹).val : ℤ)
      refine ⟨l₀ + (M : ℤ) * t, ?_⟩
      intro p hp ha_ne
      rcases Finset.mem_insert.mp hp with rfl | hps
      · have hM_inv : (M : ZMod p) * (M : ZMod p)⁻¹ = 1 :=
          ZMod.coe_mul_inv_eq_one M hcop_qM.symm
        have ht : ((t : ℤ) : ZMod p) = (target - (l₀ : ZMod p)) * (M : ZMod p)⁻¹ := by
          dsimp only [t]
          simp
        have hl_eq : ((l₀ + (M : ℤ) * t : ℤ) : ZMod p) = target := by
          push_cast
          rw [ht]
          calc (l₀ : ZMod p) + (M : ZMod p) * ((target - (l₀ : ZMod p)) * (M : ZMod p)⁻¹)
              = (l₀ : ZMod p) + ((M : ZMod p) * (M : ZMod p)⁻¹) * (target - (l₀ : ZMod p)) := by ring
            _ = target := by rw [hM_inv, one_mul]; ring
        rw [hl_eq]
        dsimp only [target]
        rw [mul_comm (b_p p : ZMod p), ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
      · have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hps
        have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hpM
        push_cast
        rw [hM0, zero_mul, add_zero]
        exact hl₀ p hps ha_ne
  obtain ⟨l, hl⟩ := haux S.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  exact ⟨l, hl⟩

/-- Connection between `basepointSet h` / `w_r` / `k_r` and `ReflectedBasis` in `Lattice.lean`. -/
lemma lemmaP_reflectedBasis_eq {h u v : ℕ} (huv : (u, v) ∈ basepointSet h)
    (B : ReflectedBasis h) (hv0 : B.v₀ = ((u : ℤ), (v : ℤ))) :
    B.wr = (w_r h u v : ℤ) ∧ B.kr = k_r h u v := by
  have hu : 2 ≤ u := huv.1
  have hcop_uv : Nat.Coprime u v := huv.2.2.1
  have : NeZero u := ⟨by omega⟩
  have hdet : (u : ℤ) * B.kr - B.wr * (v : ℤ) = -(h : ℤ) := by
    have h1 := B.Gh_det
    unfold ReflectedBasis.Gh Basis2.det at h1
    rw [hv0] at h1
    exact h1
  have hwr_lo : 0 ≤ B.wr := B.wr_nonneg
  have hwr_hi : B.wr < (u : ℤ) := by
    have := B.wr_lt_x; rw [hv0] at this; exact this
  have hmul : (v : ZMod u) * (B.wr : ZMod u) = (h : ZMod u) := by
    have hdvd : (u : ℤ) ∣ (v : ℤ) * B.wr - (h : ℤ) := ⟨B.kr, by linarith⟩
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hv_inv : (v : ZMod u)⁻¹ * (v : ZMod u) = 1 := by
    rw [mul_comm, ZMod.coe_mul_inv_eq_one v hcop_uv.symm]
  have hwr_mod : (B.wr : ZMod u) = (h : ZMod u) * (v : ZMod u)⁻¹ := by
    calc (B.wr : ZMod u)
        = ((v : ZMod u)⁻¹ * (v : ZMod u)) * (B.wr : ZMod u) := by rw [hv_inv, one_mul]
      _ = ((v : ZMod u) * (B.wr : ZMod u)) * (v : ZMod u)⁻¹ := by ring
      _ = (h : ZMod u) * (v : ZMod u)⁻¹ := by rw [hmul]
  have hwr_eq : B.wr = (w_r h u v : ℤ) := by
    unfold w_r
    rw [← hwr_mod]
    have hnat : B.wr = (B.wr.toNat : ℤ) := (Int.toNat_of_nonneg hwr_lo).symm
    have hlt : B.wr.toNat < u := by omega
    conv_rhs => rw [hnat, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
    exact hnat
  refine ⟨hwr_eq, ?_⟩
  unfold k_r
  rw [← hwr_eq]
  have hu0 : (u : ℤ) ≠ 0 := by omega
  have hnum : (v : ℤ) * B.wr - (h : ℤ) = (u : ℤ) * B.kr := by linarith
  rw [hnum, Int.mul_ediv_cancel_left B.kr hu0]

/-! ## Section 3: Euler Constant Identity `(4.3)` and Lemma M -/

/-- The shift-dependent singular series factor `κ_h = ∏_{p ∣ h} (p - 1) / (p + 1)`. -/
noncomputable def kappaH (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) + 1)

/-- The constant `1 / ζ(2) = 6 / π²`. -/
noncomputable def zeta2Inv : ℝ := 6 / Real.pi ^ 2

/-- The local density constant `𝔠(h, S) = ∏_{p ∣ hS} (1 - 1/p) * ∏_{p ∤ hS} (1 - 1/p²)`. -/
noncomputable def localC (h S : ℕ) : ℝ :=
  (∏ p ∈ (h * S).primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
    (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ (h * S) then 1 - 1 / (p : ℝ) ^ 2 else 1)

lemma zeta2Inv_pos : 0 < zeta2Inv := by
  unfold zeta2Inv
  positivity

lemma zeta2Inv_le_one : zeta2Inv ≤ 1 := by
  unfold zeta2Inv
  have h1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    have hsum := hasSum_zeta_two
    have hle := hsum.summable.le_tsum (1 : ℕ) (fun n _ => by positivity)
    rw [hsum.tsum_eq] at hle
    norm_num at hle
    exact hle
  have hpi2 : (6 : ℝ) ≤ Real.pi ^ 2 := by linarith
  exact (div_le_one (by positivity)).mpr hpi2

lemma kappaH_nonneg (h : ℕ) : 0 ≤ kappaH h := by
  unfold kappaH
  refine Finset.prod_nonneg fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) ≤ (p : ℝ) + 1 := by linarith
  exact div_nonneg h1 h2

lemma kappaH_le_one (h : ℕ) : kappaH h ≤ 1 := by
  unfold kappaH
  refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact div_nonneg (by linarith) (by linarith)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- `φ(n) / n = ∏_{p ∣ n} (1 - 1 / p)` in `ℝ` for `n ≥ 1`. -/
lemma totient_div_self_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ := Nat.totient_eq_mul_prod_factors n
  have hR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg ((↑) : ℚ → ℝ) hQ
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using h
  rw [hR, mul_div_cancel_left₀ _ hn0]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [one_div]

/-- Helper: inverting a `HasProd` in `ℝ` when the limit is nonzero. -/
private lemma hasProd_inv_real {β : Type*} {f : β → ℝ} {a : ℝ}
    (hf : HasProd f a) (ha : a ≠ 0) :
    HasProd (fun b => (f b)⁻¹) a⁻¹ := by
  rw [HasProd, SummationFilter.unconditional] at hf ⊢
  have h := hf.inv₀ ha
  refine h.congr fun s => ?_
  simp [Finset.prod_inv_distrib]

/-- Helper: finite-support `HasProd` for `if p ∈ s then f p else 1`. -/
private lemma hasProd_ite_mem_real {β : Type*} [DecidableEq β] (s : Finset β) (f : β → ℝ) :
    HasProd (fun b => if b ∈ s then f b else 1) (∏ b ∈ s, f b) := by
  rw [HasProd, SummationFilter.unconditional]
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨s, fun t hst => ?_⟩
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext b
  simp only [Finset.mem_filter]
  exact ⟨fun hb => ⟨hst hb, hb⟩, fun h => h.2⟩

/-- Helper: removing a finite set `s` of nonzero factors from a `HasProd` in `ℝ`. -/
private lemma hasProd_ite_compl_real {β : Type*} [DecidableEq β] {f : β → ℝ} {a : ℝ}
    (hf : HasProd f a) (s : Finset β) (hs : ∀ x ∈ s, f x ≠ 0) :
    HasProd (fun b => if b ∈ s then 1 else f b) (a / ∏ x ∈ s, f x) := by
  have hprod_ne : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
  rw [HasProd, SummationFilter.unconditional] at hf ⊢
  have hmul : Tendsto (fun t : Finset β => (∏ x ∈ t, f x) / (∏ x ∈ s, f x)) atTop
      (𝓝 (a / ∏ x ∈ s, f x)) :=
    hf.div_const (∏ x ∈ s, f x)
  refine hmul.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨s, fun t hst => ?_⟩
  have hsplit : (∏ x ∈ t, f x) = (∏ x ∈ s, f x) * (∏ x ∈ t, if x ∈ s then 1 else f x) := by
    rw [← Finset.prod_sdiff hst]
    have hite : (∏ x ∈ t, if x ∈ s then 1 else f x) = ∏ x ∈ t \ s, f x := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext x
      simp
    rw [hite, mul_comm]
  rw [hsplit, mul_div_cancel_left₀ _ hprod_ne]

/-- Euler product for `1 / ζ(2) = 6 / π²` over all primes. -/
lemma hasProd_one_sub_prime_sq_inv :
    HasProd (fun p : ℕ => if p.Prime then 1 - 1 / (p : ℝ) ^ 2 else 1) zeta2Inv := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => (1 : ℝ) / (n : ℝ) ^ 2
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by push_cast; ring }
  have hsum_norm : Summable (fun n : ℕ => ‖f n‖) := by
    have h := hasSum_zeta_two.summable
    refine h.congr fun n => ?_
    change (1 : ℝ) / (n : ℝ) ^ 2 = ‖(1 : ℝ) / (n : ℝ) ^ 2‖
    exact (Real.norm_of_nonneg (by positivity)).symm
  have htsum : (∑' n : ℕ, f n) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have heuler := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) hsum_norm
  rw [htsum] at heuler
  have hpi_ne : (Real.pi ^ 2 / 6 : ℝ) ≠ 0 := by
    have := Real.pi_pos
    positivity
  have hinv := hasProd_inv_real heuler hpi_ne
  have hinv_eq : (Real.pi ^ 2 / 6 : ℝ)⁻¹ = zeta2Inv := by
    unfold zeta2Inv
    field_simp
  rw [hinv_eq] at hinv
  have hfun : (fun p : Nat.Primes => ((1 - f p)⁻¹)⁻¹) =
      (fun p : Nat.Primes => 1 - 1 / ((p : ℕ) : ℝ) ^ 2) := by
    ext p
    simp [f]
  rw [hfun] at hinv
  have hmulInd := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime})
    (f := fun p : ℕ => 1 - 1 / (p : ℝ) ^ 2)).mp hinv
  refine hmulInd.congr_fun ?_
  intro p
  by_cases hp : p.Prime <;> simp [Set.mulIndicator, hp]

/-- Evaluation of the infinite-product tail in `localC h S`. -/
lemma hasProd_localC_tail {m : ℕ} (hm : 1 ≤ m) :
    HasProd (fun p : ℕ => if p.Prime ∧ ¬ p ∣ m then 1 - 1 / (p : ℝ) ^ 2 else 1)
      (zeta2Inv / ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) := by
  have hm0 : m ≠ 0 := by omega
  have hbase := hasProd_one_sub_prime_sq_inv
  have hne : ∀ p ∈ m.primeFactors, (if p.Prime then 1 - 1 / (p : ℝ) ^ 2 else (1 : ℝ)) ≠ 0 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    simp only [hp_prime, ↓reduceIte]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hcompl := hasProd_ite_compl_real hbase m.primeFactors hne
  have hprod_eq : (∏ p ∈ m.primeFactors, if p.Prime then 1 - 1 / (p : ℝ) ^ 2 else (1 : ℝ)) =
      ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [Nat.prime_of_mem_primeFactors hp]
  rw [hprod_eq] at hcompl
  refine hcompl.congr_fun ?_
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ m
    · have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩
      simp [hmem, hp, hpd]
    · have hnotmem : p ∉ m.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
      simp [hnotmem, hp, hpd]
  · have hnotmem : p ∉ m.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
    simp [hnotmem, hp]

/-- Closed form of `localC h S`: `localC h S = zeta2Inv * ∏_{p ∣ hS} p / (p + 1)`. -/
lemma localC_eq_zeta2Inv_mul_prod {h S : ℕ} (hh : 1 ≤ h) (hS : 1 ≤ S) :
    localC h S = zeta2Inv * ∏ p ∈ (h * S).primeFactors, (p : ℝ) / ((p : ℝ) + 1) := by
  have hm : 1 ≤ h * S := Nat.mul_pos (by omega) (by omega)
  unfold localC
  rw [(hasProd_localC_tail hm).tprod_eq]
  have hden_ne : (∏ p ∈ (h * S).primeFactors, (1 - 1 / (p : ℝ) ^ 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  rw [mul_div_assoc', mul_comm _ zeta2Inv, mul_div_assoc]
  congr 1
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hp_pos.ne', h1, h2, h3]
  ring

lemma localC_nonneg {h S : ℕ} (hh : 1 ≤ h) (hS : 1 ≤ S) : 0 ≤ localC h S := by
  rw [localC_eq_zeta2Inv_mul_prod hh hS]
  refine mul_nonneg zeta2Inv_pos.le (Finset.prod_nonneg fun p hp => ?_)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  positivity

lemma localC_le_one {h S : ℕ} (hh : 1 ≤ h) (hS : 1 ≤ S) : localC h S ≤ 1 := by
  rw [localC_eq_zeta2Inv_mul_prod hh hS]
  have hprod_le : (∏ p ∈ (h * S).primeFactors, (p : ℝ) / ((p : ℝ) + 1)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      positivity
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      exact (div_le_one (by linarith)).mpr (by linarith)
  calc zeta2Inv * ∏ p ∈ (h * S).primeFactors, (p : ℝ) / ((p : ℝ) + 1)
      ≤ zeta2Inv * 1 := mul_le_mul_of_nonneg_left hprod_le zeta2Inv_pos.le
    _ = zeta2Inv := mul_one _
    _ ≤ 1 := zeta2Inv_le_one

/-- **Euler Constant Identity `(4.3)`**: for `1 ≤ h`, squarefree `S`, `Nat.Coprime S h`:
`(φ(h) / h) * (localC h S / S) = kappaH h * zeta2Inv * ∏_{p ∣ S} 1 / (p + 1)`. -/
theorem localC_identity {h S : ℕ} (hh : 1 ≤ h) (hS_sqf : Squarefree S) (hcop : Nat.Coprime S h) :
    ((Nat.totient h : ℝ) / (h : ℝ)) * (localC h S / (S : ℝ)) =
      kappaH h * zeta2Inv * ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  rw [totient_div_self_eq_prod_primeFactors hh, localC_eq_zeta2Inv_mul_prod hh hS_pos]
  have hpf_mul : (h * S).primeFactors = h.primeFactors ∪ S.primeFactors :=
    Nat.primeFactors_mul (by omega) hS_sqf.ne_zero
  have hdisj : Disjoint h.primeFactors S.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop.symm
  rw [hpf_mul, Finset.prod_union hdisj]
  have hS_prod : (S : ℝ) = ∏ p ∈ S.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hS_sqf]
  have hprod_h :
      (∏ p ∈ h.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ h.primeFactors, (p : ℝ) / ((p : ℝ) + 1)) = kappaH h := by
    unfold kappaH
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp1]
  have hprod_S :
      (∏ p ∈ S.primeFactors, (p : ℝ) / ((p : ℝ) + 1)) / (S : ℝ) =
        ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
    rw [hS_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hp_pos.ne', hp1]
  calc (∏ p ∈ h.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
        ((zeta2Inv * ((∏ p ∈ h.primeFactors, (p : ℝ) / ((p : ℝ) + 1)) *
          (∏ p ∈ S.primeFactors, (p : ℝ) / ((p : ℝ) + 1)))) / (S : ℝ))
      = ((∏ p ∈ h.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
          (∏ p ∈ h.primeFactors, (p : ℝ) / ((p : ℝ) + 1))) *
        zeta2Inv *
        ((∏ p ∈ S.primeFactors, (p : ℝ) / ((p : ℝ) + 1)) / (S : ℝ)) := by ring
    _ = kappaH h * zeta2Inv * ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
        rw [hprod_h, hprod_S]

/-! ### Lemma M: Unified Mean Value Engine -/

/-- Explicit constant `C_M = 3` for Lemma M. -/
def C_M : ℝ := 3

lemma C_M_pos : 0 < C_M := by norm_num [C_M]

/-- Multiplicative function supported on squarefree numbers with prime values `c p`. -/
def sqfProd (c : ℕ → ℝ) (e : ℕ) : ℝ :=
  if Squarefree e then ∏ p ∈ e.primeFactors, c p else 0

lemma sqfProd_zero (c : ℕ → ℝ) : sqfProd c 0 = 0 := by
  simp [sqfProd]

lemma sqfProd_one (c : ℕ → ℝ) : sqfProd c 1 = 1 := by
  simp [sqfProd]

lemma sqfProd_prime (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : sqfProd c p = c p := by
  simp [sqfProd, hp.squarefree, hp.primeFactors]

lemma sqfProd_mul_coprime (c : ℕ → ℝ) {a b : ℕ} (hab : Nat.Coprime a b) :
    sqfProd c (a * b) = sqfProd c a * sqfProd c b := by
  unfold sqfProd
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · have hab_sqf : Squarefree (a * b) := (Nat.squarefree_mul hab).mpr ⟨ha, hb⟩
    simp only [ha, hb, hab_sqf, ↓reduceIte]
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
  · have hnot : ¬ Squarefree (a * b) := fun h => hb ((Nat.squarefree_mul hab).mp h).2
    simp [ha, hb, hnot]
  · have hnot : ¬ Squarefree (a * b) := fun h => ha ((Nat.squarefree_mul hab).mp h).1
    simp [ha, hb, hnot]
  · have hnot : ¬ Squarefree (a * b) := fun h => ha ((Nat.squarefree_mul hab).mp h).1
    simp [ha, hb, hnot]

/-- Divisor sum identity: `∑_{e ∣ n} sqfProd c e = ∏_{p ∣ n} (1 + c p)` for `n ≥ 1`. -/
lemma sum_divisors_sqfProd (c : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ e ∈ n.divisors, sqfProd c e = ∏ p ∈ n.primeFactors, (1 + c p) := by
  have hn0 : n ≠ 0 := by omega
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors Squarefree]
  have hzero : ∑ e ∈ n.divisors.filter (fun e => ¬ Squarefree e), sqfProd c e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    simp [sqfProd, (Finset.mem_filter.mp he).2]
  rw [hzero, add_zero]
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun e _ => e.primeFactors) ?_ ?_ ?_ ?_
  · intro e he
    have he' := Finset.mem_filter.mp he
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he'.1) hn0
  · intro e₁ h₁ e₂ h₂ hpf
    have hsq1 : Squarefree e₁ := (Finset.mem_filter.mp h₁).2
    have hsq2 : Squarefree e₂ := (Finset.mem_filter.mp h₂).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, hpf]
  · intro s hs
    have hs_sub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs_sub hp)
    let e : ℕ := ∏ p ∈ s, p
    have he_dvd : e ∣ n := by
      calc e ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
        _ ∣ n := Nat.prod_primeFactors_dvd n
    have he_sqf : Squarefree e := by
      have hsq_aux : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → Squarefree (∏ p ∈ t, p) := by
        intro t
        induction t using Finset.induction with
        | empty => intro _; simp
        | @insert q t hqt ih =>
          intro ht
          rw [Finset.prod_insert hqt]
          have hq := ht q (Finset.mem_insert_self q t)
          have hcop : Nat.Coprime q (∏ p ∈ t, p) := by
            apply Nat.Coprime.prod_right
            intro p hp
            exact (Nat.coprime_primes hq (ht p (Finset.mem_insert_of_mem hp))).mpr
              (fun h => hqt (h ▸ hp))
          exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, ih (fun p hp => ht p (Finset.mem_insert_of_mem hp))⟩
      exact hsq_aux s hs_prime
    have he_pf : e.primeFactors = s := by
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpe, _⟩
        obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpe
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs_prime q hqs)).mp hpq
        exact heq ▸ hqs
      · intro hps
        exact ⟨hs_prime p hps, Finset.dvd_prod_of_mem _ hps, he_sqf.ne_zero⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he_dvd, hn0⟩, he_sqf⟩, he_pf⟩
  · intro e he
    simp [sqfProd, (Finset.mem_filter.mp he).2]

/-- Pointwise bound on `|sqfProd c e|` when `|c p| ≤ 1` for `p ∣ m` and `|c p| ≤ 1 / p` for `p ∤ m`. -/
private lemma abs_sqfProd_le_inv_div_gcd {c : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc_dvd : ∀ p, p.Prime → p ∣ m → |c p| ≤ 1)
    (hc_ndvd : ∀ p, p.Prime → ¬ p ∣ m → |c p| ≤ 1 / (p : ℝ))
    {e : ℕ} (he : Squarefree e) :
    |sqfProd c e| ≤ 1 / ((e / Nat.gcd e m : ℕ) : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  let d : ℕ := Nat.gcd e m
  let k : ℕ := e / d
  have hdk : d * k = e := Nat.mul_div_cancel' (Nat.gcd_dvd_left e m)
  have hcop_km : Nat.Coprime k m := Nat.coprime_div_gcd_of_squarefree he hm0
  have hcop_dk : Nat.Coprime d k := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right e m) hcop_km.symm
  have hd_sqf : Squarefree d := he.squarefree_of_dvd (Nat.gcd_dvd_left e m)
  have hk_sqf : Squarefree k := he.squarefree_of_dvd ⟨d, by rw [mul_comm]; exact hdk.symm⟩
  conv_lhs => rw [← hdk]
  rw [sqfProd_mul_coprime c hcop_dk, abs_mul]
  have hd_le : |sqfProd c d| ≤ 1 := by
    simp only [sqfProd, hd_sqf, ↓reduceIte, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp =>
      hc_dvd p (Nat.prime_of_mem_primeFactors hp)
        (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_right e m))
  have hk_le : |sqfProd c k| ≤ 1 / (k : ℝ) := by
    simp only [sqfProd, hk_sqf, ↓reduceIte, Finset.abs_prod]
    have hk_prod : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hk_sqf]
    rw [hk_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hndvd : ¬ p ∣ m := fun hpm =>
      hp_prime.not_dvd_one (hcop_km ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpm)
    simpa [one_div] using hc_ndvd p hp_prime hndvd
  calc |sqfProd c d| * |sqfProd c k|
      ≤ 1 * (1 / (k : ℝ)) := mul_le_mul hd_le hk_le (abs_nonneg _) zero_le_one
    _ = 1 / (k : ℝ) := one_mul _

/-- Finite sum bound: `∑_{e = 1}^T |sqfProd c e| ≤ τ(m) * (1 + log T)`. -/
private lemma sum_abs_sqfProd_le {c : ℕ → ℝ} {m T : ℕ} (hm : 1 ≤ m) (hT : 1 ≤ T)
    (hc_dvd : ∀ p, p.Prime → p ∣ m → |c p| ≤ 1)
    (hc_ndvd : ∀ p, p.Prime → ¬ p ∣ m → |c p| ≤ 1 / (p : ℝ)) :
    ∑ e ∈ Finset.Icc 1 T, |sqfProd c e| ≤ (m.divisors.card : ℝ) * (1 + Real.log (T : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  let S_sqf := (Finset.Icc 1 T).filter Squarefree
  have hfilt : ∑ e ∈ Finset.Icc 1 T, |sqfProd c e| = ∑ e ∈ S_sqf, |sqfProd c e| := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) Squarefree]
    have h0 : ∑ e ∈ (Finset.Icc 1 T).filter (fun e => ¬ Squarefree e), |sqfProd c e| = 0 :=
      Finset.sum_eq_zero fun e he => by simp [sqfProd, (Finset.mem_filter.mp he).2]
    rw [h0, add_zero]
  rw [hfilt]
  have hmaps : ∀ e ∈ S_sqf, Nat.gcd e m ∈ m.divisors := fun e _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e m, hm0⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S_sqf) (t := m.divisors) (g := fun e => Nat.gcd e m) hmaps]
  calc ∑ d ∈ m.divisors, ∑ e ∈ S_sqf.filter (fun e => Nat.gcd e m = d), |sqfProd c e|
      ≤ ∑ d ∈ m.divisors, (1 + Real.log (T : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        let F := S_sqf.filter (fun e => Nat.gcd e m = d)
        have hstep1 : ∑ e ∈ F, |sqfProd c e| ≤ ∑ e ∈ F, (1 : ℝ) / ((e / d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun e he => ?_
          have he_sqf : Squarefree e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          have hgcd : Nat.gcd e m = d := (Finset.mem_filter.mp he).2
          rw [← hgcd]
          exact abs_sqfProd_le_inv_div_gcd hm hc_dvd hc_ndvd he_sqf
        have hinj : Set.InjOn (fun e => e / d) (F : Set ℕ) := by
          intro e₁ h₁ e₂ h₂ heq
          dsimp only at heq
          have hd1 : d ∣ e₁ := (Finset.mem_filter.mp h₁).2 ▸ Nat.gcd_dvd_left e₁ m
          have hd2 : d ∣ e₂ := (Finset.mem_filter.mp h₂).2 ▸ Nat.gcd_dvd_left e₂ m
          calc e₁ = d * (e₁ / d) := (Nat.mul_div_cancel' hd1).symm
            _ = d * (e₂ / d) := by rw [heq]
            _ = e₂ := Nat.mul_div_cancel' hd2
        have hsub : F.image (fun e => e / d) ⊆ Finset.Icc 1 T := by
          intro k hk
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
          have he_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
          have hde : d ∣ e := (Finset.mem_filter.mp he).2 ▸ Nat.gcd_dvd_left e m
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hde) hd_pos,
            (Nat.div_le_self e d).trans he_icc.2⟩
        calc ∑ e ∈ F, |sqfProd c e|
            ≤ ∑ e ∈ F, (1 : ℝ) / ((e / d : ℕ) : ℝ) := hstep1
          _ = ∑ k ∈ F.image (fun e => e / d), (1 : ℝ) / (k : ℝ) :=
              (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
                (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ 1 + Real.log (T : ℝ) := sum_inv_Icc_le_one_add_log hT
    _ = (m.divisors.card : ℝ) * (1 + Real.log (T : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Telescoping bound: `∑_{k = K}^{N} 1 / k² ≤ 2 / K` for `1 ≤ K`. -/
private lemma sum_inv_sq_Icc_le {K N : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc K N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (K : ℝ) := by
  by_cases hKN : K ≤ N
  · have hstep : ∀ k ∈ Finset.Icc K N,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (k : ℝ) - 2 / ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans hK (Finset.mem_Icc.mp hk).1
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    have htele : ∀ n : ℕ, K ≤ n →
        ∑ k ∈ Finset.Icc K n, (2 / (k : ℝ) - 2 / ((k + 1 : ℕ) : ℝ)) =
          2 / (K : ℝ) - 2 / ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc : Finset.Icc K (m + 1) = insert (m + 1) (Finset.Icc K m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc K m := by simp
        rw [hIcc, Finset.sum_insert hnot, ih]
        ring
    calc ∑ k ∈ Finset.Icc K N, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc K N, (2 / (k : ℝ) - 2 / ((k + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hstep
      _ = 2 / (K : ℝ) - 2 / ((N + 1 : ℕ) : ℝ) := htele N hKN
      _ ≤ 2 / (K : ℝ) := by
          have : 0 ≤ 2 / ((N + 1 : ℕ) : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc K N = ∅ := Finset.Icc_eq_empty hKN
    rw [hemp, Finset.sum_empty]
    positivity

/-- Tail sum bound for finite sets above `T`:
for any finset `s` disjoint from `Icc 0 T`, `∑_{e ∈ s} |sqfProd c e| / e ≤ 2 * τ(m) / T`. -/
private lemma sum_tail_abs_sqfProd_div_le {c : ℕ → ℝ} {m T : ℕ} (hm : 1 ≤ m) (hT : 1 ≤ T)
    (hc_dvd : ∀ p, p.Prime → p ∣ m → |c p| ≤ 1)
    (hc_ndvd : ∀ p, p.Prime → ¬ p ∣ m → |c p| ≤ 1 / (p : ℝ))
    (s : Finset ℕ) (hs : ∀ e ∈ s, T < e) :
    ∑ e ∈ s, |sqfProd c e| / (e : ℝ) ≤ 2 * (m.divisors.card : ℝ) / (T : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  let S_sqf := s.filter Squarefree
  have hfilt : ∑ e ∈ s, |sqfProd c e| / (e : ℝ) = ∑ e ∈ S_sqf, |sqfProd c e| / (e : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not s Squarefree]
    have h0 : ∑ e ∈ s.filter (fun e => ¬ Squarefree e), |sqfProd c e| / (e : ℝ) = 0 :=
      Finset.sum_eq_zero fun e he => by simp [sqfProd, (Finset.mem_filter.mp he).2]
    rw [h0, add_zero]
  rw [hfilt]
  have hmaps : ∀ e ∈ S_sqf, Nat.gcd e m ∈ m.divisors := fun e _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right e m, hm0⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S_sqf) (t := m.divisors) (g := fun e => Nat.gcd e m) hmaps]
  let N_max : ℕ := s.sup id + 1
  calc ∑ d ∈ m.divisors, ∑ e ∈ S_sqf.filter (fun e => Nat.gcd e m = d), |sqfProd c e| / (e : ℝ)
      ≤ ∑ d ∈ m.divisors, (2 : ℝ) / (T : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        let K : ℕ := T / d + 1
        have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
        have hdK_gt : T < d * K := by
          dsimp only [K]
          have hmod := Nat.div_add_mod T d
          have hlt := Nat.mod_lt T hd_pos
          nlinarith
        let F := S_sqf.filter (fun e => Nat.gcd e m = d)
        have hstep1 : ∑ e ∈ F, |sqfProd c e| / (e : ℝ) ≤
            (1 / (d : ℝ)) * ∑ e ∈ F, (1 : ℝ) / ((e / d : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e he => ?_
          have he_sqf : Squarefree e := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
          have hgcd : Nat.gcd e m = d := (Finset.mem_filter.mp he).2
          have hde : d ∣ e := hgcd ▸ Nat.gcd_dvd_left e m
          have he_eq : (e : ℝ) = (d : ℝ) * ((e / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hde).symm
          have hle := abs_sqfProd_le_inv_div_gcd hm hc_dvd hc_ndvd he_sqf
          rw [hgcd] at hle
          have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by
            have := hs e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1; omega)
          calc |sqfProd c e| / (e : ℝ)
              ≤ (1 / ((e / d : ℕ) : ℝ)) / (e : ℝ) := div_le_div_of_nonneg_right hle he_pos.le
            _ = 1 / (d : ℝ) * (1 / ((e / d : ℕ) : ℝ) ^ 2) := by
                rw [he_eq]; ring
        have hinj : Set.InjOn (fun e => e / d) (F : Set ℕ) := by
          intro e₁ h₁ e₂ h₂ heq
          dsimp only at heq
          have hd1 : d ∣ e₁ := (Finset.mem_filter.mp h₁).2 ▸ Nat.gcd_dvd_left e₁ m
          have hd2 : d ∣ e₂ := (Finset.mem_filter.mp h₂).2 ▸ Nat.gcd_dvd_left e₂ m
          calc e₁ = d * (e₁ / d) := (Nat.mul_div_cancel' hd1).symm
            _ = d * (e₂ / d) := by rw [heq]
            _ = e₂ := Nat.mul_div_cancel' hd2
        have hsub : F.image (fun e => e / d) ⊆ Finset.Icc K N_max := by
          intro k hk
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
          have hes : e ∈ s := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
          have hde : d ∣ e := (Finset.mem_filter.mp he).2 ▸ Nat.gcd_dvd_left e m
          have he_gt : T < e := hs e hes
          have hke_lo : K ≤ e / d := by
            have hmul : d * (e / d) = e := Nat.mul_div_cancel' hde
            have : T / d < e / d := by
              by_contra hle
              push Not at hle
              have h1 : d * (e / d) ≤ d * (T / d) := Nat.mul_le_mul_left d hle
              have h2 : d * (T / d) ≤ T := Nat.mul_div_le T d
              omega
            omega
          have hke_hi : e / d ≤ N_max := by
            have hle_sup : e ≤ s.sup id := Finset.le_sup (f := id) hes
            exact (Nat.div_le_self e d).trans (hle_sup.trans (Nat.le_succ _))
          exact Finset.mem_Icc.mpr ⟨hke_lo, hke_hi⟩
        calc ∑ e ∈ F, |sqfProd c e| / (e : ℝ)
            ≤ (1 / (d : ℝ)) * ∑ e ∈ F, (1 : ℝ) / ((e / d : ℕ) : ℝ) ^ 2 := hstep1
          _ = (1 / (d : ℝ)) * ∑ k ∈ F.image (fun e => e / d), (1 : ℝ) / (k : ℝ) ^ 2 := by
              congr 1
              exact (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)
                (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ (1 / (d : ℝ)) * ∑ k ∈ Finset.Icc K N_max, (1 : ℝ) / (k : ℝ) ^ 2 := by
              gcongr
          _ ≤ (1 / (d : ℝ)) * (2 / (K : ℝ)) := by
              gcongr
              exact sum_inv_sq_Icc_le hK1
          _ = 2 / ((d : ℝ) * (K : ℝ)) := by ring
          _ ≤ 2 / (T : ℝ) := by
              have hdKR : (T : ℝ) < (d : ℝ) * (K : ℝ) := by exact_mod_cast hdK_gt
              have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
              exact div_le_div_of_nonneg_left (by norm_num) hTR hdKR.le
    _ = 2 * (m.divisors.card : ℝ) / (T : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Summability of `|sqfProd c e| / lcm(e, T₀)` and `|sqfProd c e * gcd(e, T₀) / e|`. -/
private lemma summable_norm_sqfProd_div_lcm {c : ℕ → ℝ} {m T₀ : ℕ} (hm : 1 ≤ m) (hT₀ : 1 ≤ T₀)
    (hc_dvd : ∀ p, p.Prime → p ∣ m → |c p| ≤ 1)
    (hc_ndvd : ∀ p, p.Prime → ¬ p ∣ m → |c p| ≤ 1 / (p : ℝ)) :
    Summable (fun e : ℕ => ‖sqfProd c e / (Nat.lcm e T₀ : ℝ)‖) := by
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := 2 * (m.divisors.card : ℝ) + 1) ?_
  intro u
  have hbound : ∑ e ∈ u, ‖sqfProd c e / (Nat.lcm e T₀ : ℝ)‖ ≤
      (if 1 ∈ u then |sqfProd c 1| else 0) +
        ∑ e ∈ u.filter (1 < ·), |sqfProd c e| / (e : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not u (1 < ·)]
    have h1 : ∑ e ∈ u.filter (fun e => ¬ 1 < e), ‖sqfProd c e / (Nat.lcm e T₀ : ℝ)‖ ≤
        if 1 ∈ u then |sqfProd c 1| else 0 := by
      have hsub : u.filter (fun e => ¬ 1 < e) ⊆ {0, 1} := by
        intro e he
        have := (Finset.mem_filter.mp he).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc ∑ e ∈ u.filter (fun e => ¬ 1 < e), ‖sqfProd c e / (Nat.lcm e T₀ : ℝ)‖
          ≤ ∑ e ∈ ({0, 1} : Finset ℕ).filter (· ∈ u), ‖sqfProd c e / (Nat.lcm e T₀ : ℝ)‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
            intro e he
            exact Finset.mem_filter.mpr ⟨hsub he, (Finset.mem_filter.mp he).1⟩
        _ ≤ if 1 ∈ u then |sqfProd c 1| else 0 := by
            have h0 : ‖sqfProd c 0 / (Nat.lcm 0 T₀ : ℝ)‖ = 0 := by simp [sqfProd_zero]
            have h1val : ‖sqfProd c 1 / (Nat.lcm 1 T₀ : ℝ)‖ ≤ |sqfProd c 1| := by
              rw [Real.norm_eq_abs, abs_div, Nat.lcm_one_left, Nat.abs_cast]
              have hT0R : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
              exact div_le_self (abs_nonneg _) hT0R
            by_cases h1u : 1 ∈ u <;> by_cases h0u : 0 ∈ u
            · have : ({0, 1} : Finset ℕ).filter (· ∈ u) = {0, 1} := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  and_iff_left_iff_imp]
                rintro (rfl | rfl) <;> assumption
              rw [this, Finset.sum_pair (by norm_num), h0, zero_add]
              simpa [h1u] using h1val
            · have : ({0, 1} : Finset ℕ).filter (· ∈ u) = {1} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hx⟩; exact absurd hx h0u; rfl
                · rintro rfl; exact ⟨Or.inr rfl, h1u⟩
              rw [this, Finset.sum_singleton]
              simpa [h1u] using h1val
            · have : ({0, 1} : Finset ℕ).filter (· ∈ u) = {0} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx h1u
                · rintro rfl; exact ⟨Or.inl rfl, h0u⟩
              rw [this, Finset.sum_singleton, h0]
              simp [h1u]
            · have : ({0, 1} : Finset ℕ).filter (· ∈ u) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl); exact h0u; exact h1u
              rw [this, Finset.sum_empty]
              simp [h1u]
    have h2 : ∑ e ∈ u.filter (1 < ·), ‖sqfProd c e / (Nat.lcm e T₀ : ℝ)‖ ≤
        ∑ e ∈ u.filter (1 < ·), |sqfProd c e| / (e : ℝ) := by
      refine Finset.sum_le_sum fun e he => ?_
      have he1 : 1 < e := (Finset.mem_filter.mp he).2
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      have hlcm_ge : (e : ℝ) ≤ (Nat.lcm e T₀ : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left e T₀)
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.mpr (by omega)) hlcm_ge
    linarith
  have htail := sum_tail_abs_sqfProd_div_le (T := 1) hm le_rfl hc_dvd hc_ndvd
    (u.filter (1 < ·)) (fun e he => (Finset.mem_filter.mp he).2)
  have h1le : (if 1 ∈ u then |sqfProd c 1| else 0) ≤ 1 := by
    split_ifs <;> simp [sqfProd_one]
  simp only [Nat.cast_one, div_one] at htail
  linarith

/-- Count of multiples of `q ≥ 1` in `Finset.Icc U₁ U₂` is within `1` of `(U₂ - U₁ + 1) / q`. -/
private lemma card_Icc_dvd_approx {U₁ U₂ q : ℕ} (hU1 : 1 ≤ U₁) (hU12 : U₁ ≤ U₂) (hq : 1 ≤ q) :
    |(((Finset.Icc U₁ U₂).filter (q ∣ ·)).card : ℝ) - ((U₂ : ℝ) - (U₁ : ℝ) + 1) / (q : ℝ)| ≤ 1 := by
  have hq_pos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hcard : ((Finset.Icc U₁ U₂).filter (q ∣ ·)).card = U₂ / q - (U₁ - 1) / q := by
    have hbij : ((Finset.Icc U₁ U₂).filter (q ∣ ·)).card =
        (Finset.Icc ((U₁ - 1) / q + 1) (U₂ / q)).card := by
      refine Finset.card_bij (fun u _ => u / q) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huI, hqu⟩
        rcases Finset.mem_Icc.mp huI with ⟨h1, h2⟩
        refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right h2⟩
        have hmul : q * (u / q) = u := Nat.mul_div_cancel' hqu
        have hle : q * ((U₁ - 1) / q) ≤ U₁ - 1 := Nat.mul_div_le (U₁ - 1) q
        have hlt : (U₁ - 1) / q < u / q := by
          by_contra h
          push Not at h
          have : q * (u / q) ≤ q * ((U₁ - 1) / q) := Nat.mul_le_mul_left q h
          omega
        omega
      · intro u₁ h₁ u₂ h₂ heq
        have hd1 : q ∣ u₁ := (Finset.mem_filter.mp h₁).2
        have hd2 : q ∣ u₂ := (Finset.mem_filter.mp h₂).2
        calc u₁ = q * (u₁ / q) := (Nat.mul_div_cancel' hd1).symm
          _ = q * (u₂ / q) := by rw [heq]
          _ = u₂ := Nat.mul_div_cancel' hd2
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        refine ⟨q * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right q k⟩,
          Nat.mul_div_cancel_left k hq_pos⟩
        · have hdiv := Nat.div_add_mod (U₁ - 1) q
          have hmod := Nat.mod_lt (U₁ - 1) hq_pos
          have hmul : q * ((U₁ - 1) / q) + q ≤ q * k := by
            have := Nat.mul_le_mul_left q hk1
            rw [Nat.mul_add, Nat.mul_one] at this
            exact this
          omega
        · calc q * k ≤ q * (U₂ / q) := Nat.mul_le_mul_left q hk2
            _ ≤ U₂ := Nat.mul_div_le U₂ q
    rw [hbij, Nat.card_Icc]
    have hle : (U₁ - 1) / q ≤ U₂ / q := Nat.div_le_div_right (by omega)
    omega
  rw [hcard]
  have hle_div : (U₁ - 1) / q ≤ U₂ / q := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle_div]
  have hdiv2 : (U₂ : ℝ) = (q : ℝ) * ((U₂ / q : ℕ) : ℝ) + ((U₂ % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod U₂ q).symm
  have hdiv1 : ((U₁ - 1 : ℕ) : ℝ) = (q : ℝ) * (((U₁ - 1) / q : ℕ) : ℝ) + (((U₁ - 1) % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (U₁ - 1) q).symm
  have hU1_sub : ((U₁ - 1 : ℕ) : ℝ) = (U₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hU1, Nat.cast_one]
  have hdiff : ((U₂ / q : ℕ) : ℝ) - (((U₁ - 1) / q : ℕ) : ℝ) - ((U₂ : ℝ) - (U₁ : ℝ) + 1) / (q : ℝ) =
      ((((U₁ - 1) % q : ℕ) : ℝ) - ((U₂ % q : ℕ) : ℝ)) / (q : ℝ) := by
    field_simp [hqR.ne']
    linarith
  rw [hdiff, abs_div, abs_of_pos hqR, div_le_one hqR]
  have hm1_nn : (0 : ℝ) ≤ (((U₁ - 1) % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm2_nn : (0 : ℝ) ≤ ((U₂ % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm1_lt : (((U₁ - 1) % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt (U₁ - 1) hq_pos
  have hm2_lt : ((U₂ % q : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast Nat.mod_lt U₂ hq_pos
  rw [abs_le]
  constructor <;> linarith

/-- **Unified Lemma M Engine**: for `T ≥ 1`, `1 ≤ U₁ ≤ U₂ ≤ T`, `1 ≤ m`, `1 ≤ T₀`, and
`c : ℕ → ℝ` with `|c p| ≤ 1` (`p ∣ m`) and `|c p| ≤ 1/p` (`p ∤ m`):
`|(∑_{u ∈ Icc U₁ U₂, T₀ ∣ u} ∏_{p ∣ u} (1 + c p)) - (U₂ - U₁ + 1) * (∑'_e sqfProd c e / lcm(e, T₀))|
  ≤ C_M * τ(m) * (1 + log T)`. -/
private lemma lemmaM_general {c : ℕ → ℝ} {m T₀ T U₁ U₂ : ℕ}
    (hm : 1 ≤ m) (hT₀ : 1 ≤ T₀) (hU1 : 1 ≤ U₁) (hU12 : U₁ ≤ U₂) (hU2T : U₂ ≤ T)
    (hc_dvd : ∀ p, p.Prime → p ∣ m → |c p| ≤ 1)
    (hc_ndvd : ∀ p, p.Prime → ¬ p ∣ m → |c p| ≤ 1 / (p : ℝ)) :
    |(∑ u ∈ (Finset.Icc U₁ U₂).filter (T₀ ∣ ·), ∏ p ∈ u.primeFactors, (1 + c p)) -
      ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑' e : ℕ, sqfProd c e / (Nat.lcm e T₀ : ℝ))| ≤
    C_M * ((m.divisors.card : ℝ) * (1 + Real.log (T : ℝ))) := by
  have hT : 1 ≤ T := le_trans (le_trans hU1 hU12) hU2T
  -- Step 1: Expand each summand as `∑_{e ∣ u} sqfProd c e` and swap sums.
  have hswap :
      (∑ u ∈ (Finset.Icc U₁ U₂).filter (T₀ ∣ ·), ∏ p ∈ u.primeFactors, (1 + c p)) =
      ∑ e ∈ Finset.Icc 1 T, sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ) := by
    have hexpand : ∀ u ∈ (Finset.Icc U₁ U₂).filter (T₀ ∣ ·),
        (∏ p ∈ u.primeFactors, (1 + c p)) = ∑ e ∈ Finset.Icc 1 T, if e ∣ u then sqfProd c e else 0 := by
      intro u hu
      have huI := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      rw [← sum_divisors_sqfProd c (le_trans hU1 huI.1), ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨heu, hu0⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos heu (by omega)
        have heT : e ≤ T := (Nat.le_of_dvd (by omega) heu).trans (huI.2.trans hU2T)
        exact ⟨⟨he1, heT⟩, heu⟩
      · rintro ⟨⟨_, _⟩, heu⟩
        exact ⟨heu, by omega⟩
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfilt : ((Finset.Icc U₁ U₂).filter (T₀ ∣ ·)).filter (e ∣ ·) =
        (Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·) := by
      ext u
      simp only [Finset.mem_filter, Nat.lcm_dvd_iff]
      tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hswap]
  -- Step 2: Split the `tsum` into `Icc 1 T` and the tail `e > T`.
  have hsumm : Summable (fun e : ℕ => sqfProd c e / (Nat.lcm e T₀ : ℝ)) :=
    (summable_norm_sqfProd_div_lcm hm hT₀ hc_dvd hc_ndvd).of_norm
  have htsum_split :
      (∑' e : ℕ, sqfProd c e / (Nat.lcm e T₀ : ℝ)) =
      (∑ e ∈ Finset.Icc 1 T, sqfProd c e / (Nat.lcm e T₀ : ℝ)) +
      (∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0) := by
    have hsplit_s := (hsumm.sum_add_tsum_compl (s := Finset.Icc 0 T)).symm
    rw [hsplit_s]
    congr 1
    · have h0 : sqfProd c 0 / (Nat.lcm 0 T₀ : ℝ) = 0 := by simp [sqfProd_zero]
      have hIcc : Finset.Icc 0 T = insert 0 (Finset.Icc 1 T) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), h0, zero_add]
    · rw [← tsum_subtype_eq_of_support_subset (s := ((Finset.Icc 0 T : Finset ℕ) : Set ℕ)ᶜ)
        (f := fun e => if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0)]
      · refine tsum_congr fun ⟨e, he⟩ => ?_
        have hgt : T < e := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, zero_le, true_and,
            not_le] at he
          exact he
        simp [hgt]
      · intro e he
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at he
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and, not_le]
        intro _; exact he.1
  -- Step 3: Bound the main-range rounding error (`≤ τ(m) * (1 + log T)`).
  have hmain_err :
      |(∑ e ∈ Finset.Icc 1 T, sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ)) -
        ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑ e ∈ Finset.Icc 1 T, sqfProd c e / (Nat.lcm e T₀ : ℝ))| ≤
      (m.divisors.card : ℝ) * (1 + Real.log (T : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ e ∈ Finset.Icc 1 T, (sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ) -
            ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (sqfProd c e / (Nat.lcm e T₀ : ℝ)))|
        ≤ ∑ e ∈ Finset.Icc 1 T, |sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ) -
            ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (sqfProd c e / (Nat.lcm e T₀ : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.Icc 1 T, |sqfProd c e| := by
          refine Finset.sum_le_sum fun e he => ?_
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
          have hfactor : sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ) -
              ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (sqfProd c e / (Nat.lcm e T₀ : ℝ)) =
              sqfProd c e * ((((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ) -
                ((U₂ : ℝ) - (U₁ : ℝ) + 1) / (Nat.lcm e T₀ : ℝ)) := by ring
          rw [hfactor, abs_mul]
          have hlcm1 : 1 ≤ Nat.lcm e T₀ := Nat.lcm_pos (by omega) (by omega)
          have hcard := card_Icc_dvd_approx hU1 hU12 hlcm1
          calc |sqfProd c e| * |(((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ) -
                  ((U₂ : ℝ) - (U₁ : ℝ) + 1) / (Nat.lcm e T₀ : ℝ)|
              ≤ |sqfProd c e| * 1 := mul_le_mul_of_nonneg_left hcard (abs_nonneg _)
            _ = |sqfProd c e| := mul_one _
      _ ≤ (m.divisors.card : ℝ) * (1 + Real.log (T : ℝ)) :=
          sum_abs_sqfProd_le hm hT hc_dvd hc_ndvd
  -- Step 4: Bound the tail `tsum` (`≤ 2 * τ(m) / T`).
  have htail_summ : Summable (fun e : ℕ => if T < e then |sqfProd c e / (Nat.lcm e T₀ : ℝ)| else 0) := by
    refine Summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity) (fun e => ?_)
      (summable_norm_sqfProd_div_lcm hm hT₀ hc_dvd hc_ndvd)
    split_ifs
    · rw [Real.norm_eq_abs]
    · exact norm_nonneg _
  have htail_le :
      |∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0| ≤
        2 * (m.divisors.card : ℝ) / (T : ℝ) := by
    have habs_le : |∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0| ≤
        ∑' e : ℕ, if T < e then |sqfProd c e / (Nat.lcm e T₀ : ℝ)| else 0 := by
      have h1 : Summable (fun e : ℕ => ‖if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0‖) := by
        refine htail_summ.congr fun e => ?_
        split_ifs <;> simp [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      have h2 := norm_tsum_le_tsum_norm h1
      rw [Real.norm_eq_abs] at h2
      refine h2.trans_eq (tsum_congr fun e => ?_)
      split_ifs <;> simp [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine habs_le.trans ?_
    refine Real.tsum_le_of_sum_le (fun e => by split_ifs <;> positivity) fun s => ?_
    have hfilt_s :
        ∑ e ∈ s, (if T < e then |sqfProd c e / (Nat.lcm e T₀ : ℝ)| else 0) ≤
          ∑ e ∈ s.filter (T < ·), |sqfProd c e| / (e : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun e he => ?_
      have heT : T < e := (Finset.mem_filter.mp he).2
      rw [abs_div, Nat.abs_cast]
      have hlcm_ge : (e : ℝ) ≤ (Nat.lcm e T₀ : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left e T₀)
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.mpr (by omega)) hlcm_ge
    exact hfilt_s.trans (sum_tail_abs_sqfProd_div_le hm hT hc_dvd hc_ndvd
      (s.filter (T < ·)) (fun e he => (Finset.mem_filter.mp he).2))
  -- Step 5: Combine main rounding error and tail error.
  have hlen_nn : 0 ≤ (U₂ : ℝ) - (U₁ : ℝ) + 1 := by
    have : (U₁ : ℝ) ≤ (U₂ : ℝ) := by exact_mod_cast hU12
    linarith
  have hlen_le_T : (U₂ : ℝ) - (U₁ : ℝ) + 1 ≤ (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast hU1
    have h2 : (U₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hU2T
    linarith
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_contrib :
      |((U₂ : ℝ) - (U₁ : ℝ) + 1) *
        (∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0)| ≤
      2 * (m.divisors.card : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlen_nn]
    calc ((U₂ : ℝ) - (U₁ : ℝ) + 1) *
          |∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0|
        ≤ (T : ℝ) * (2 * (m.divisors.card : ℝ) / (T : ℝ)) :=
          mul_le_mul hlen_le_T htail_le (abs_nonneg _) hTR.le
      _ = 2 * (m.divisors.card : ℝ) := by field_simp [hTR.ne']
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  have h2m : 2 * (m.divisors.card : ℝ) ≤ 2 * ((m.divisors.card : ℝ) * (1 + Real.log (T : ℝ))) := by
    have hnn : 0 ≤ (m.divisors.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [htsum_split, mul_add]
  have htri :
      |(∑ e ∈ Finset.Icc 1 T, sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ)) -
        (((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑ e ∈ Finset.Icc 1 T, sqfProd c e / (Nat.lcm e T₀ : ℝ)) +
          ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0))| ≤
      |(∑ e ∈ Finset.Icc 1 T, sqfProd c e * (((Finset.Icc U₁ U₂).filter (Nat.lcm e T₀ ∣ ·)).card : ℝ)) -
        ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑ e ∈ Finset.Icc 1 T, sqfProd c e / (Nat.lcm e T₀ : ℝ))| +
      |((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑' e : ℕ, if T < e then sqfProd c e / (Nat.lcm e T₀ : ℝ) else 0)| := by
    have hrew : ∀ x y z : ℝ, x - (y + z) = (x - y) + (-z) := fun _ _ _ => by ring
    rw [hrew]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  rw [C_M]
  linarith

/-- Euler product evaluation of `∑'_e sqfProd c e / lcm(e, T₀)`. -/
private lemma tsum_sqfProd_div_lcm_eq_euler {c : ℕ → ℝ} {m T₀ : ℕ} (hm : 1 ≤ m) (hT₀ : 1 ≤ T₀)
    (hc_dvd : ∀ p, p.Prime → p ∣ m → |c p| ≤ 1)
    (hc_ndvd : ∀ p, p.Prime → ¬ p ∣ m → |c p| ≤ 1 / (p : ℝ)) :
    HasProd (fun p : ℕ => if p.Prime then 1 + c p * (Nat.gcd p T₀ : ℝ) / (p : ℝ) else 1)
      ((T₀ : ℝ) * ∑' e : ℕ, sqfProd c e / (Nat.lcm e T₀ : ℝ)) := by
  let g : ℕ → ℝ := fun e => if e = 0 then 0 else sqfProd c e * (Nat.gcd e T₀ : ℝ) / (e : ℝ)
  have hg_eq : ∀ e : ℕ, g e = (T₀ : ℝ) * (sqfProd c e / (Nat.lcm e T₀ : ℝ)) := by
    intro e
    by_cases he : e = 0
    · subst he; simp [g, sqfProd_zero]
    · dsimp only [g]
      simp only [he, ↓reduceIte]
      have hlcm : (Nat.gcd e T₀ : ℝ) * (Nat.lcm e T₀ : ℝ) = (e : ℝ) * (T₀ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm e T₀
      have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he
      have hlcmR : (Nat.lcm e T₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_pos (by omega) (by omega)).ne'
      field_simp [heR, hlcmR]
      linear_combination sqfProd c e * hlcm
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 1 := by simp [g, sqfProd_one]
  have hg_mul : ∀ {a b : ℕ}, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp [g]
    by_cases hb : b = 0
    · subst hb; simp [g]
    have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    dsimp only [g]
    have hgcd_mul : Nat.gcd (a * b) T₀ = Nat.gcd a T₀ * Nat.gcd b T₀ := by
      rw [Nat.gcd_comm (a * b) T₀, Nat.Coprime.gcd_mul T₀ hab, Nat.gcd_comm T₀ a, Nat.gcd_comm T₀ b]
    simp only [ha, hb, hab0, ↓reduceIte, sqfProd_mul_coprime c hab, hgcd_mul]
    push_cast
    ring
  have hg_summ : Summable (fun e : ℕ => ‖g e‖) := by
    have h := (summable_norm_sqfProd_div_lcm hm hT₀ hc_dvd hc_ndvd).mul_left (T₀ : ℝ)
    refine h.congr fun e => ?_
    rw [hg_eq, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg T₀)]
  have heuler := EulerProduct.eulerProduct_hasProd_mulIndicator hg1 hg_mul hg_summ hg0
  have htsum : (∑' e : ℕ, g e) = (T₀ : ℝ) * ∑' e : ℕ, sqfProd c e / (Nat.lcm e T₀ : ℝ) := by
    simp_rw [hg_eq, tsum_mul_left]
  rw [htsum] at heuler
  refine heuler.congr_fun ?_
  intro p
  by_cases hp : p.Prime
  · simp only [Set.mulIndicator, Set.mem_ofPred_eq, hp, ↓reduceIte]
    have htsum_p : (∑' k : ℕ, g (p ^ k)) = g (p ^ 0) + g (p ^ 1) := by
      rw [tsum_eq_sum (s := {0, 1})]
      · rw [Finset.sum_pair (by norm_num)]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk2 : 2 ≤ k := by omega
        have hnot_sqf : ¬ Squarefree (p ^ k) := by
          intro hsq
          have hdvd : p * p ∣ p ^ k := by
            rw [← sq]
            exact pow_dvd_pow p hk2
          exact hp.not_isUnit (hsq p hdvd)
        dsimp only [g]
        split_ifs
        · rfl
        · simp [sqfProd, hnot_sqf]
    rw [htsum_p, pow_zero, pow_one, hg1]
    dsimp only [g]
    simp [hp.ne_zero, sqfProd_prime c hp]
  · simp [Set.mulIndicator, hp]

/-- **Lemma M (First Average)**: for `T ≥ 2`, `1 ≤ U₁ ≤ U₂ ≤ T`, squarefree `S = S₀ * S₂`
(`Nat.Coprime S₀ S₂`, `Nat.Coprime S h`), `1 ≤ h`:
`|∑_{u ∈ Icc U₁ U₂, S₀ ∣ u, (u, hS₂)=1} φ(u)/u - ((U₂ - U₁ + 1)/S₀) * localC h S|
  ≤ C_M * τ(h) * τ(S) * (1 + log T)`. -/
theorem lemmaM_avg_one {h S S₀ S₂ T U₁ U₂ : ℕ}
    (hh : 1 ≤ h) (hS_sqf : Squarefree S) (hS_eq : S = S₀ * S₂)
    (hS02 : Nat.Coprime S₀ S₂) (hcop_Sh : Nat.Coprime S h)
    (_hT : 2 ≤ T) (hU1 : 1 ≤ U₁) (hU12 : U₁ ≤ U₂) (hU2T : U₂ ≤ T) :
    |(∑ u ∈ (Finset.Icc U₁ U₂).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂)),
        (Nat.totient u : ℝ) / (u : ℝ)) -
      (((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S| ≤
    C_M * ((h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log (T : ℝ))) := by
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  have hS0_pos : 1 ≤ S₀ := by
    by_contra h0; push Not at h0
    have : S₀ = 0 := by omega
    rw [this, zero_mul] at hS_eq; omega
  have hm_pos : 1 ≤ h * S := Nat.mul_pos (by omega) (by omega)
  let c : ℕ → ℝ := fun p => if p ∣ h * S₂ then -1 else -(1 : ℝ) / (p : ℝ)
  have hc_dvd : ∀ p, p.Prime → p ∣ h * S → |c p| ≤ 1 := by
    intro p hp _
    dsimp only [c]
    split_ifs
    · norm_num
    · rw [abs_div, abs_neg, abs_one, Nat.abs_cast]
      exact (div_le_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hp.one_le)
  have hc_ndvd : ∀ p, p.Prime → ¬ p ∣ h * S → |c p| ≤ 1 / (p : ℝ) := by
    intro p hp hnd
    have hnd2 : ¬ p ∣ h * S₂ := fun hd => hnd (dvd_trans hd (by rw [hS_eq]; exact ⟨S₀, by ring⟩))
    dsimp only [c]
    simp only [hnd2, ↓reduceIte, abs_div, abs_neg, abs_one, Nat.abs_cast]
    exact le_rfl
  -- Identify the finite sum with `lemmaM_general`.
  have hsum_eq :
      (∑ u ∈ (Finset.Icc U₁ U₂).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂)),
        (Nat.totient u : ℝ) / (u : ℝ)) =
      ∑ u ∈ (Finset.Icc U₁ U₂).filter (S₀ ∣ ·), ∏ p ∈ u.primeFactors, (1 + c p) := by
    have hfilt : (Finset.Icc U₁ U₂).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂)) =
        ((Finset.Icc U₁ U₂).filter (S₀ ∣ ·)).filter (fun u => Nat.Coprime u (h * S₂)) := by
      ext u; simp [and_assoc]
    rw [hfilt, ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc U₁ U₂).filter (S₀ ∣ ·))
      (fun u => Nat.Coprime u (h * S₂))]
    have hzero : ∑ u ∈ ((Finset.Icc U₁ U₂).filter (S₀ ∣ ·)).filter (fun u => ¬ Nat.Coprime u (h * S₂)),
        ∏ p ∈ u.primeFactors, (1 + c p) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hncop : ¬ Nat.Coprime u (h * S₂) := (Finset.mem_filter.mp hu).2
      have hu1 : 1 ≤ u := le_trans hU1 (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
      have hg_ne1 : Nat.gcd u (h * S₂) ≠ 1 := hncop
      have hg_pos : 0 < Nat.gcd u (h * S₂) := Nat.gcd_pos_of_pos_left _ (by omega)
      have hp_ex := Nat.exists_prime_and_dvd hg_ne1
      obtain ⟨p, hp, hpg⟩ := hp_ex
      have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hph : p ∣ h * S₂ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩) ?_
      simp [c, hph]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hcop_u : Nat.Coprime u (h * S₂) := (Finset.mem_filter.mp hu).2
    have hu1 : 1 ≤ u := le_trans hU1 (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
    rw [totient_div_self_eq_prod_primeFactors hu1]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hnd : ¬ p ∣ h * S₂ := fun hpd =>
      hp_prime.not_dvd_one (hcop_u ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd)
    simp only [c, hnd, ↓reduceIte]
    ring
  -- Evaluate the Euler product as `localC h S / S₀`.
  have heuler := tsum_sqfProd_div_lcm_eq_euler (c := c) (m := h * S) (T₀ := S₀)
    hm_pos hS0_pos hc_dvd hc_ndvd
  have hprod_target : HasProd (fun p : ℕ => if p.Prime then 1 + c p * (Nat.gcd p S₀ : ℝ) / (p : ℝ) else 1)
      (localC h S) := by
    have htail := hasProd_localC_tail hm_pos
    have hfin : HasProd (fun p : ℕ => if p ∈ (h * S).primeFactors then 1 - (1 : ℝ) / (p : ℝ) else 1)
        (∏ p ∈ (h * S).primeFactors, (1 - (1 : ℝ) / (p : ℝ))) :=
      hasProd_ite_mem_real (h * S).primeFactors (fun p => 1 - (1 : ℝ) / (p : ℝ))
    have hmul := hfin.mul htail
    have hval : (∏ p ∈ (h * S).primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
        (zeta2Inv / ∏ p ∈ (h * S).primeFactors, (1 - 1 / (p : ℝ) ^ 2)) = localC h S := by
      unfold localC
      rw [(hasProd_localC_tail hm_pos).tprod_eq]
    rw [hval] at hmul
    refine hmul.congr_fun ?_
    intro p
    by_cases hp : p.Prime
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      by_cases hpm : p ∣ h * S
      · have hmem : p ∈ (h * S).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
        simp only [hp, hmem, hpm, not_true_eq_false, and_false, ↓reduceIte, mul_one]
        by_cases hp0 : p ∣ S₀
        · have hcop_S0 : Nat.Coprime S₀ (h * S₂) :=
            (Nat.Coprime.coprime_dvd_left ⟨S₂, hS_eq⟩ hcop_Sh).mul_right hS02
          have hnd2 : ¬ p ∣ h * S₂ := fun hd =>
            hp.not_dvd_one (hcop_S0 ▸ Nat.dvd_gcd hp0 hd)
          have hgcd : Nat.gcd p S₀ = p := Nat.gcd_eq_left hp0
          simp only [c, hnd2, ↓reduceIte, hgcd]
          field_simp [hp_pos.ne']
          ring
        · have hd2 : p ∣ h * S₂ := by
            rw [hS_eq, show h * (S₀ * S₂) = S₀ * (h * S₂) by ring] at hpm
            exact (hp.dvd_mul.mp hpm).resolve_left hp0
          have hgcd : Nat.gcd p S₀ = 1 := (hp.coprime_iff_not_dvd).mpr hp0
          simp only [c, hd2, ↓reduceIte, hgcd, Nat.cast_one]
          ring
      · have hnotmem : p ∉ (h * S).primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
        have hnd2 : ¬ p ∣ h * S₂ := fun hd => hpm (dvd_trans hd (by rw [hS_eq]; exact ⟨S₀, by ring⟩))
        have hnd0 : ¬ p ∣ S₀ := fun hd => hpm (dvd_trans hd (by rw [hS_eq]; exact ⟨h * S₂, by ring⟩))
        have hgcd : Nat.gcd p S₀ = 1 := (hp.coprime_iff_not_dvd).mpr hnd0
        simp only [hp, hnotmem, hpm, not_false_eq_true, and_true, ↓reduceIte, one_mul, c, hnd2,
          hgcd, Nat.cast_one]
        field_simp [hp_pos.ne']
        ring
    · have hnotmem : p ∉ (h * S).primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
      simp [hp, hnotmem]
  have htsum_val : (∑' e : ℕ, sqfProd c e / (Nat.lcm e S₀ : ℝ)) = localC h S / (S₀ : ℝ) := by
    have heq := heuler.unique hprod_target
    have hS0R : (S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (eq_div_iff hS0R).mpr (by linarith)
  have hgen := lemmaM_general (c := c) (m := h * S) (T₀ := S₀) (T := T) (U₁ := U₁) (U₂ := U₂)
    hm_pos hS0_pos hU1 hU12 hU2T hc_dvd hc_ndvd
  rw [← hsum_eq, htsum_val] at hgen
  have hdiv_card : ((h * S).divisors.card : ℝ) = (h.divisors.card : ℝ) * (S.divisors.card : ℝ) := by
    exact_mod_cast hcop_Sh.symm.card_divisors_mul
  rw [hdiv_card] at hgen
  have hrew : ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (localC h S / (S₀ : ℝ)) =
      (((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S := by ring
  rw [← hrew]
  exact hgen

/-- **Lemma M (Second Average)**: for `T ≥ 2`, `1 ≤ U₁ ≤ U₂ ≤ T`, squarefree `S = S₀ * S₂`
(`Nat.Coprime S₀ S₂`, `Nat.Coprime S h`), `1 ≤ h`:
`|∑_{v ∈ Icc U₁ U₂, (v, hS₀)=1} φ(S₂ v)/(S₂ v) - (U₂ - U₁ + 1) * localC h S|
  ≤ C_M * τ(h) * τ(S) * (1 + log T)`. -/
theorem lemmaM_avg_two {h S S₀ S₂ T U₁ U₂ : ℕ}
    (hh : 1 ≤ h) (hS_sqf : Squarefree S) (hS_eq : S = S₀ * S₂)
    (hS02 : Nat.Coprime S₀ S₂) (hcop_Sh : Nat.Coprime S h)
    (_hT : 2 ≤ T) (hU1 : 1 ≤ U₁) (hU12 : U₁ ≤ U₂) (hU2T : U₂ ≤ T) :
    |(∑ v ∈ (Finset.Icc U₁ U₂).filter (fun v => Nat.Coprime v (h * S₀)),
        (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) -
      ((U₂ : ℝ) - (U₁ : ℝ) + 1) * localC h S| ≤
    C_M * ((h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log (T : ℝ))) := by
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  have hS2_pos : 1 ≤ S₂ := by
    by_contra h0; push Not at h0
    have : S₂ = 0 := by omega
    rw [this, mul_zero] at hS_eq; omega
  have hm_pos : 1 ≤ h * S := Nat.mul_pos (by omega) (by omega)
  let c : ℕ → ℝ := fun p => if p ∣ h * S₀ then -1 else if p ∣ S₂ then 0 else -(1 : ℝ) / (p : ℝ)
  have hc_dvd : ∀ p, p.Prime → p ∣ h * S → |c p| ≤ 1 := by
    intro p hp _
    dsimp only [c]
    split_ifs
    · norm_num
    · norm_num
    · rw [abs_div, abs_neg, abs_one, Nat.abs_cast]
      exact (div_le_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hp.one_le)
  have hc_ndvd : ∀ p, p.Prime → ¬ p ∣ h * S → |c p| ≤ 1 / (p : ℝ) := by
    intro p hp hnd
    have hnd1 : ¬ p ∣ h * S₀ := fun hd => hnd (dvd_trans hd (by rw [hS_eq]; exact ⟨S₂, by ring⟩))
    have hnd2 : ¬ p ∣ S₂ := fun hd => hnd (dvd_trans hd (by rw [hS_eq]; exact ⟨h * S₀, by ring⟩))
    dsimp only [c]
    simp only [hnd1, hnd2, ↓reduceIte, abs_div, abs_neg, abs_one, Nat.abs_cast]
    exact le_rfl
  let α₂ : ℝ := (Nat.totient S₂ : ℝ) / (S₂ : ℝ)
  have hα₂_nn : 0 ≤ α₂ := by positivity
  have hα₂_le1 : α₂ ≤ 1 := by
    dsimp only [α₂]
    exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast Nat.totient_le S₂)
  -- Express the sum as `α₂ * ∑_{v ∈ Icc U₁ U₂} ∏_{p ∣ v} (1 + c p)`.
  have hsum_eq :
      (∑ v ∈ (Finset.Icc U₁ U₂).filter (fun v => Nat.Coprime v (h * S₀)),
        (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) =
      α₂ * ∑ v ∈ (Finset.Icc U₁ U₂).filter (1 ∣ ·), ∏ p ∈ v.primeFactors, (1 + c p) := by
    rw [Finset.mul_sum]
    have hfilt1 : (Finset.Icc U₁ U₂).filter (1 ∣ ·) = Finset.Icc U₁ U₂ := by
      ext v; simp
    rw [hfilt1, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc U₁ U₂)
      (fun v => Nat.Coprime v (h * S₀))]
    have hzero : ∑ v ∈ (Finset.Icc U₁ U₂).filter (fun v => ¬ Nat.Coprime v (h * S₀)),
        α₂ * ∏ p ∈ v.primeFactors, (1 + c p) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hncop : ¬ Nat.Coprime v (h * S₀) := (Finset.mem_filter.mp hv).2
      have hv1 : 1 ≤ v := le_trans hU1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hncop
      have hpv : p ∣ v := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hph : p ∣ h * S₀ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp0 : (∏ q ∈ v.primeFactors, (1 + c q)) = 0 :=
        Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩) (by simp [c, hph])
      rw [hp0, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hcop_v : Nat.Coprime v (h * S₀) := (Finset.mem_filter.mp hv).2
    have hv1 : 1 ≤ v := le_trans hU1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
    have hS2v : 1 ≤ S₂ * v := Nat.mul_pos (by omega) (by omega)
    rw [totient_div_self_eq_prod_primeFactors hS2v]
    dsimp only [α₂]
    rw [totient_div_self_eq_prod_primeFactors hS2_pos]
    rw [Nat.primeFactors_mul (by omega) (by omega)]
    rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := S₂.primeFactors) (s₂ := v.primeFactors))]
    have hsdiff : (S₂.primeFactors ∪ v.primeFactors) \ S₂.primeFactors =
        v.primeFactors.filter (fun p => ¬ p ∣ S₂) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨(⟨hp, hp2, _⟩ | ⟨hp, hpv, hv0⟩), hnot⟩
        · exact absurd ⟨hp, hp2, by omega⟩ hnot
        · refine ⟨⟨hp, hpv, hv0⟩, fun hd => hnot ⟨hp, hd, by omega⟩⟩
      · rintro ⟨⟨hp, hpv, hv0⟩, hnd⟩
        exact ⟨Or.inr ⟨hp, hpv, hv0⟩, fun h => hnd h.2.1⟩
    rw [hsdiff, mul_comm]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not v.primeFactors (fun p => ¬ p ∣ S₂)]
    have hone : (∏ p ∈ v.primeFactors.filter (fun p => ¬ ¬ p ∣ S₂), (1 + c p)) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
      have hnd1 : ¬ p ∣ h * S₀ := fun hd =>
        hp_prime.not_dvd_one (hcop_v ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp'.1) hd)
      have hd2 : p ∣ S₂ := not_not.mp hp'.2
      simp [c, hnd1, hd2]
    rw [hone, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp'.1
    have hnd1 : ¬ p ∣ h * S₀ := fun hd =>
      hp_prime.not_dvd_one (hcop_v ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp'.1) hd)
    simp only [c, hnd1, hp'.2, ↓reduceIte]
    ring
  -- Evaluate the Euler product as `localC h S` after multiplying by `α₂`.
  have heuler := tsum_sqfProd_div_lcm_eq_euler (c := c) (m := h * S) (T₀ := 1)
    hm_pos le_rfl hc_dvd hc_ndvd
  have hprod_target : HasProd (fun p : ℕ => if p.Prime then 1 + c p * (Nat.gcd p 1 : ℝ) / (p : ℝ) else 1)
      (localC h S / α₂) := by
    have htail := hasProd_localC_tail hm_pos
    have hfin : HasProd (fun p : ℕ => if p ∈ (h * S₀).primeFactors then 1 - (1 : ℝ) / (p : ℝ) else 1)
        (∏ p ∈ (h * S₀).primeFactors, (1 - (1 : ℝ) / (p : ℝ))) :=
      hasProd_ite_mem_real (h * S₀).primeFactors (fun p => 1 - (1 : ℝ) / (p : ℝ))
    have hmul := hfin.mul htail
    have hS0_pos : 1 ≤ S₀ := by
      by_contra h0; push Not at h0
      have : S₀ = 0 := by omega
      rw [this, zero_mul] at hS_eq; omega
    have hα₂_ne : α₂ ≠ 0 := by
      dsimp only [α₂]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')
        (Nat.cast_ne_zero.mpr (by omega))
    have hpf_split : (h * S).primeFactors = (h * S₀).primeFactors ∪ S₂.primeFactors := by
      rw [hS_eq, ← mul_assoc, Nat.primeFactors_mul (by positivity) (by omega)]
    have hdisj : Disjoint (h * S₀).primeFactors S₂.primeFactors := by
      have hcop2 : Nat.Coprime (h * S₀) S₂ :=
        (Nat.Coprime.coprime_dvd_right ⟨S₀, by rw [mul_comm]; exact hS_eq⟩ hcop_Sh.symm).mul_left hS02
      exact Nat.Coprime.disjoint_primeFactors hcop2
    have hval : (∏ p ∈ (h * S₀).primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
        (zeta2Inv / ∏ p ∈ (h * S).primeFactors, (1 - 1 / (p : ℝ) ^ 2)) = localC h S / α₂ := by
      unfold localC
      rw [(hasProd_localC_tail hm_pos).tprod_eq]
      simp_rw [hpf_split, Finset.prod_union hdisj]
      have hα₂_eq : α₂ = ∏ p ∈ S₂.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) :=
        totient_div_self_eq_prod_primeFactors hS2_pos
      rw [← hα₂_eq]
      field_simp [hα₂_ne]
    rw [hval] at hmul
    refine hmul.congr_fun ?_
    intro p
    by_cases hp : p.Prime
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      simp only [Nat.gcd_one_right, Nat.cast_one, mul_one]
      by_cases hpm : p ∣ h * S
      · by_cases hd1 : p ∣ h * S₀
        · have hmem1 : p ∈ (h * S₀).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp, hd1, by positivity⟩
          simp only [hp, hmem1, hpm, not_true_eq_false, and_false, ↓reduceIte, mul_one, c, hd1]
          ring
        · have hnot1 : p ∉ (h * S₀).primeFactors := fun h => hd1 (Nat.dvd_of_mem_primeFactors h)
          have hd2 : p ∣ S₂ := by
            rw [hS_eq, ← mul_assoc] at hpm
            exact (hp.dvd_mul.mp hpm).resolve_left hd1
          simp only [hp, hnot1, hpm, not_true_eq_false, and_false, ↓reduceIte, mul_one, c, hd1, hd2]
          ring
      · have hnot1 : p ∉ (h * S₀).primeFactors := fun h =>
          hpm (dvd_trans (Nat.dvd_of_mem_primeFactors h) (by rw [hS_eq]; exact ⟨S₂, by ring⟩))
        have hnd1 : ¬ p ∣ h * S₀ := fun hd =>
          hpm (dvd_trans hd (by rw [hS_eq]; exact ⟨S₂, by ring⟩))
        have hnd2 : ¬ p ∣ S₂ := fun hd =>
          hpm (dvd_trans hd (by rw [hS_eq]; exact ⟨h * S₀, by ring⟩))
        simp only [hp, hnot1, hpm, not_false_eq_true, and_true, ↓reduceIte, one_mul, c, hnd1, hnd2]
        field_simp [hp_pos.ne']
        ring
    · have hnot1 : p ∉ (h * S₀).primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
      simp [hp, hnot1]
  have htsum_val : α₂ * (∑' e : ℕ, sqfProd c e / (Nat.lcm e 1 : ℝ)) = localC h S := by
    have heq := heuler.unique hprod_target
    simp only [Nat.cast_one, one_mul] at heq
    have hα₂_ne : α₂ ≠ 0 := by
      dsimp only [α₂]
      exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne')
        (Nat.cast_ne_zero.mpr (by omega))
    rw [heq, mul_div_cancel₀ _ hα₂_ne]
  have hgen := lemmaM_general (c := c) (m := h * S) (T₀ := 1) (T := T) (U₁ := U₁) (U₂ := U₂)
    hm_pos le_rfl hU1 hU12 hU2T hc_dvd hc_ndvd
  have hdiv_card : ((h * S).divisors.card : ℝ) = (h.divisors.card : ℝ) * (S.divisors.card : ℝ) := by
    exact_mod_cast hcop_Sh.symm.card_divisors_mul
  rw [hdiv_card] at hgen
  rw [hsum_eq]
  have hrew : α₂ * (∑ v ∈ (Finset.Icc U₁ U₂).filter (1 ∣ ·), ∏ p ∈ v.primeFactors, (1 + c p)) -
      ((U₂ : ℝ) - (U₁ : ℝ) + 1) * localC h S =
      α₂ * ((∑ v ∈ (Finset.Icc U₁ U₂).filter (1 ∣ ·), ∏ p ∈ v.primeFactors, (1 + c p)) -
        ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑' e : ℕ, sqfProd c e / (Nat.lcm e 1 : ℝ))) := by
    rw [← htsum_val]
    ring
  rw [hrew, abs_mul, abs_of_nonneg hα₂_nn]
  have hT : 1 ≤ T := by omega
  have hrhs_nn : 0 ≤ C_M * ((h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log (T : ℝ))) := by
    have hlog : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
    have hCM := C_M_pos
    positivity
  calc α₂ * |(∑ v ∈ (Finset.Icc U₁ U₂).filter (1 ∣ ·), ∏ p ∈ v.primeFactors, (1 + c p)) -
          ((U₂ : ℝ) - (U₁ : ℝ) + 1) * (∑' e : ℕ, sqfProd c e / (Nat.lcm e 1 : ℝ))|
      ≤ 1 * (C_M * ((h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log (T : ℝ)))) :=
        mul_le_mul hα₂_le1 hgen (abs_nonneg _) zero_le_one
    _ = C_M * ((h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log (T : ℝ))) := one_mul _

/-! ## Section 4: Lemma 4.4' — Basepoint Equidistribution with `q^{3/4}` Kloosterman Bound -/

/-- Real-valued Möbius function realized via `sqfProd (fun _ => -1)`. -/
private def mob (e : ℕ) : ℝ := sqfProd (fun _ => -1) e

private lemma abs_mob_le_one (e : ℕ) : |mob e| ≤ 1 := by
  unfold mob sqfProd
  split_ifs
  · rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by norm_num)
  · simp

private lemma sum_mob_dvd_coprime {h v : ℕ} (hh : 1 ≤ h) :
    (∑ e ∈ h.divisors, if e ∣ v then mob e else 0) = if Nat.Coprime v h then 1 else 0 := by
  let g : ℕ := Nat.gcd v h
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right v (by omega)
  have hfilt : h.divisors.filter (· ∣ v) = g.divisors := by
    ext e
    dsimp only [g]
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨heh, _⟩, hev⟩ => ⟨⟨hev, heh⟩, by omega⟩,
      fun ⟨⟨hev, heh⟩, _⟩ => ⟨⟨heh, by omega⟩, hev⟩⟩
  rw [← Finset.sum_filter, hfilt]
  unfold mob
  rw [sum_divisors_sqfProd _ hg_pos]
  by_cases hcop : Nat.Coprime v h
  · have hg1 : g = 1 := hcop
    simp [hcop, hg1]
  · simp only [hcop, ↓reduceIte]
    have hg_ne1 : g ≠ 1 := hcop
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
    exact Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, hpg, by omega⟩) (by ring)

private lemma sum_mob_div_eq_totient_div {h : ℕ} (hh : 1 ≤ h) :
    (∑ e ∈ h.divisors, mob e / (e : ℝ)) = (Nat.totient h : ℝ) / (h : ℝ) := by
  have hterm : ∀ e ∈ h.divisors, mob e / (e : ℝ) = sqfProd (fun p => -(1 : ℝ) / (p : ℝ)) e := by
    intro e _
    unfold mob sqfProd
    split_ifs with he
    · have he_prod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree he]
      rw [he_prod, ← Finset.prod_div_distrib]
    · simp
  rw [Finset.sum_congr rfl hterm, sum_divisors_sqfProd _ hh,
    totient_div_self_eq_prod_primeFactors hh]
  refine Finset.prod_congr rfl fun p _ => by ring

/-- Wrapper around `lemmaK_modular_hyperbola` allowing empty `Icc` intervals and real length
approximations `|card - Rᵢ| ≤ 2`. -/
private lemma lemmaK_real_box {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1)
    (A₁ B₁ A₂ B₂ : ℤ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (h1 : |((Finset.Icc A₁ B₁).card : ℝ) - R₁| ≤ 2)
    (h2 : |((Finset.Icc A₂ B₂).card : ℝ) - R₂| ≤ 2) :
    |((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
      (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂| ≤
    (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
      (Real.log (2 * (q : ℝ))) ^ 2 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let M₁ : ℝ := ((Finset.Icc A₁ B₁).card : ℝ)
  let M₂ : ℝ := ((Finset.Icc A₂ B₂).card : ℝ)
  have hM₁_nn : 0 ≤ M₁ := Nat.cast_nonneg _
  have hM₂_nn : 0 ≤ M₂ := Nat.cast_nonneg _
  have hM₁_le : M₁ ≤ R₁ + 2 := by linarith [(abs_le.mp h1).2]
  have hM₂_le : M₂ ≤ R₂ + 2 := by linarith [(abs_le.mp h2).2]
  have htau_ge1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    have : 1 ≤ q.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩⟩
    exact_mod_cast this
  have hq34_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hq_ge1 (by norm_num)
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (2 * (q : ℝ)) := by
    have hlog2q : Real.log 2 ≤ Real.log (2 * (q : ℝ)) :=
      Real.log_le_log two_pos (by linarith)
    linarith [one_le_two_mul_log_two]
  have hlog_sq_ge : (1 : ℝ) / 4 ≤ (Real.log (2 * (q : ℝ))) ^ 2 := by nlinarith
  have hphi_le : (Nat.totient q : ℝ) / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
    have h1 : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
    rw [div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  -- Step 1: Rounding difference `|(φ(q)/q²)(M₁ M₂ - R₁ R₂)| ≤ 16 * τ(q)² q^{3/4} (log 2q)² (1+R₁/q)(1+R₂/q)`.
  have hround :
      |(Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂ -
        (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂| ≤
      16 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Real.log (2 * (q : ℝ))) ^ 2 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by
    have hdiff_prod : |M₁ * M₂ - R₁ * R₂| ≤ 2 * R₁ + 2 * R₂ + 4 := by
      have hrew : M₁ * M₂ - R₁ * R₂ = (M₁ - R₁) * M₂ + R₁ * (M₂ - R₂) := by ring
      rw [hrew]
      calc |(M₁ - R₁) * M₂ + R₁ * (M₂ - R₂)|
          ≤ |(M₁ - R₁) * M₂| + |R₁ * (M₂ - R₂)| := abs_add_le _ _
        _ = |M₁ - R₁| * M₂ + R₁ * |M₂ - R₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hM₂_nn, abs_of_nonneg hR₁]
        _ ≤ 2 * (R₂ + 2) + R₁ * 2 := by
            have ha := mul_le_mul h1 hM₂_le hM₂_nn (by norm_num)
            have hb := mul_le_mul_of_nonneg_left h2 hR₁
            linarith
        _ = 2 * R₁ + 2 * R₂ + 4 := by ring
    have h1q : (1 : ℝ) / (q : ℝ) * (2 * R₁ + 2 * R₂ + 4) ≤ 4 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by
      have hqinv : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq_ge1
      have hR1q_nn : 0 ≤ R₁ / (q : ℝ) := by positivity
      have hR2q_nn : 0 ≤ R₂ / (q : ℝ) := by positivity
      have hprod_nn : 0 ≤ (R₁ / (q : ℝ)) * (R₂ / (q : ℝ)) := by positivity
      have h1 : (1 : ℝ) / (q : ℝ) * (2 * R₁ + 2 * R₂ + 4) =
          2 * (R₁ / (q : ℝ)) + 2 * (R₂ / (q : ℝ)) + 4 * (1 / (q : ℝ)) := by ring
      rw [h1]
      nlinarith
    have h4 : (4 : ℝ) ≤ 16 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Real.log (2 * (q : ℝ))) ^ 2 := by
      have hprod1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
      nlinarith
    have hrew : (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂ -
        (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂ =
        ((Nat.totient q : ℝ) / (q : ℝ) ^ 2) * (M₁ * M₂ - R₁ * R₂) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    calc ((Nat.totient q : ℝ) / (q : ℝ) ^ 2) * |M₁ * M₂ - R₁ * R₂|
        ≤ (1 / (q : ℝ)) * (2 * R₁ + 2 * R₂ + 4) :=
          mul_le_mul hphi_le hdiff_prod (abs_nonneg _) (by positivity)
      _ ≤ 4 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := h1q
      _ ≤ (16 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
            (Real.log (2 * (q : ℝ))) ^ 2) * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by
          have hnn : 0 ≤ (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by positivity
          have := mul_le_mul_of_nonneg_right h4 hnn
          linarith
  -- Step 2: Bound `|count - (φ(q)/q²) M₁ M₂| ≤ 9 C_K τ(q)² q^{3/4} (log 2q)² (1+R₁/q)(1+R₂/q)`.
  have hmain :
      |((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
          (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
        (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂| ≤
      9 * C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Real.log (2 * (q : ℝ))) ^ 2 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by
    by_cases hne : A₁ ≤ B₁ ∧ A₂ ≤ B₂
    · have hcard₁ : M₁ = (B₁ : ℝ) - (A₁ : ℝ) + 1 := by
        dsimp only [M₁]; rw [Int.card_Icc]
        have hcast : (((B₁ + 1 - A₁).toNat : ℕ) : ℤ) = B₁ + 1 - A₁ := Int.toNat_of_nonneg (by omega)
        have hR : (((B₁ + 1 - A₁).toNat : ℕ) : ℝ) = ((B₁ + 1 - A₁ : ℤ) : ℝ) := by exact_mod_cast hcast
        rw [hR]; push_cast; ring
      have hcard₂ : M₂ = (B₂ : ℝ) - (A₂ : ℝ) + 1 := by
        dsimp only [M₂]; rw [Int.card_Icc]
        have hcast : (((B₂ + 1 - A₂).toNat : ℕ) : ℤ) = B₂ + 1 - A₂ := Int.toNat_of_nonneg (by omega)
        have hR : (((B₂ + 1 - A₂).toNat : ℕ) : ℝ) = ((B₂ + 1 - A₂ : ℤ) : ℝ) := by exact_mod_cast hcast
        rw [hR]; push_cast; ring
      have hK := lemmaK_modular_hyperbola hq ha A₁ B₁ A₂ B₂ hne.1 hne.2
      dsimp only at hK
      rw [← hcard₁, ← hcard₂] at hK
      have hM1_rat : 1 + M₁ / (q : ℝ) ≤ 3 * (1 + R₁ / (q : ℝ)) := by
        have h1q : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq_ge1
        have h2q : (2 : ℝ) / (q : ℝ) ≤ 2 := by
          have : (2 : ℝ) / (q : ℝ) = 2 * ((1 : ℝ) / (q : ℝ)) := by ring
          linarith
        have hR1q_nn : 0 ≤ R₁ / (q : ℝ) := by positivity
        have hdiv : M₁ / (q : ℝ) ≤ R₁ / (q : ℝ) + 2 / (q : ℝ) := by
          have := div_le_div_of_nonneg_right hM₁_le hq_pos.le
          linarith [add_div R₁ 2 (q : ℝ)]
        linarith
      have hM2_rat : 1 + M₂ / (q : ℝ) ≤ 3 * (1 + R₂ / (q : ℝ)) := by
        have h1q : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq_ge1
        have h2q : (2 : ℝ) / (q : ℝ) ≤ 2 := by
          have : (2 : ℝ) / (q : ℝ) = 2 * ((1 : ℝ) / (q : ℝ)) := by ring
          linarith
        have hR2q_nn : 0 ≤ R₂ / (q : ℝ) := by positivity
        have hdiv : M₂ / (q : ℝ) ≤ R₂ / (q : ℝ) + 2 / (q : ℝ) := by
          have := div_le_div_of_nonneg_right hM₂_le hq_pos.le
          linarith [add_div R₂ 2 (q : ℝ)]
        linarith
      have hprod_rat : (1 + M₁ / (q : ℝ)) * (1 + M₂ / (q : ℝ)) ≤
          9 * ((1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ))) := by
        have := mul_le_mul hM1_rat hM2_rat (by positivity) (by positivity)
        linarith
      have hpref_nn : 0 ≤ C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
          (Real.log (2 * (q : ℝ))) ^ 2 := by
        have := C_K_pos; positivity
      calc |((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
            (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
          (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂|
          ≤ (C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
              (Real.log (2 * (q : ℝ))) ^ 2) * ((1 + M₁ / (q : ℝ)) * (1 + M₂ / (q : ℝ))) := by
            linarith
        _ ≤ (C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
              (Real.log (2 * (q : ℝ))) ^ 2) * (9 * ((1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod_rat hpref_nn
        _ = 9 * C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
              (Real.log (2 * (q : ℝ))) ^ 2 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by ring
    · -- At least one interval is empty, so both count and `M₁ * M₂` are `0`.
      have hzero : ((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
          (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) = 0 ∧
          M₁ * M₂ = 0 := by
        by_cases h1e : A₁ ≤ B₁
        · have h2e : ¬ A₂ ≤ B₂ := fun h2e => hne ⟨h1e, h2e⟩
          have hemp : Finset.Icc A₂ B₂ = ∅ := Finset.Icc_eq_empty h2e
          simp [hemp, M₂]
        · have hemp : Finset.Icc A₁ B₁ = ∅ := Finset.Icc_eq_empty h1e
          simp [hemp, M₁]
      rw [hzero.1, mul_assoc, hzero.2, mul_zero, sub_zero, abs_zero]
      have := C_K_pos; positivity
  -- Combine Steps 1 and 2 via triangle inequality.
  let N : ℝ := ((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
    (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ)
  change |N - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂| ≤ _
  have htri := abs_add_le
    (N - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂)
    ((Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂ - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂)
  have hrew : (N - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂) +
      ((Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂ - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂) =
      N - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂ := by ring
  rw [hrew] at htri
  change |N - (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * M₁ * M₂| ≤ _ at hmain
  linarith

/-- Uniform interval predicate: `strict = true` gives open `(a, b)`, `false` gives closed `[a, b]`. -/
private def memInterval (strict : Bool) (a b x : ℝ) : Prop :=
  if strict then a < x ∧ x < b else a ≤ x ∧ x ≤ b

private noncomputable def intInterval (strict : Bool) (a b : ℝ) : Finset ℤ :=
  if strict then Finset.Icc (⌊a⌋ + 1) (⌈b⌉ - 1) else Finset.Icc ⌈a⌉ ⌊b⌋

private lemma mem_intInterval {strict : Bool} {a b : ℝ} {n : ℤ} :
    n ∈ intInterval strict a b ↔ memInterval strict a b (n : ℝ) := by
  unfold intInterval memInterval
  cases strict <;> simp only [Finset.mem_Icc, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(Int.ceil_le.mp h1), (Int.le_floor.mp h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have ha : ⌊a⌋ < n := by omega
      have hb : n < ⌈b⌉ := by omega
      exact ⟨Int.floor_lt.mp ha, Int.lt_ceil.mp hb⟩
    · rintro ⟨h1, h2⟩
      have ha : ⌊a⌋ < n := Int.floor_lt.mpr h1
      have hb : n < ⌈b⌉ := Int.lt_ceil.mpr h2
      omega

private lemma intInterval_card_approx {strict : Bool} {a b : ℝ} (hab : a ≤ b) :
    |((intInterval strict a b).card : ℝ) - (b - a)| ≤ 1 := by
  unfold intInterval
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hle : ⌈a⌉ ≤ ⌊b⌋
    · rw [Int.card_Icc]
      have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg (by omega)
      have hR : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
        have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hcast
        rw [this]; push_cast; ring
      rw [hR]
      have h1 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
      have h2 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
      have h3 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
      have h4 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
      rw [abs_le]; constructor <;> linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hab)]
      have hlt : ⌊b⌋ + 1 ≤ ⌈a⌉ := by omega
      have hltR : (⌊b⌋ : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by exact_mod_cast hlt
      have h2 : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
      have h4 : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
      linarith
  · by_cases hle : ⌊a⌋ + 1 ≤ ⌈b⌉ - 1
    · rw [Int.card_Icc]
      have hcast : (((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat : ℕ) : ℤ) = ⌈b⌉ - ⌊a⌋ - 1 := by
        rw [Int.toNat_of_nonneg (by omega)]; ring
      have hR : (((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat : ℕ) : ℝ) = (⌈b⌉ : ℝ) - (⌊a⌋ : ℝ) - 1 := by
        have : (((⌈b⌉ - 1 + 1 - (⌊a⌋ + 1)).toNat : ℕ) : ℝ) = ((⌈b⌉ - ⌊a⌋ - 1 : ℤ) : ℝ) := by
          exact_mod_cast hcast
        rw [this]; push_cast; ring
      rw [hR]
      have h1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
      have h2 : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
      have h3 : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
      have h4 : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
      rw [abs_le]; constructor <;> linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hab)]
      have hlt : ⌈b⌉ ≤ ⌊a⌋ + 1 := by omega
      have hltR : (⌈b⌉ : ℝ) ≤ (⌊a⌋ : ℝ) + 1 := by exact_mod_cast hlt
      have h1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
      have h3 : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
      linarith

private lemma card_Icc_shift (A B c : ℤ) :
    (Finset.Icc (A + c) (B + c)).card = (Finset.Icc A B).card := by
  rw [Int.card_Icc, Int.card_Icc]
  congr 1
  omega

/-- Integer `t`-interval for `w = b₀ + S₂ * t` satisfying `0 ≤ w < u` and `memInterval strict a₃ b₃ (w / u)`. -/
private noncomputable def tInterval (strict : Bool) (a₃ b₃ : ℝ) (u S₂ : ℕ) (b₀ : ℤ) : Finset ℤ :=
  if strict then
    Finset.Icc (⌊((u : ℝ) * a₃ - (b₀ : ℝ)) / (S₂ : ℝ)⌋ + 1)
      (⌈((u : ℝ) * b₃ - (b₀ : ℝ)) / (S₂ : ℝ)⌉ - 1)
  else
    Finset.Icc ⌈((u : ℝ) * a₃ - (b₀ : ℝ)) / (S₂ : ℝ)⌉
      (min ⌊((u : ℝ) * b₃ - (b₀ : ℝ)) / (S₂ : ℝ)⌋ (⌈((u : ℝ) - (b₀ : ℝ)) / (S₂ : ℝ)⌉ - 1))

private lemma mem_tInterval {strict : Bool} {a₃ b₃ : ℝ} {u S₂ : ℕ} {b₀ t : ℤ}
    (ha₃ : 0 ≤ a₃) (hb₃ : b₃ ≤ 1) (hu : 2 ≤ u) (hS₂ : 1 ≤ S₂) :
    t ∈ tInterval strict a₃ b₃ u S₂ b₀ ↔
      0 ≤ b₀ + (S₂ : ℤ) * t ∧ b₀ + (S₂ : ℤ) * t < (u : ℤ) ∧
        memInterval strict a₃ b₃ (((b₀ + (S₂ : ℤ) * t : ℤ) : ℝ) / (u : ℝ)) := by
  have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS2R : (0 : ℝ) < (S₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold tInterval memInterval
  cases strict <;> simp only [Finset.mem_Icc, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨h1, h2⟩
      have h1R : ((u : ℝ) * a₃ - (b₀ : ℝ)) / (S₂ : ℝ) ≤ (t : ℝ) := Int.ceil_le.mp h1
      have h2a : (t : ℝ) ≤ ((u : ℝ) * b₃ - (b₀ : ℝ)) / (S₂ : ℝ) := Int.le_floor.mp (le_trans h2 (min_le_left _ _))
      have h2b_int : t < ⌈((u : ℝ) - (b₀ : ℝ)) / (S₂ : ℝ)⌉ := by
        have := le_trans h2 (min_le_right _ _); omega
      have h2b : (t : ℝ) < ((u : ℝ) - (b₀ : ℝ)) / (S₂ : ℝ) := Int.lt_ceil.mp h2b_int
      have hloR : (u : ℝ) * a₃ ≤ (b₀ : ℝ) + (S₂ : ℝ) * (t : ℝ) := by
        rw [div_le_iff₀ hS2R] at h1R; linarith
      have hhiR : (b₀ : ℝ) + (S₂ : ℝ) * (t : ℝ) ≤ (u : ℝ) * b₃ := by
        rw [le_div_iff₀ hS2R] at h2a; linarith
      have hltR : (b₀ : ℝ) + (S₂ : ℝ) * (t : ℝ) < (u : ℝ) := by
        rw [lt_div_iff₀ hS2R] at h2b; linarith
      have h0R : (0 : ℝ) ≤ ((b₀ + (S₂ : ℤ) * t : ℤ) : ℝ) := by push_cast; nlinarith
      have hltZ : b₀ + (S₂ : ℤ) * t < (u : ℤ) := by
        have : ((b₀ + (S₂ : ℤ) * t : ℤ) : ℝ) < (u : ℝ) := by push_cast; exact hltR
        exact_mod_cast this
      refine ⟨by exact_mod_cast h0R, hltZ, ?_, ?_⟩
      · rw [le_div_iff₀ huR]; push_cast; linarith
      · rw [div_le_iff₀ huR]; push_cast; linarith
    · rintro ⟨_, hltZ, hlo, hhi⟩
      rw [le_div_iff₀ huR] at hlo
      rw [div_le_iff₀ huR] at hhi
      push_cast at hlo hhi
      have hltR : (b₀ : ℝ) + (S₂ : ℝ) * (t : ℝ) < (u : ℝ) := by exact_mod_cast hltZ
      refine ⟨Int.ceil_le.mpr ?_, le_min (Int.le_floor.mpr ?_) ?_⟩
      · rw [div_le_iff₀ hS2R]; linarith
      · rw [le_div_iff₀ hS2R]; linarith
      · have : t < ⌈((u : ℝ) - (b₀ : ℝ)) / (S₂ : ℝ)⌉ :=
          Int.lt_ceil.mpr ((lt_div_iff₀ hS2R).mpr (by linarith))
        omega
  · constructor
    · rintro ⟨h1, h2⟩
      have h1R : ((u : ℝ) * a₃ - (b₀ : ℝ)) / (S₂ : ℝ) < (t : ℝ) := Int.floor_lt.mp (by omega)
      have h2R : (t : ℝ) < ((u : ℝ) * b₃ - (b₀ : ℝ)) / (S₂ : ℝ) := Int.lt_ceil.mp (by omega)
      rw [div_lt_iff₀ hS2R] at h1R
      rw [lt_div_iff₀ hS2R] at h2R
      have hloR : (0 : ℝ) ≤ ((b₀ + (S₂ : ℤ) * t : ℤ) : ℝ) := by push_cast; nlinarith
      have hhiR : ((b₀ + (S₂ : ℤ) * t : ℤ) : ℝ) < (u : ℝ) := by push_cast; nlinarith
      refine ⟨by exact_mod_cast hloR, by exact_mod_cast hhiR, ?_, ?_⟩
      · rw [lt_div_iff₀ huR]; push_cast; linarith
      · rw [div_lt_iff₀ huR]; push_cast; linarith
    · rintro ⟨_, _, hlo, hhi⟩
      rw [lt_div_iff₀ huR] at hlo
      rw [div_lt_iff₀ huR] at hhi
      push_cast at hlo hhi
      have ha : ⌊((u : ℝ) * a₃ - (b₀ : ℝ)) / (S₂ : ℝ)⌋ < t :=
        Int.floor_lt.mpr ((div_lt_iff₀ hS2R).mpr (by linarith))
      have hb : t < ⌈((u : ℝ) * b₃ - (b₀ : ℝ)) / (S₂ : ℝ)⌉ :=
        Int.lt_ceil.mpr ((lt_div_iff₀ hS2R).mpr (by linarith))
      omega

private lemma tInterval_card_approx {strict : Bool} {a₃ b₃ : ℝ} {u S₂ : ℕ} {b₀ : ℤ}
    (hab : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) (hu : 2 ≤ u) (hS₂ : 1 ≤ S₂) :
    |((tInterval strict a₃ b₃ u S₂ b₀).card : ℝ) - (u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)| ≤ 2 := by
  have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS2R : (0 : ℝ) < (S₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let r₁ : ℝ := ((u : ℝ) * a₃ - (b₀ : ℝ)) / (S₂ : ℝ)
  let r₂ : ℝ := ((u : ℝ) * b₃ - (b₀ : ℝ)) / (S₂ : ℝ)
  let r₂' : ℝ := ((u : ℝ) - (b₀ : ℝ)) / (S₂ : ℝ)
  have hr_diff : r₂ - r₁ = (u : ℝ) * (b₃ - a₃) / (S₂ : ℝ) := by
    dsimp only [r₁, r₂]; ring
  have hr₁₂ : r₁ ≤ r₂ := by
    dsimp only [r₁, r₂]
    exact div_le_div_of_nonneg_right (by nlinarith) hS2R.le
  have hr₂_le : r₂ ≤ r₂' := by
    dsimp only [r₂, r₂']
    exact div_le_div_of_nonneg_right (by nlinarith) hS2R.le
  unfold tInterval
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · let hi : ℤ := min ⌊r₂⌋ (⌈r₂'⌉ - 1)
    change |((Finset.Icc ⌈r₁⌉ hi).card : ℝ) - (u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)| ≤ 2
    rw [← hr_diff]
    have hhi_le : (hi : ℝ) ≤ r₂ := by
      have : hi ≤ ⌊r₂⌋ := min_le_left _ _
      have : (hi : ℝ) ≤ (⌊r₂⌋ : ℝ) := by exact_mod_cast this
      exact this.trans (Int.floor_le r₂)
    have hhi_ge : r₂ - 1 ≤ (hi : ℝ) := by
      have h1 : r₂ - 1 ≤ (⌊r₂⌋ : ℝ) := (Int.sub_one_lt_floor r₂).le
      have h2 : r₂ - 1 ≤ (⌈r₂'⌉ : ℝ) - 1 := by linarith [Int.le_ceil r₂']
      dsimp only [hi]
      rcases le_total ⌊r₂⌋ (⌈r₂'⌉ - 1) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; push_cast; exact h2
    by_cases hle : ⌈r₁⌉ ≤ hi
    · rw [Int.card_Icc]
      have hcast : (((hi + 1 - ⌈r₁⌉).toNat : ℕ) : ℤ) = hi + 1 - ⌈r₁⌉ := Int.toNat_of_nonneg (by omega)
      have hR : (((hi + 1 - ⌈r₁⌉).toNat : ℕ) : ℝ) = (hi : ℝ) + 1 - (⌈r₁⌉ : ℝ) := by
        have : (((hi + 1 - ⌈r₁⌉).toNat : ℕ) : ℝ) = ((hi + 1 - ⌈r₁⌉ : ℤ) : ℝ) := by exact_mod_cast hcast
        rw [this]; push_cast; ring
      rw [hR]
      have h1 : r₁ ≤ (⌈r₁⌉ : ℝ) := Int.le_ceil r₁
      have h2 : (⌈r₁⌉ : ℝ) < r₁ + 1 := Int.ceil_lt_add_one r₁
      rw [abs_le]; constructor <;> linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hr₁₂)]
      have hlt : hi + 1 ≤ ⌈r₁⌉ := by omega
      have hltR : (hi : ℝ) + 1 ≤ (⌈r₁⌉ : ℝ) := by exact_mod_cast hlt
      have h2 : (⌈r₁⌉ : ℝ) < r₁ + 1 := Int.ceil_lt_add_one r₁
      linarith
  · rw [← hr_diff]
    exact (intInterval_card_approx (strict := true) hr₁₂).trans (by norm_num)

/-- Natural-number interval `{n : ℕ | memInterval strict a b (n / X)}` for `1 ≤ a ≤ b`, `2 ≤ X`. -/
private noncomputable def natInterval (strict : Bool) (a b X : ℝ) : Finset ℕ :=
  Finset.Icc
    (if strict then Nat.floor (a * X) + 1 else Nat.ceil (a * X))
    (if strict then Nat.ceil (b * X) - 1 else Nat.floor (b * X))

private lemma mem_natInterval {strict : Bool} {a b X : ℝ} {n : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hX : 2 ≤ X) :
    n ∈ natInterval strict a b X ↔ memInterval strict a b ((n : ℝ) / X) := by
  have hXpos : 0 < X := by linarith
  have haX : 2 ≤ a * X := by nlinarith
  have hbX : 2 ≤ b * X := by nlinarith
  unfold natInterval memInterval
  cases strict <;> simp only [Finset.mem_Icc, Bool.false_eq_true, ↓reduceIte]
  · constructor
    · rintro ⟨h1, h2⟩
      have h1R : a * X ≤ (n : ℝ) := (Nat.ceil_le.mp h1)
      have h2R : (n : ℝ) ≤ b * X := (Nat.le_floor_iff (by linarith)).mp h2
      exact ⟨(le_div_iff₀ hXpos).mpr h1R, (div_le_iff₀ hXpos).mpr h2R⟩
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ hXpos] at h1
      rw [div_le_iff₀ hXpos] at h2
      exact ⟨Nat.ceil_le.mpr h1, (Nat.le_floor_iff (by linarith)).mpr h2⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have h1' : Nat.floor (a * X) < n := by omega
      have h1R : a * X < (n : ℝ) := (Nat.floor_lt (by linarith)).mp h1'
      have hb_pos : 1 ≤ Nat.ceil (b * X) := by
        have : (1 : ℝ) ≤ (Nat.ceil (b * X) : ℝ) := le_trans (by linarith) (Nat.le_ceil (b * X))
        exact_mod_cast this
      have h2' : n < Nat.ceil (b * X) := by omega
      have h2R : (n : ℝ) < b * X := Nat.lt_ceil.mp h2'
      exact ⟨(lt_div_iff₀ hXpos).mpr h1R, (div_lt_iff₀ hXpos).mpr h2R⟩
    · rintro ⟨h1, h2⟩
      rw [lt_div_iff₀ hXpos] at h1
      rw [div_lt_iff₀ hXpos] at h2
      have h1' : Nat.floor (a * X) < n := (Nat.floor_lt (by linarith)).mpr h1
      have h2' : n < Nat.ceil (b * X) := Nat.lt_ceil.mpr h2
      omega

private lemma natInterval_card_approx {strict : Bool} {a b X : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hX : 2 ≤ X) :
    |((natInterval strict a b X).card : ℝ) - X * (b - a)| ≤ 1 := by
  have haX : 2 ≤ a * X := by nlinarith
  have hbX : 2 ≤ b * X := by nlinarith
  have hrew : X * (b - a) = b * X - a * X := by ring
  rw [hrew]
  unfold natInterval
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · by_cases hle : Nat.ceil (a * X) ≤ Nat.floor (b * X)
    · rw [Nat.card_Icc]
      have hR : ((Nat.floor (b * X) + 1 - Nat.ceil (a * X) : ℕ) : ℝ) =
          (Nat.floor (b * X) : ℝ) + 1 - (Nat.ceil (a * X) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      rw [hR]
      have h1 : a * X ≤ (Nat.ceil (a * X) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (a * X) : ℝ) < a * X + 1 := Nat.ceil_lt_add_one (by linarith)
      have h3 : (Nat.floor (b * X) : ℝ) ≤ b * X := Nat.floor_le (by linarith)
      have h4 : b * X < (Nat.floor (b * X) : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]; constructor <;> linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by nlinarith)]
      have hlt : Nat.floor (b * X) + 1 ≤ Nat.ceil (a * X) := by omega
      have hltR : (Nat.floor (b * X) : ℝ) + 1 ≤ (Nat.ceil (a * X) : ℝ) := by exact_mod_cast hlt
      have h2 : (Nat.ceil (a * X) : ℝ) < a * X + 1 := Nat.ceil_lt_add_one (by linarith)
      have h4 : b * X < (Nat.floor (b * X) : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
  · have hb_pos : 1 ≤ Nat.ceil (b * X) := by
      have : (1 : ℝ) ≤ (Nat.ceil (b * X) : ℝ) := le_trans (by linarith) (Nat.le_ceil (b * X))
      exact_mod_cast this
    by_cases hle : Nat.floor (a * X) + 1 ≤ Nat.ceil (b * X) - 1
    · rw [Nat.card_Icc]
      have hR : ((Nat.ceil (b * X) - 1 + 1 - (Nat.floor (a * X) + 1) : ℕ) : ℝ) =
          (Nat.ceil (b * X) : ℝ) - (Nat.floor (a * X) : ℝ) - 1 := by
        have hsub : Nat.ceil (b * X) - 1 + 1 - (Nat.floor (a * X) + 1) =
            Nat.ceil (b * X) - Nat.floor (a * X) - 1 := by omega
        rw [hsub, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hR]
      have h1 : (Nat.floor (a * X) : ℝ) ≤ a * X := Nat.floor_le (by linarith)
      have h2 : a * X < (Nat.floor (a * X) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : b * X ≤ (Nat.ceil (b * X) : ℝ) := Nat.le_ceil _
      have h4 : (Nat.ceil (b * X) : ℝ) < b * X + 1 := Nat.ceil_lt_add_one (by linarith)
      rw [abs_le]; constructor <;> linarith
    · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by nlinarith)]
      have hlt : Nat.ceil (b * X) ≤ Nat.floor (a * X) + 1 := by omega
      have hltR : (Nat.ceil (b * X) : ℝ) ≤ (Nat.floor (a * X) : ℝ) + 1 := by exact_mod_cast hlt
      have h1 : (Nat.floor (a * X) : ℝ) ≤ a * X := Nat.floor_le (by linarith)
      have h3 : b * X ≤ (Nat.ceil (b * X) : ℝ) := Nat.le_ceil _
      linarith

private lemma natInterval_card_le_16 {strict : Bool} {a b X : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 16) (hX : 2 ≤ X) :
    ((natInterval strict a b X).card : ℝ) ≤ 16 * X := by
  have h1 := (abs_le.mp (natInterval_card_approx (strict := strict) ha hab hX)).2
  nlinarith

/-- Bundled divisor and log power bound for Lemma 4.4'. -/
private lemma divisors_log_bound_h {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (h S q : ℕ), 2 ≤ h → 1 ≤ S → S ≤ h → 1 ≤ q → q ≤ 16 * h ^ 2 →
        (h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 ≤
          M * (h : ℝ) ^ ε ∧
        (h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤
          M * (h : ℝ) ^ ε ∧
        (1 : ℝ) ≤ M * (h : ℝ) ^ ε := by
  let ε₀ : ℝ := ε / 10
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow hε₀
  let C1 : ℝ := Cd ^ 3 * (16 : ℝ) ^ (2 * ε₀) * ((1 / ε₀) ^ 2 * (32 : ℝ) ^ (2 * ε₀))
  let C2 : ℝ := Cd ^ 2 * ((1 + 1 / ε₀) * (18 : ℝ) ^ ε₀)
  let M : ℝ := max (max C1 C2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM_pos, fun h S q hh hS hSh hq hq_le => ?_⟩
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2q_ge1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by linarith
  have hS_leR : (S : ℝ) ≤ (h : ℝ) := by exact_mod_cast hSh
  have hq_leR : (q : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by exact_mod_cast hq_le
  have hτh : (h.divisors.card : ℝ) ≤ Cd * (h : ℝ) ^ ε₀ := hCd h (by omega)
  have hτS : (S.divisors.card : ℝ) ≤ Cd * (h : ℝ) ^ ε₀ :=
    (hCd S hS).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg S) hS_leR hε₀.le) hCd_pos.le)
  have hτq : (q.divisors.card : ℝ) ≤ Cd * ((16 : ℝ) ^ ε₀ * (h : ℝ) ^ (2 * ε₀)) := by
    have h1 := hCd q hq
    have h2 : (q : ℝ) ^ ε₀ ≤ (16 * (h : ℝ) ^ 2) ^ ε₀ :=
      Real.rpow_le_rpow (Nat.cast_nonneg q) hq_leR hε₀.le
    have h3 : (16 * (h : ℝ) ^ 2) ^ ε₀ = (16 : ℝ) ^ ε₀ * (h : ℝ) ^ (2 * ε₀) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_mul hh_pos.le]
      norm_num
    rw [h3] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ (1 / ε₀) * ((32 : ℝ) ^ ε₀ * (h : ℝ) ^ (2 * ε₀)) := by
    have h1 := log_le_div_rpow hε₀ h2q_ge1
    have h2 : (2 * (q : ℝ)) ^ ε₀ ≤ (32 * (h : ℝ) ^ 2) ^ ε₀ :=
      Real.rpow_le_rpow (by positivity) (by linarith) hε₀.le
    have h3 : (32 * (h : ℝ) ^ 2) ^ ε₀ = (32 : ℝ) ^ ε₀ * (h : ℝ) ^ (2 * ε₀) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (h : ℝ) 2, ← Real.rpow_mul hh_pos.le]
      norm_num
    rw [h3] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg h2q_ge1
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `τ(h) * τ(q)² * (log 2q)² ≤ M * h^ε`
    have hτq_sq : (q.divisors.card : ℝ) ^ 2 ≤ Cd ^ 2 * ((16 : ℝ) ^ (2 * ε₀) * (h : ℝ) ^ (4 * ε₀)) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hτq 2
      have h16 : ((16 : ℝ) ^ ε₀) ^ 2 = (16 : ℝ) ^ (2 * ε₀) := by
        rw [← Real.rpow_natCast ((16 : ℝ) ^ ε₀) 2, ← Real.rpow_mul (by norm_num)]; ring_nf
      have hh4 : ((h : ℝ) ^ (2 * ε₀)) ^ 2 = (h : ℝ) ^ (4 * ε₀) := by
        rw [← Real.rpow_natCast ((h : ℝ) ^ (2 * ε₀)) 2, ← Real.rpow_mul hh_pos.le]; ring_nf
      calc (q.divisors.card : ℝ) ^ 2
          ≤ (Cd * ((16 : ℝ) ^ ε₀ * (h : ℝ) ^ (2 * ε₀))) ^ 2 := hsq
        _ = Cd ^ 2 * (((16 : ℝ) ^ ε₀) ^ 2 * ((h : ℝ) ^ (2 * ε₀)) ^ 2) := by ring
        _ = Cd ^ 2 * ((16 : ℝ) ^ (2 * ε₀) * (h : ℝ) ^ (4 * ε₀)) := by rw [h16, hh4]
    have hlog_sq : (Real.log (2 * (q : ℝ))) ^ 2 ≤
        ((1 / ε₀) ^ 2 * (32 : ℝ) ^ (2 * ε₀)) * (h : ℝ) ^ (4 * ε₀) := by
      have hsq := pow_le_pow_left₀ hlog2q_nn hlog2q 2
      have h32 : ((32 : ℝ) ^ ε₀) ^ 2 = (32 : ℝ) ^ (2 * ε₀) := by
        rw [← Real.rpow_natCast ((32 : ℝ) ^ ε₀) 2, ← Real.rpow_mul (by norm_num)]; ring_nf
      have hh4 : ((h : ℝ) ^ (2 * ε₀)) ^ 2 = (h : ℝ) ^ (4 * ε₀) := by
        rw [← Real.rpow_natCast ((h : ℝ) ^ (2 * ε₀)) 2, ← Real.rpow_mul hh_pos.le]; ring_nf
      calc (Real.log (2 * (q : ℝ))) ^ 2
          ≤ ((1 / ε₀) * ((32 : ℝ) ^ ε₀ * (h : ℝ) ^ (2 * ε₀))) ^ 2 := hsq
        _ = ((1 / ε₀) ^ 2 * ((32 : ℝ) ^ ε₀) ^ 2) * ((h : ℝ) ^ (2 * ε₀)) ^ 2 := by ring
        _ = ((1 / ε₀) ^ 2 * (32 : ℝ) ^ (2 * ε₀)) * (h : ℝ) ^ (4 * ε₀) := by rw [h32, hh4]
    have hpow9 : (h : ℝ) ^ ε₀ * (h : ℝ) ^ (4 * ε₀) * (h : ℝ) ^ (4 * ε₀) ≤ (h : ℝ) ^ ε := by
      rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]
      exact Real.rpow_le_rpow_of_exponent_le hh1 (by dsimp only [ε₀]; linarith)
    have hC1_le : C1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    calc (h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2
        ≤ (Cd * (h : ℝ) ^ ε₀) * (Cd ^ 2 * ((16 : ℝ) ^ (2 * ε₀) * (h : ℝ) ^ (4 * ε₀))) *
            (((1 / ε₀) ^ 2 * (32 : ℝ) ^ (2 * ε₀)) * (h : ℝ) ^ (4 * ε₀)) := by
          gcongr
      _ = C1 * ((h : ℝ) ^ ε₀ * (h : ℝ) ^ (4 * ε₀) * (h : ℝ) ^ (4 * ε₀)) := by dsimp only [C1]; ring
      _ ≤ M * (h : ℝ) ^ ε := mul_le_mul hC1_le hpow9 (by positivity) hM_pos.le
  · -- Part 2: `τ(h) * τ(S) * (1 + log (16 h + 2)) ≤ M * h^ε`
    have h16h_ge1 : (1 : ℝ) ≤ ((16 * h + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 16 * h + 2)
    have h16h_le : ((16 * h + 2 : ℕ) : ℝ) ≤ 18 * (h : ℝ) := by
      have : 16 * h + 2 ≤ 18 * h := by omega
      exact_mod_cast this
    have hlogT : 1 + Real.log ((16 * h + 2 : ℕ) : ℝ) ≤ (1 + 1 / ε₀) * ((18 : ℝ) ^ ε₀ * (h : ℝ) ^ ε₀) := by
      have h1 := one_add_log_le_rpow hε₀ h16h_ge1
      have h2 : (((16 * h + 2 : ℕ) : ℝ)) ^ ε₀ ≤ (18 * (h : ℝ)) ^ ε₀ :=
        Real.rpow_le_rpow (by positivity) h16h_le hε₀.le
      rw [Real.mul_rpow (by norm_num) hh_pos.le] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hpow3 : (h : ℝ) ^ ε₀ * (h : ℝ) ^ ε₀ * (h : ℝ) ^ ε₀ ≤ (h : ℝ) ^ ε := by
      rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]
      exact Real.rpow_le_rpow_of_exponent_le hh1 (by dsimp only [ε₀]; linarith)
    have hC2_le : C2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    calc (h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log ((16 * h + 2 : ℕ) : ℝ))
        ≤ (Cd * (h : ℝ) ^ ε₀) * (Cd * (h : ℝ) ^ ε₀) * ((1 + 1 / ε₀) * ((18 : ℝ) ^ ε₀ * (h : ℝ) ^ ε₀)) := by
          gcongr
      _ = C2 * ((h : ℝ) ^ ε₀ * (h : ℝ) ^ ε₀ * (h : ℝ) ^ ε₀) := by dsimp only [C2]; ring
      _ ≤ M * (h : ℝ) ^ ε := mul_le_mul hC2_le hpow3 (by positivity) hM_pos.le
  · -- Part 3: `1 ≤ M * h^ε`
    have h1M : 1 ≤ M := le_max_right _ _
    have h1h : (1 : ℝ) ≤ (h : ℝ) ^ ε := Real.one_le_rpow hh1 hε.le
    nlinarith

/-- Canonical finset of basepoints `(u, v) ∈ basepointSet h` inside `I₁ × I₂ × I₃` satisfying
the mod-`S` line congruence `S₀ ∣ u` and `(w_r : ZMod S₂) = l_crt * u`. -/
noncomputable def basepointBoxFinset (h S₀ S₂ : ℕ) (l_crt : ℤ) (A B₀ : ℝ)
    (I₁ I₂ I₃ : Set ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 (Nat.floor (16 * A)) ×ˢ Finset.Icc 1 (Nat.floor (16 * B₀))).filter fun uv =>
    uv ∈ basepointSet h ∧
    (uv.1 : ℝ) / A ∈ I₁ ∧
    (uv.2 : ℝ) / B₀ ∈ I₂ ∧
    (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ) ∈ I₃ ∧
    S₀ ∣ uv.1 ∧
    (w_r h uv.1 uv.2 : ZMod S₂) = ((l_crt * (uv.1 : ℤ) : ℤ) : ZMod S₂)

lemma mem_basepointBoxFinset {h S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ : ℝ}
    {I₁ I₂ I₃ : Set ℝ} {uv : ℕ × ℕ}
    (hA : 2 ≤ A) (hB : 2 ≤ B₀)
    (hI₁ : I₁ ⊆ Set.Icc 1 16) (hI₂ : I₂ ⊆ Set.Icc 1 16) :
    uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃ ↔
      uv ∈ basepointSet h ∧
      (uv.1 : ℝ) / A ∈ I₁ ∧
      (uv.2 : ℝ) / B₀ ∈ I₂ ∧
      (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ) ∈ I₃ ∧
      S₀ ∣ uv.1 ∧
      (w_r h uv.1 uv.2 : ZMod S₂) = ((l_crt * (uv.1 : ℤ) : ℤ) : ZMod S₂) := by
  unfold basepointBoxFinset
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨h.1.1, ?_⟩, ⟨h.1.2.1, ?_⟩⟩, h⟩
    · have hu16 : (uv.1 : ℝ) / A ≤ 16 := (hI₁ h.2.1).2
      have hA_pos : 0 < A := by linarith
      rw [div_le_iff₀ hA_pos] at hu16
      exact (Nat.le_floor_iff (by linarith)).mpr hu16
    · have hv16 : (uv.2 : ℝ) / B₀ ≤ 16 := (hI₂ h.2.2.1).2
      have hB_pos : 0 < B₀ := by linarith
      rw [div_le_iff₀ hB_pos] at hv16
      exact (Nat.le_floor_iff (by linarith)).mpr hv16


private lemma memInterval_subset_Icc {strict : Bool} {a b c d : ℝ}
    (hac : c ≤ a) (hbd : b ≤ d) :
    {x : ℝ | memInterval strict a b x} ⊆ Set.Icc c d := by
  intro x hx
  change memInterval strict a b x at hx
  unfold memInterval at hx
  cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
    exact ⟨by linarith, by linarith⟩

/-- Shifted version of `lemmaK_real_box`: counts `(k, l) ∈ Icc A₁ B₁ ×ˢ Icc A₂ B₂` with
`k * (l + c) ≡ a (mod q)`. -/
private lemma lemmaK_real_box_shift {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1)
    (A₁ B₁ A₂ B₂ c : ℤ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (h1 : |((Finset.Icc A₁ B₁).card : ℝ) - R₁| ≤ 2)
    (h2 : |((Finset.Icc A₂ B₂).card : ℝ) - R₂| ≤ 2) :
    |((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * ((kl.2 + c : ℤ) : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
      (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * R₁ * R₂| ≤
    (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
      (Real.log (2 * (q : ℝ))) ^ 2 * (1 + R₁ / (q : ℝ)) * (1 + R₂ / (q : ℝ)) := by
  have hbij :
      ((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * ((kl.2 + c : ℤ) : ZMod q) = (a : ZMod q))).card =
      ((Finset.Icc A₁ B₁ ×ˢ Finset.Icc (A₂ + c) (B₂ + c)).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card := by
    refine Finset.card_bij (fun kl _ => (kl.1, kl.2 + c)) ?_ ?_ ?_
    · rintro ⟨k, l⟩ hkl
      rcases Finset.mem_filter.mp hkl with ⟨hprod, hcong⟩
      rcases Finset.mem_product.mp hprod with ⟨hk, hl⟩
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hcong⟩
    · rintro ⟨k₁, l₁⟩ _ ⟨k₂, l₂⟩ _ heq
      have h1 : k₁ = k₂ := congrArg Prod.fst heq
      have h2 : l₁ + c = l₂ + c := congrArg Prod.snd heq
      exact Prod.ext h1 (by omega)
    · rintro ⟨k, l⟩ hkl
      rcases Finset.mem_filter.mp hkl with ⟨hprod, hcong⟩
      rcases Finset.mem_product.mp hprod with ⟨hk, hl⟩
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hl2⟩
      refine ⟨(k, l - c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hk, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩, Prod.ext rfl (by ring)⟩
      simpa [sub_add_cancel] using hcong
  rw [hbij]
  have h2' : |((Finset.Icc (A₂ + c) (B₂ + c)).card : ℝ) - R₂| ≤ 2 := by
    rw [card_Icc_shift]; exact h2
  exact lemmaK_real_box hq ha A₁ B₁ (A₂ + c) (B₂ + c) hR₁ hR₂ h1 h2'

/-- Per-`(u, e)` Lemma K estimate for Case 1 (`A ≤ B₀`). -/
private lemma lemma44_case1_per_ue {h S₂ u e : ℕ} {l_crt : ℤ} {A B₀ a₂ b₂ a₃ b₃ : ℝ} {strict : Bool}
    (hA_lo : 2 ≤ A) (hB_lo : 2 ≤ B₀) (hAB : A ≤ B₀)
    (hu_lo : A ≤ (u : ℝ)) (hu_hi : (u : ℝ) ≤ 16 * A)
    (hS2_pos : 1 ≤ S₂) (he_pos : 1 ≤ e) (he_dvd : e ∣ h)
    (hcop_uh : Nat.Coprime u h) (hcop_uS2 : Nat.Coprime u S₂)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1) :
    |(((natInterval strict a₂ b₂ B₀ ×ˢ Finset.range u).filter fun vw =>
        e ∣ vw.1 ∧
        (vw.1 : ZMod u) * (vw.2 : ZMod u) = (h : ZMod u) ∧
        memInterval strict a₃ b₃ ((vw.2 : ℝ) / (u : ℝ)) ∧
        (vw.2 : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂)).card : ℝ) -
      (Nat.totient u : ℝ) / (u : ℝ) ^ 2 * (B₀ * (b₂ - a₂) / (e : ℝ)) * ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ))| ≤
    100352 * (u.divisors.card : ℝ) ^ 2 * (Real.log (2 * (u : ℝ))) ^ 2 * (B₀ / A ^ (1 / 4 : ℝ)) := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hu2 : 2 ≤ u := by exact_mod_cast (show (2 : ℝ) ≤ (u : ℝ) by linarith)
  have huR : (0 : ℝ) < (u : ℝ) := by linarith
  have heR : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS2R : (0 : ℝ) < (S₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have : NeZero u := ⟨by omega⟩
  have : NeZero S₂ := ⟨by omega⟩
  have hcop_eu : Nat.Coprime e u := Nat.Coprime.coprime_dvd_left he_dvd hcop_uh.symm
  have he_inv : (e : ZMod u) * (((e : ZMod u)⁻¹.val : ℕ) : ZMod u) = 1 := by
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one e hcop_eu]
  have hS2_inv : (S₂ : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u) = 1 := by
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one S₂ hcop_uS2.symm]
  let b₀ : ℤ := (((l_crt * (u : ℤ) : ZMod S₂).val : ℕ) : ℤ)
  let c_sh : ℤ := (((S₂ : ZMod u)⁻¹.val : ℕ) : ℤ) * b₀
  let a_mod : ℤ := (h : ℤ) * (((e : ZMod u)⁻¹.val : ℕ) : ℤ) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ℤ)
  have hb0_mod : (b₀ : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂) := by
    dsimp only [b₀]; simp
  -- Bijection `(v, w) ↦ (v / e, (w - b₀) / S₂)` into `intInterval × tInterval`.
  have hbij :
      ((natInterval strict a₂ b₂ B₀ ×ˢ Finset.range u).filter fun vw =>
        e ∣ vw.1 ∧
        (vw.1 : ZMod u) * (vw.2 : ZMod u) = (h : ZMod u) ∧
        memInterval strict a₃ b₃ ((vw.2 : ℝ) / (u : ℝ)) ∧
        (vw.2 : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂)).card =
      ((intInterval strict (a₂ * (B₀ / (e : ℝ))) (b₂ * (B₀ / (e : ℝ))) ×ˢ
          tInterval strict a₃ b₃ u S₂ b₀).filter fun kl : ℤ × ℤ =>
        (kl.1 : ZMod u) * ((kl.2 + c_sh : ℤ) : ZMod u) = (a_mod : ZMod u)).card := by
    refine Finset.card_bij (fun vw _ => (((vw.1 / e : ℕ) : ℤ), ((vw.2 : ℤ) - b₀) / (S₂ : ℤ))) ?_ ?_ ?_
    · rintro ⟨v, w⟩ hvw
      rcases Finset.mem_filter.mp hvw with ⟨hprod, hev, hmul, hwI3, hwS2⟩
      rcases Finset.mem_product.mp hprod with ⟨hvV, hwR⟩
      have hv_mem := (mem_natInterval ha₂ hab₂ hB_lo).mp hvV
      have hv_eq : (v : ℝ) = (e : ℝ) * ((v / e : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hev).symm
      have hv'_mem : (((v / e : ℕ) : ℤ)) ∈ intInterval strict (a₂ * (B₀ / (e : ℝ))) (b₂ * (B₀ / (e : ℝ))) := by
        rw [mem_intInterval]
        have hrat : ((((v / e : ℕ) : ℤ) : ℝ)) = (v : ℝ) / (e : ℝ) := by
          rw [Int.cast_natCast, hv_eq]; field_simp [heR.ne']
        rw [hrat]
        unfold memInterval at hv_mem ⊢
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_mem ⊢
        · exact ⟨by rw [le_div_iff₀ heR]; rw [le_div_iff₀ hB_pos] at hv_mem; field_simp [heR.ne']; linarith [hv_mem.1],
                 by rw [div_le_iff₀ heR]; rw [div_le_iff₀ hB_pos] at hv_mem; field_simp [heR.ne']; linarith [hv_mem.2]⟩
        · exact ⟨by rw [lt_div_iff₀ heR]; rw [lt_div_iff₀ hB_pos] at hv_mem; field_simp [heR.ne']; linarith [hv_mem.1],
                 by rw [div_lt_iff₀ heR]; rw [div_lt_iff₀ hB_pos] at hv_mem; field_simp [heR.ne']; linarith [hv_mem.2]⟩
      have hS2_dvd : (S₂ : ℤ) ∣ (w : ℤ) - b₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hb0_mod, hwS2, sub_self]
      let t : ℤ := ((w : ℤ) - b₀) / (S₂ : ℤ)
      have hw_eqZ : b₀ + (S₂ : ℤ) * t = (w : ℤ) := by
        dsimp only [t]; linarith [Int.mul_ediv_cancel' hS2_dvd]
      have ht_mem : t ∈ tInterval strict a₃ b₃ u S₂ b₀ := by
        rw [mem_tInterval ha₃ hb₃ hu2 hS2_pos, hw_eqZ]
        exact ⟨Int.natCast_nonneg w, by exact_mod_cast Finset.mem_range.mp hwR, by simpa using hwI3⟩
      have hcong : (((v / e : ℕ) : ℤ) : ZMod u) * ((t + c_sh : ℤ) : ZMod u) = (a_mod : ZMod u) := by
        have hv_mod : (v : ZMod u) = (e : ZMod u) * (((v / e : ℕ) : ℤ) : ZMod u) := by
          have : v = e * (v / e) := (Nat.mul_div_cancel' hev).symm
          conv_lhs => rw [this]
          rw [Nat.cast_mul, Int.cast_natCast]
        have hw_mod : (w : ZMod u) = (S₂ : ZMod u) * ((t + c_sh : ℤ) : ZMod u) := by
          have h1 : (w : ZMod u) = (b₀ : ZMod u) + (S₂ : ZMod u) * (t : ZMod u) := by
            have := congrArg ((↑) : ℤ → ZMod u) hw_eqZ
            simpa using this.symm
          rw [h1]
          dsimp only [c_sh]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
          calc (b₀ : ZMod u) + (S₂ : ZMod u) * (t : ZMod u)
              = (S₂ : ZMod u) * (t : ZMod u) +
                  ((S₂ : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u)) * (b₀ : ZMod u) := by
                rw [hS2_inv, one_mul]; ring
            _ = (S₂ : ZMod u) * ((t : ZMod u) + (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u) * (b₀ : ZMod u)) := by ring
        rw [hv_mod, hw_mod] at hmul
        dsimp only [a_mod]
        simp only [Int.cast_mul, Int.cast_natCast]
        calc (((v / e : ℕ) : ZMod u)) * ((t + c_sh : ℤ) : ZMod u)
            = (((e : ZMod u) * (((e : ZMod u)⁻¹.val : ℕ) : ZMod u)) *
               ((S₂ : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u))) *
              (((v / e : ℕ) : ZMod u) * ((t + c_sh : ℤ) : ZMod u)) := by
              rw [he_inv, hS2_inv, one_mul, one_mul]
          _ = (((e : ZMod u) * (((v / e : ℕ) : ℤ) : ZMod u)) *
                ((S₂ : ZMod u) * ((t + c_sh : ℤ) : ZMod u))) *
              ((((e : ZMod u)⁻¹.val : ℕ) : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u)) := by
              simp only [Int.cast_natCast]; ring
          _ = (h : ZMod u) * (((e : ZMod u)⁻¹.val : ℕ) : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u) := by
              rw [hmul]; ring
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv'_mem, ht_mem⟩, hcong⟩
    · rintro ⟨v₁, w₁⟩ h₁ ⟨v₂, w₂⟩ h₂ heq
      have hev1 : e ∣ v₁ := (Finset.mem_filter.mp h₁).2.1
      have hev2 : e ∣ v₂ := (Finset.mem_filter.mp h₂).2.1
      have hS2_1 : (S₂ : ℤ) ∣ (w₁ : ℤ) - b₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hb0_mod,
          (Finset.mem_filter.mp h₁).2.2.2.2, sub_self]
      have hS2_2 : (S₂ : ℤ) ∣ (w₂ : ℤ) - b₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hb0_mod,
          (Finset.mem_filter.mp h₂).2.2.2.2, sub_self]
      have hq1 : v₁ / e = v₂ / e := by
        have := congrArg Prod.fst heq; dsimp only at this; exact_mod_cast this
      have hq2 : ((w₁ : ℤ) - b₀) / (S₂ : ℤ) = ((w₂ : ℤ) - b₀) / (S₂ : ℤ) := congrArg Prod.snd heq
      have hv_eq : v₁ = v₂ := by
        calc v₁ = e * (v₁ / e) := (Nat.mul_div_cancel' hev1).symm
          _ = e * (v₂ / e) := by rw [hq1]
          _ = v₂ := Nat.mul_div_cancel' hev2
      have hw_eqZ : (w₁ : ℤ) = (w₂ : ℤ) := by
        have h1 := Int.mul_ediv_cancel' hS2_1
        have h2 := Int.mul_ediv_cancel' hS2_2
        rw [hq2] at h1; linarith
      exact Prod.ext hv_eq (by exact_mod_cast hw_eqZ)
    · rintro ⟨k, t⟩ hkt
      rcases Finset.mem_filter.mp hkt with ⟨hprod, hcong⟩
      rcases Finset.mem_product.mp hprod with ⟨hk_mem, ht_mem⟩
      have hk_real := mem_intInterval.mp hk_mem
      have hk_pos : 0 ≤ k := by
        have hposR : (0 : ℝ) < a₂ * (B₀ / (e : ℝ)) := by positivity
        unfold memInterval at hk_real
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk_real <;>
          exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith [hk_real.1])
      let v : ℕ := e * k.toNat
      have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_pos
      have hv_div : v / e = k.toNat := Nat.mul_div_cancel_left k.toNat (by omega)
      have hv_mem : v ∈ natInterval strict a₂ b₂ B₀ := by
        rw [mem_natInterval ha₂ hab₂ hB_lo]
        have hv_rat : (v : ℝ) / B₀ = (k : ℝ) / (B₀ / (e : ℝ)) := by
          have : (v : ℝ) = (e : ℝ) * (k : ℝ) := by
            dsimp only [v]; rw [Nat.cast_mul, ← Int.cast_natCast (k.toNat), hk_cast]
          rw [this]; field_simp [heR.ne', hB_pos.ne']
        rw [hv_rat]
        unfold memInterval at hk_real ⊢
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk_real ⊢
        · exact ⟨(le_div_iff₀ (by positivity)).mpr hk_real.1, (div_le_iff₀ (by positivity)).mpr hk_real.2⟩
        · exact ⟨(lt_div_iff₀ (by positivity)).mpr hk_real.1, (div_lt_iff₀ (by positivity)).mpr hk_real.2⟩
      have ⟨hw_nn, hw_lt, hw_I3⟩ := (mem_tInterval ha₃ hb₃ hu2 hS2_pos).mp ht_mem
      dsimp only at hw_nn hw_lt hw_I3
      let w : ℕ := (b₀ + (S₂ : ℤ) * t).toNat
      have hw_cast : (w : ℤ) = b₀ + (S₂ : ℤ) * t := Int.toNat_of_nonneg hw_nn
      have hw_range : w ∈ Finset.range u := Finset.mem_range.mpr (by omega)
      have hw_S2 : (w : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂) := by
        rw [← hb0_mod]
        have h1 : ((w : ℤ) : ZMod S₂) = ((b₀ + (S₂ : ℤ) * t : ℤ) : ZMod S₂) := congrArg _ hw_cast
        simpa using h1
      have hmul : (v : ZMod u) * (w : ZMod u) = (h : ZMod u) := by
        have hv_mod : (v : ZMod u) = (e : ZMod u) * (k : ZMod u) := by
          dsimp only [v]; rw [Nat.cast_mul, ← Int.cast_natCast (k.toNat), hk_cast]
        have hw_mod : (w : ZMod u) = (S₂ : ZMod u) * ((t + c_sh : ℤ) : ZMod u) := by
          have h1 : (w : ZMod u) = (b₀ : ZMod u) + (S₂ : ZMod u) * (t : ZMod u) := by
            have := congrArg ((↑) : ℤ → ZMod u) hw_cast
            simpa using this
          rw [h1]
          dsimp only [c_sh]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
          calc (b₀ : ZMod u) + (S₂ : ZMod u) * (t : ZMod u)
              = (S₂ : ZMod u) * (t : ZMod u) +
                  ((S₂ : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u)) * (b₀ : ZMod u) := by
                rw [hS2_inv, one_mul]; ring
            _ = (S₂ : ZMod u) * ((t : ZMod u) + (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u) * (b₀ : ZMod u)) := by ring
        rw [hv_mod, hw_mod]
        calc ((e : ZMod u) * (k : ZMod u)) * ((S₂ : ZMod u) * ((t + c_sh : ℤ) : ZMod u))
            = ((e : ZMod u) * (S₂ : ZMod u)) * ((k : ZMod u) * ((t + c_sh : ℤ) : ZMod u)) := by ring
          _ = ((e : ZMod u) * (S₂ : ZMod u)) * (a_mod : ZMod u) := by rw [hcong]
          _ = (h : ZMod u) * ((e : ZMod u) * (((e : ZMod u)⁻¹.val : ℕ) : ZMod u)) *
                ((S₂ : ZMod u) * (((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u)) := by
              dsimp only [a_mod]; simp only [Int.cast_mul, Int.cast_natCast]; ring
          _ = (h : ZMod u) := by rw [he_inv, hS2_inv, mul_one, mul_one]
      refine ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_mem, hw_range⟩,
        dvd_mul_right e k.toNat, hmul, by rwa [← hw_cast] at hw_I3, hw_S2⟩, ?_⟩
      ext
      · dsimp only; rw [hv_div, hk_cast]
      · dsimp only
        have hS2_ne : (S₂ : ℤ) ≠ 0 := by omega
        rw [hw_cast, add_sub_cancel_left, Int.mul_ediv_cancel_left t hS2_ne]
  rw [hbij]
  -- Apply `lemmaK_real_box_shift` with `q = u`.
  have ha_gcd : Int.gcd a_mod u = 1 := by
    have h1 : IsUnit (a_mod : ZMod u) := by
      dsimp only [a_mod]
      simp only [Int.cast_mul, Int.cast_natCast]
      have hu_h : IsUnit (h : ZMod u) := (ZMod.isUnit_iff_coprime h u).mpr hcop_uh.symm
      have hu_e : IsUnit ((((e : ZMod u)⁻¹.val : ℕ) : ZMod u)) := by
        rw [ZMod.natCast_zmod_val]
        exact isUnit_iff_exists_inv.mpr ⟨(e : ZMod u), by rw [mul_comm, ZMod.coe_mul_inv_eq_one e hcop_eu]⟩
      have hu_S2 : IsUnit ((((S₂ : ZMod u)⁻¹.val : ℕ) : ZMod u)) := by
        rw [ZMod.natCast_zmod_val]
        exact isUnit_iff_exists_inv.mpr ⟨(S₂ : ZMod u), by rw [mul_comm, ZMod.coe_mul_inv_eq_one S₂ hcop_uS2.symm]⟩
      exact (hu_h.mul hu_e).mul hu_S2
    have hcopZ := (ZMod.coe_int_isUnit_iff_isCoprime a_mod u).mp h1
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm] at hcopZ
    exact hcopZ
  have hcard1 : |((intInterval strict (a₂ * (B₀ / (e : ℝ))) (b₂ * (B₀ / (e : ℝ)))).card : ℝ) -
        B₀ * (b₂ - a₂) / (e : ℝ)| ≤ 2 := by
    have h_app := intInterval_card_approx (strict := strict)
      (a := a₂ * (B₀ / (e : ℝ))) (b := b₂ * (B₀ / (e : ℝ))) (by gcongr)
    have hdiff : b₂ * (B₀ / (e : ℝ)) - a₂ * (B₀ / (e : ℝ)) = B₀ * (b₂ - a₂) / (e : ℝ) := by ring
    rw [hdiff] at h_app; linarith
  have hcard2 : |((tInterval strict a₃ b₃ u S₂ b₀).card : ℝ) - (u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)| ≤ 2 :=
    tInterval_card_approx hab₃ hb₃ hu2 hS2_pos
  have hK :
      |((((intInterval strict (a₂ * (B₀ / (e : ℝ))) (b₂ * (B₀ / (e : ℝ))) ×ˢ
          tInterval strict a₃ b₃ u S₂ b₀).filter fun kl : ℤ × ℤ =>
        (kl.1 : ZMod u) * ((kl.2 + c_sh : ℤ) : ZMod u) = (a_mod : ZMod u)).card : ℕ) : ℝ) -
        (Nat.totient u : ℝ) / (u : ℝ) ^ 2 * (B₀ * (b₂ - a₂) / (e : ℝ)) * ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ))| ≤
      (9 * C_K + 16) * (u.divisors.card : ℝ) ^ 2 * (u : ℝ) ^ (3 / 4 : ℝ) *
        (Real.log (2 * (u : ℝ))) ^ 2 *
        (1 + (B₀ * (b₂ - a₂) / (e : ℝ)) / (u : ℝ)) *
        (1 + ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)) / (u : ℝ)) := by
    unfold intInterval at hcard1 ⊢
    unfold tInterval at hcard2 ⊢
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcard1 hcard2 ⊢
    · exact lemmaK_real_box_shift (by omega) ha_gcd _ _ _ _ c_sh (by positivity) (by positivity) hcard1 hcard2
    · exact lemmaK_real_box_shift (by omega) ha_gcd _ _ _ _ c_sh (by positivity) (by positivity) hcard1 hcard2
  -- Simplify error bound factors.
  have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
  have h1 : (1 : ℝ) + (B₀ * (b₂ - a₂) / (e : ℝ)) / (u : ℝ) ≤ 16 * (B₀ / A) := by
    have hL2 : b₂ - a₂ ≤ 15 := by linarith
    have hBA : (1 : ℝ) ≤ B₀ / A := (one_le_div hA_pos).mpr hAB
    have h1' : B₀ * (b₂ - a₂) / (e : ℝ) ≤ 15 * B₀ := by
      calc B₀ * (b₂ - a₂) / (e : ℝ) ≤ B₀ * (b₂ - a₂) := div_le_self (by positivity) he_ge1
        _ ≤ B₀ * 15 := mul_le_mul_of_nonneg_left hL2 hB_pos.le
        _ = 15 * B₀ := by ring
    have hdiv : (B₀ * (b₂ - a₂) / (e : ℝ)) / (u : ℝ) ≤ 15 * (B₀ / A) := by
      calc (B₀ * (b₂ - a₂) / (e : ℝ)) / (u : ℝ)
          ≤ (15 * B₀) / A := div_le_div₀ (by positivity) h1' hA_pos hu_lo
        _ = 15 * (B₀ / A) := by ring
    linarith
  have h2 : (1 : ℝ) + ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)) / (u : ℝ) ≤ 2 := by
    have hS2_ge1 : (1 : ℝ) ≤ (S₂ : ℝ) := by exact_mod_cast hS2_pos
    have hsimp : ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)) / (u : ℝ) = (b₃ - a₃) / (S₂ : ℝ) := by
      field_simp [huR.ne']
    rw [hsimp]
    have : (b₃ - a₃) / (S₂ : ℝ) ≤ 1 := (div_le_one hS2R).mpr (by linarith)
    linarith
  have hu34 : (u : ℝ) ^ (3 / 4 : ℝ) ≤ 16 * A ^ (3 / 4 : ℝ) := by
    calc (u : ℝ) ^ (3 / 4 : ℝ)
        ≤ (16 * A) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg u) hu_hi (by norm_num)
      _ = (16 : ℝ) ^ (3 / 4 : ℝ) * A ^ (3 / 4 : ℝ) := Real.mul_rpow (by norm_num) hA_pos.le
      _ ≤ 16 * A ^ (3 / 4 : ℝ) := by
          gcongr
          calc (16 : ℝ) ^ (3 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 16 := Real.rpow_one 16
  have hA_cancel : A ^ (3 / 4 : ℝ) * (B₀ / A) = B₀ / A ^ (1 / 4 : ℝ) := by
    have hAp : A ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ) = A := by
      rw [← Real.rpow_add hA_pos]; norm_num
    have hA14_ne : A ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
    field_simp [hA_pos.ne', hA14_ne]
    exact hAp
  calc |_|
      ≤ (9 * C_K + 16) * (u.divisors.card : ℝ) ^ 2 * (u : ℝ) ^ (3 / 4 : ℝ) *
          (Real.log (2 * (u : ℝ))) ^ 2 *
          (1 + (B₀ * (b₂ - a₂) / (e : ℝ)) / (u : ℝ)) *
          (1 + ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ)) / (u : ℝ)) := hK
    _ ≤ (9 * C_K + 16) * (u.divisors.card : ℝ) ^ 2 * (16 * A ^ (3 / 4 : ℝ)) *
          (Real.log (2 * (u : ℝ))) ^ 2 * (16 * (B₀ / A)) * 2 := by
        unfold C_K; gcongr
    _ = 100352 * (u.divisors.card : ℝ) ^ 2 * (Real.log (2 * (u : ℝ))) ^ 2 *
          (A ^ (3 / 4 : ℝ) * (B₀ / A)) := by unfold C_K; ring
    _ = 100352 * (u.divisors.card : ℝ) ^ 2 * (Real.log (2 * (u : ℝ))) ^ 2 * (B₀ / A ^ (1 / 4 : ℝ)) := by
        rw [hA_cancel]

/-- Helper wrapping `lemmaM_avg_one` over `natInterval strict a₁ b₁ A`. -/
private lemma lemma44_avg_one_real {ε M : ℝ}
    {h S S₀ S₂ : ℕ} {A a₁ b₁ : ℝ} {strict : Bool}
    (hA_lo : 2 ≤ A) (hA_le : A ≤ (h : ℝ))
    (hS_sqf : Squarefree S) (hS_cop : Nat.Coprime S h)
    (hS_eq : S = S₀ * S₂) (hS02 : Nat.Coprime S₀ S₂)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16)
    (hM1 : (h.divisors.card : ℝ) * (S.divisors.card : ℝ) *
      (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤ M * (h : ℝ) ^ ε)
    (hM3 : (1 : ℝ) ≤ M * (h : ℝ) ^ ε) :
    |(∑ u ∈ (natInterval strict a₁ b₁ A).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂)),
        (Nat.totient u : ℝ) / (u : ℝ)) -
      (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S| ≤
    4 * M * (h : ℝ) ^ ε := by
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by linarith
    exact_mod_cast this
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  have hS0_pos : 1 ≤ S₀ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hS_eq; omega
  let U₁ : ℕ := if strict then Nat.floor (a₁ * A) + 1 else Nat.ceil (a₁ * A)
  let U₂ : ℕ := if strict then Nat.ceil (b₁ * A) - 1 else Nat.floor (b₁ * A)
  let U_set : Finset ℕ := (natInterval strict a₁ b₁ A).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂))
  have hU_eq : U_set = (Finset.Icc U₁ U₂).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂)) := rfl
  have hcard_approx := natInterval_card_approx (strict := strict) ha₁ hab₁ hA_lo
  have hAb_nn : 0 ≤ A * (b₁ - a₁) := mul_nonneg (by linarith) (by linarith)
  by_cases hU12 : U₁ ≤ U₂
  · have hU1_ge1 : 1 ≤ U₁ := by
      have h2 : 2 ≤ a₁ * A := by nlinarith
      dsimp only [U₁]; split_ifs
      · omega
      · have : (2 : ℝ) ≤ (Nat.ceil (a₁ * A) : ℝ) := le_trans h2 (Nat.le_ceil _)
        exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil (a₁ * A) : ℝ) by linarith)
    have hU2_le : U₂ ≤ 16 * h + 2 := by
      have hbA : b₁ * A ≤ 16 * (h : ℝ) := by nlinarith
      dsimp only [U₂]; split_ifs
      · have : (Nat.ceil (b₁ * A) : ℝ) < ((16 * h + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ b₁ * A by nlinarith)]
        have hnat : Nat.ceil (b₁ * A) ≤ 16 * h + 1 := (Nat.cast_lt.mp this).le
        omega
      · have : (Nat.floor (b₁ * A) : ℝ) ≤ 16 * (h : ℝ) := (Nat.floor_le (by nlinarith)).trans hbA
        have hnat : Nat.floor (b₁ * A) ≤ 16 * h := by exact_mod_cast this
        omega
    have hlemM := lemmaM_avg_one hh1 hS_sqf hS_eq hS02 hS_cop (T := 16 * h + 2)
      (by omega) hU1_ge1 hU12 hU2_le
    have hcard_eq : ((natInterval strict a₁ b₁ A).card : ℝ) = (U₂ : ℝ) - (U₁ : ℝ) + 1 := by
      change ((Finset.Icc U₁ U₂).card : ℝ) = (U₂ : ℝ) - (U₁ : ℝ) + 1
      rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    rw [hcard_eq] at hcard_approx
    have hround_M :
        |(((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S| ≤ 1 := by
      have hrew : (((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S =
          (((U₂ : ℝ) - (U₁ : ℝ) + 1) - A * (b₁ - a₁)) * (localC h S / (S₀ : ℝ)) := by ring
      have hloc_nn : 0 ≤ localC h S / (S₀ : ℝ) := div_nonneg (localC_nonneg hh1 hS_pos) (Nat.cast_nonneg S₀)
      rw [hrew, abs_mul, abs_of_nonneg hloc_nn]
      have hloc_le : localC h S / (S₀ : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
          ((localC_le_one hh1 hS_pos).trans (by exact_mod_cast hS0_pos))
      calc |((U₂ : ℝ) - (U₁ : ℝ) + 1) - A * (b₁ - a₁)| * (localC h S / (S₀ : ℝ))
          ≤ 1 * 1 := mul_le_mul hcard_approx hloc_le hloc_nn zero_le_one
        _ = 1 := one_mul 1
    have htri := abs_add_le
      ((∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S)
      ((((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S)
    have hrew : ((∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S) +
        ((((U₂ : ℝ) - (U₁ : ℝ) + 1) / (S₀ : ℝ)) * localC h S - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S) =
        (∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S := by ring
    rw [hrew] at htri; rw [← hU_eq, C_M] at hlemM
    change |(∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S| ≤ _
    linarith
  · have hemp : Finset.Icc U₁ U₂ = ∅ := Finset.Icc_eq_empty hU12
    have hU_emp : U_set = ∅ := by rw [hU_eq, hemp]; exact Finset.filter_empty _
    have hnat_emp : (natInterval strict a₁ b₁ A).card = 0 := by
      change (Finset.Icc U₁ U₂).card = 0; rw [hemp, Finset.card_empty]
    rw [hnat_emp, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hAb_nn] at hcard_approx
    change |(∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S| ≤ _
    rw [hU_emp, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (div_nonneg hAb_nn (Nat.cast_nonneg S₀)) (localC_nonneg hh1 hS_pos))]
    have hS0_ge1 : (1 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast hS0_pos
    have hle1 : (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S ≤ 1 := by
      calc (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S
          ≤ (A * (b₁ - a₁)) * 1 := mul_le_mul (div_le_self hAb_nn hS0_ge1)
              (localC_le_one hh1 hS_pos) (localC_nonneg hh1 hS_pos) hAb_nn
        _ ≤ 1 := by linarith
    linarith

/-- Helper wrapping `lemmaM_avg_two` over `natInterval strict a₂ b₂ B₀`. -/
private lemma lemma44_avg_two_real {ε M : ℝ}
    {h S S₀ S₂ : ℕ} {B₀ a₂ b₂ : ℝ} {strict : Bool}
    (hB_lo : 2 ≤ B₀) (hB_le : B₀ ≤ (h : ℝ))
    (hS_sqf : Squarefree S) (hS_cop : Nat.Coprime S h)
    (hS_eq : S = S₀ * S₂) (hS02 : Nat.Coprime S₀ S₂)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (hM1 : (h.divisors.card : ℝ) * (S.divisors.card : ℝ) *
      (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤ M * (h : ℝ) ^ ε)
    (hM3 : (1 : ℝ) ≤ M * (h : ℝ) ^ ε) :
    |(∑ v ∈ (natInterval strict a₂ b₂ B₀).filter (fun v => Nat.Coprime v (h * S₀)),
        (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) -
      B₀ * (b₂ - a₂) * localC h S| ≤
    4 * M * (h : ℝ) ^ ε := by
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by linarith
    exact_mod_cast this
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  let V₁ : ℕ := if strict then Nat.floor (a₂ * B₀) + 1 else Nat.ceil (a₂ * B₀)
  let V₂ : ℕ := if strict then Nat.ceil (b₂ * B₀) - 1 else Nat.floor (b₂ * B₀)
  let V_set : Finset ℕ := (natInterval strict a₂ b₂ B₀).filter (fun v => Nat.Coprime v (h * S₀))
  have hV_eq : V_set = (Finset.Icc V₁ V₂).filter (fun v => Nat.Coprime v (h * S₀)) := rfl
  have hcard_approx := natInterval_card_approx (strict := strict) ha₂ hab₂ hB_lo
  have hBb_nn : 0 ≤ B₀ * (b₂ - a₂) := mul_nonneg (by linarith) (by linarith)
  by_cases hV12 : V₁ ≤ V₂
  · have hV1_ge1 : 1 ≤ V₁ := by
      have h2 : 2 ≤ a₂ * B₀ := by nlinarith
      dsimp only [V₁]; split_ifs
      · omega
      · have : (2 : ℝ) ≤ (Nat.ceil (a₂ * B₀) : ℝ) := le_trans h2 (Nat.le_ceil _)
        exact_mod_cast (show (1 : ℝ) ≤ (Nat.ceil (a₂ * B₀) : ℝ) by linarith)
    have hV2_le : V₂ ≤ 16 * h + 2 := by
      have hbB : b₂ * B₀ ≤ 16 * (h : ℝ) := by nlinarith
      dsimp only [V₂]; split_ifs
      · have : (Nat.ceil (b₂ * B₀) : ℝ) < ((16 * h + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ b₂ * B₀ by nlinarith)]
        have hnat : Nat.ceil (b₂ * B₀) ≤ 16 * h + 1 := (Nat.cast_lt.mp this).le
        omega
      · have : (Nat.floor (b₂ * B₀) : ℝ) ≤ 16 * (h : ℝ) := (Nat.floor_le (by nlinarith)).trans hbB
        have hnat : Nat.floor (b₂ * B₀) ≤ 16 * h := by exact_mod_cast this
        omega
    have hlemM := lemmaM_avg_two hh1 hS_sqf hS_eq hS02 hS_cop (T := 16 * h + 2)
      (by omega) hV1_ge1 hV12 hV2_le
    have hcard_eq : ((natInterval strict a₂ b₂ B₀).card : ℝ) = (V₂ : ℝ) - (V₁ : ℝ) + 1 := by
      change ((Finset.Icc V₁ V₂).card : ℝ) = (V₂ : ℝ) - (V₁ : ℝ) + 1
      rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    rw [hcard_eq] at hcard_approx
    have hround_M :
        |((V₂ : ℝ) - (V₁ : ℝ) + 1) * localC h S - B₀ * (b₂ - a₂) * localC h S| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (localC_nonneg hh1 hS_pos)]
      calc |((V₂ : ℝ) - (V₁ : ℝ) + 1) - B₀ * (b₂ - a₂)| * localC h S
          ≤ 1 * 1 := mul_le_mul hcard_approx (localC_le_one hh1 hS_pos) (localC_nonneg hh1 hS_pos) zero_le_one
        _ = 1 := one_mul 1
    have htri := abs_add_le
      ((∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) - ((V₂ : ℝ) - (V₁ : ℝ) + 1) * localC h S)
      (((V₂ : ℝ) - (V₁ : ℝ) + 1) * localC h S - B₀ * (b₂ - a₂) * localC h S)
    have hrew : ((∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) - ((V₂ : ℝ) - (V₁ : ℝ) + 1) * localC h S) +
        (((V₂ : ℝ) - (V₁ : ℝ) + 1) * localC h S - B₀ * (b₂ - a₂) * localC h S) =
        (∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) - B₀ * (b₂ - a₂) * localC h S := by ring
    rw [hrew] at htri; rw [← hV_eq, C_M] at hlemM
    change |(∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) - B₀ * (b₂ - a₂) * localC h S| ≤ _
    linarith
  · have hemp : Finset.Icc V₁ V₂ = ∅ := Finset.Icc_eq_empty hV12
    have hV_emp : V_set = ∅ := by rw [hV_eq, hemp]; exact Finset.filter_empty _
    have hnat_emp : (natInterval strict a₂ b₂ B₀).card = 0 := by
      change (Finset.Icc V₁ V₂).card = 0; rw [hemp, Finset.card_empty]
    rw [hnat_emp, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hBb_nn] at hcard_approx
    change |(∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) - B₀ * (b₂ - a₂) * localC h S| ≤ _
    rw [hV_emp, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg hBb_nn (localC_nonneg hh1 hS_pos))]
    have hle1 : B₀ * (b₂ - a₂) * localC h S ≤ 1 := by
      calc B₀ * (b₂ - a₂) * localC h S
          ≤ 1 * 1 := mul_le_mul hcard_approx (localC_le_one hh1 hS_pos) (localC_nonneg hh1 hS_pos) zero_le_one
        _ = 1 := one_mul 1
    linarith

/-- Case 1 of Lemma 4.4' (`A ≤ B₀`), for `strict = false` (`Icc`) or `strict = true` (`Ioo`). -/
private lemma lemma44_case1 {ε M : ℝ} (hM_pos : 0 < M)
    {h S S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} {strict : Bool}
    (hA_lo : 2 ≤ A) (hB_lo : 2 ≤ B₀) (hA_le : A ≤ (h : ℝ)) (_hB_le : B₀ ≤ (h : ℝ))
    (hAB : A ≤ B₀)
    (hS_sqf : Squarefree S) (_hS_le : S ≤ h) (hS_cop : Nat.Coprime S h)
    (hS_eq : S = S₀ * S₂) (hS02 : Nat.Coprime S₀ S₂)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1)
    (hM_bd : ∀ q : ℕ, 1 ≤ q → q ≤ 16 * h ^ 2 →
      (h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 ≤ M * (h : ℝ) ^ ε ∧
      (h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤ M * (h : ℝ) ^ ε ∧
      (1 : ℝ) ≤ M * (h : ℝ) ^ ε) :
    let I₁ := {x : ℝ | memInterval strict a₁ b₁ x}
    let I₂ := {x : ℝ | memInterval strict a₂ b₂ x}
    let I₃ := {x : ℝ | memInterval strict a₃ b₃ x}
    |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) -
      kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
        ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
    2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / A ^ (1 / 4 : ℝ) := by
  intro I₁ I₂ I₃
  have hh2 : 2 ≤ h := by
    have : (2 : ℝ) ≤ (h : ℝ) := le_trans hA_lo hA_le
    exact_mod_cast this
  have hh1 : 1 ≤ h := by omega
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  have hS0_pos : 1 ≤ S₀ := by
    by_contra h0; push Not at h0
    have : S₀ = 0 := by omega
    rw [this, zero_mul] at hS_eq; omega
  have hS2_pos : 1 ≤ S₂ := by
    by_contra h0; push Not at h0
    have : S₂ = 0 := by omega
    rw [this, mul_zero] at hS_eq; omega
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hI₁_sub : I₁ ⊆ Set.Icc 1 16 := memInterval_subset_Icc ha₁ hb₁
  have hI₂_sub : I₂ ⊆ Set.Icc 1 16 := memInterval_subset_Icc ha₂ hb₂
  let U_set := (natInterval strict a₁ b₁ A).filter (fun u => S₀ ∣ u ∧ Nat.Coprime u (h * S₂))
  let V_set := natInterval strict a₂ b₂ B₀
  let count_ue : ℕ → ℕ → ℝ := fun u e =>
    (((V_set ×ˢ Finset.range u).filter fun vw =>
        e ∣ vw.1 ∧
        (vw.1 : ZMod u) * (vw.2 : ZMod u) = (h : ZMod u) ∧
        memInterval strict a₃ b₃ ((vw.2 : ℝ) / (u : ℝ)) ∧
        (vw.2 : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂)).card : ℝ)
  -- Step 1: Decompose `N_box = ∑ u ∈ U_set, ∑ e ∈ h.divisors, mob e * count_ue u e`.
  have hdecomp :
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) =
      ∑ u ∈ U_set, ∑ e ∈ h.divisors, mob e * count_ue u e := by
    have hmaps : ∀ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃, uv.1 ∈ U_set := by
      intro uv huv
      rw [mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub] at huv
      refine Finset.mem_filter.mpr ⟨(mem_natInterval ha₁ hab₁ hA_lo).mpr huv.2.1, huv.2.2.2.2.1, ?_⟩
      have hcop_uh : Nat.Coprime uv.1 h := Nat.Coprime.coprime_mul_right huv.1.2.2.2
      have hcop_uS2 : Nat.Coprime uv.1 S₂ :=
        lemmaP_coprime_u_S2 huv.1 (by simpa [Int.cast_mul, Int.cast_natCast] using huv.2.2.2.2.2)
      exact hcop_uh.mul_right hcop_uS2
    have hcard_sum : ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) =
        ∑ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃, (1 : ℝ) := by simp
    rw [hcard_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_mem := Finset.mem_filter.mp hu
    have hu_nat : memInterval strict a₁ b₁ ((u : ℝ) / A) := (mem_natInterval ha₁ hab₁ hA_lo).mp hu_mem.1
    have hu2 : 2 ≤ u := by
      have h1 : 1 ≤ (u : ℝ) / A := (hI₁_sub hu_nat).1
      rw [le_div_iff₀ hA_pos] at h1
      exact_mod_cast (show (2 : ℝ) ≤ (u : ℝ) by linarith)
    have hS0u : S₀ ∣ u := hu_mem.2.1
    have hcop_uh : Nat.Coprime u h := (Nat.Coprime.coprime_mul_right hu_mem.2.2.symm).symm
    let P_vw : ℕ × ℕ → Prop := fun vw =>
      (vw.1 : ZMod u) * (vw.2 : ZMod u) = (h : ZMod u) ∧
      memInterval strict a₃ b₃ ((vw.2 : ℝ) / (u : ℝ)) ∧
      (vw.2 : ZMod S₂) = ((l_crt * (u : ℤ) : ℤ) : ZMod S₂)
    -- Step 1a: Fiber bijection via `lemmaP_bij_fixed_u`.
    have hfib_card :
        ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).filter (fun uv => uv.1 = u)).card =
        ((V_set ×ˢ Finset.range u).filter fun vw => P_vw vw ∧ Nat.Coprime vw.1 h).card := by
      have hbij := lemmaP_bij_fixed_u hu2 hcop_uh
      refine Finset.card_bij (fun uv _ => (uv.2, w_r h u uv.2)) ?_ ?_ ?_
      · intro uv huv
        rcases Finset.mem_filter.mp huv with ⟨hmem, hu_eq⟩
        rw [mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub] at hmem
        subst hu_eq
        have hv_cop : Nat.Coprime uv.2 (uv.1 * h) :=
          hmem.1.2.2.1.symm.mul_right (Nat.Coprime.coprime_mul_left hmem.1.2.2.2)
        have hmap := hbij.1 ⟨hmem.1.2.1, hv_cop⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(mem_natInterval ha₂ hab₂ hB_lo).mpr hmem.2.2.1, Finset.mem_range.mpr hmap.2.2.1⟩,
          ⟨hmap.2.2.2, hmem.2.2.2.1, hmem.2.2.2.2.2⟩, hmap.2.1⟩
      · intro uv₁ h₁ uv₂ h₂ heq
        exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
          (congrArg Prod.fst heq)
      · rintro ⟨v, w⟩ hvw
        rcases Finset.mem_filter.mp hvw with ⟨hprod, ⟨hmul, hwI3, hwS2⟩, hcop_vh⟩
        rcases Finset.mem_product.mp hprod with ⟨hvV, hwR⟩
        have hv_mem : memInterval strict a₂ b₂ ((v : ℝ) / B₀) := (mem_natInterval ha₂ hab₂ hB_lo).mp hvV
        have hv1 : 1 ≤ v := by
          have h1 : 1 ≤ (v : ℝ) / B₀ := (hI₂_sub hv_mem).1
          rw [le_div_iff₀ hB_pos] at h1
          exact_mod_cast (show (1 : ℝ) ≤ (v : ℝ) by linarith)
        obtain ⟨v', ⟨_, hcop_v'⟩, hv'_eq⟩ := hbij.2.2 ⟨hv1, hcop_vh, Finset.mem_range.mp hwR, hmul⟩
        have hv_eq : v' = v := congrArg Prod.fst hv'_eq
        have hw_eq : w_r h u v = w := by rw [← hv_eq]; exact congrArg Prod.snd hv'_eq
        have hcop_uv : Nat.Coprime u v := by
          rw [← hv_eq]; exact (Nat.Coprime.coprime_mul_right hcop_v'.symm)
        have huv_bp : (u, v) ∈ basepointSet h := ⟨hu2, hv1, hcop_uv, hcop_uh.mul_left hcop_vh⟩
        refine ⟨(u, v), Finset.mem_filter.mpr ⟨(mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub).mpr
          ⟨huv_bp, hu_nat, hv_mem, hw_eq.symm ▸ hwI3, hS0u, hw_eq.symm ▸ hwS2⟩, rfl⟩,
          Prod.ext rfl hw_eq⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfib_card]
    -- Step 1b: Expand `Nat.Coprime vw.1 h` via `sum_mob_dvd_coprime`.
    have hboole :
        ((((V_set ×ˢ Finset.range u).filter fun vw => P_vw vw ∧ Nat.Coprime vw.1 h).card : ℕ) : ℝ) =
        ∑ vw ∈ V_set ×ˢ Finset.range u,
          ∑ e ∈ h.divisors, if e ∣ vw.1 ∧ P_vw vw then mob e else 0 := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun vw _ => ?_
      by_cases hp : P_vw vw
      · simp only [hp, and_true, true_and]
        exact (sum_mob_dvd_coprime hh1).symm
      · simp only [hp, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [hboole, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: Apply `lemma44_case1_per_ue` and sum over `e ∈ h.divisors`, then over `u ∈ U_set`.
  let coeff : ℝ := ((Nat.totient h : ℝ) / (h : ℝ)) * (B₀ * (b₂ - a₂) * (b₃ - a₃) / (S₂ : ℝ))
  have hper_u : ∀ u ∈ U_set,
      |(∑ e ∈ h.divisors, mob e * count_ue u e) - ((Nat.totient u : ℝ) / (u : ℝ)) * coeff| ≤
      100352 * M * (h : ℝ) ^ ε * (B₀ / A ^ (1 / 4 : ℝ)) := by
    intro u hu
    have hu_mem := Finset.mem_filter.mp hu
    have hu_nat : memInterval strict a₁ b₁ ((u : ℝ) / A) := (mem_natInterval ha₁ hab₁ hA_lo).mp hu_mem.1
    have hu_lo : A ≤ (u : ℝ) := by
      have := (hI₁_sub hu_nat).1; rw [le_div_iff₀ hA_pos] at this; linarith
    have hu_hi : (u : ℝ) ≤ 16 * A := by
      have := (hI₁_sub hu_nat).2; rw [div_le_iff₀ hA_pos] at this; linarith
    have hu2 : 2 ≤ u := by exact_mod_cast (show (2 : ℝ) ≤ (u : ℝ) by linarith)
    have hu_le_16h2 : u ≤ 16 * h ^ 2 := by
      have : (u : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by nlinarith
      exact_mod_cast this
    have hcop_uh : Nat.Coprime u h := (Nat.Coprime.coprime_mul_right hu_mem.2.2.symm).symm
    have hcop_uS2 : Nat.Coprime u S₂ := (Nat.Coprime.coprime_mul_left hu_mem.2.2.symm).symm
    have hmain_sum :
        ((Nat.totient u : ℝ) / (u : ℝ)) * coeff =
        ∑ e ∈ h.divisors, mob e * ((Nat.totient u : ℝ) / (u : ℝ) ^ 2 *
          (B₀ * (b₂ - a₂) / (e : ℝ)) * ((u : ℝ) * (b₃ - a₃) / (S₂ : ℝ))) := by
      dsimp only [coeff]
      rw [← sum_mob_div_eq_totient_div hh1, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
      have hS2R : (S₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [huR, heR, hS2R]
    rw [hmain_sum, ← Finset.sum_sub_distrib]
    have hM_u := (hM_bd u (by omega) hu_le_16h2).1
    calc |∑ e ∈ h.divisors, _|
        ≤ ∑ e ∈ h.divisors, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ h.divisors, (100352 * (u.divisors.card : ℝ) ^ 2 *
            (Real.log (2 * (u : ℝ))) ^ 2 * (B₀ / A ^ (1 / 4 : ℝ))) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [← mul_sub, abs_mul]
          have hK := lemma44_case1_per_ue (strict := strict) (l_crt := l_crt)
            hA_lo hB_lo hAB hu_lo hu_hi hS2_pos (Nat.pos_of_mem_divisors he)
            (Nat.dvd_of_mem_divisors he) hcop_uh hcop_uS2 ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
          calc |mob e| * |count_ue u e - _|
              ≤ 1 * (100352 * (u.divisors.card : ℝ) ^ 2 *
                  (Real.log (2 * (u : ℝ))) ^ 2 * (B₀ / A ^ (1 / 4 : ℝ))) :=
                mul_le_mul (abs_mob_le_one e) hK (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = 100352 * ((h.divisors.card : ℝ) * (u.divisors.card : ℝ) ^ 2 * (Real.log (2 * (u : ℝ))) ^ 2) *
            (B₀ / A ^ (1 / 4 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 100352 * (M * (h : ℝ) ^ ε) * (B₀ / A ^ (1 / 4 : ℝ)) := by gcongr
      _ = 100352 * M * (h : ℝ) ^ ε * (B₀ / A ^ (1 / 4 : ℝ)) := by ring
  have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hcoeff_le : coeff ≤ 15 * B₀ := by
    dsimp only [coeff]
    have hphi : (Nat.totient h : ℝ) / (h : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le h)
    have hS2_ge1 : (1 : ℝ) ≤ (S₂ : ℝ) := by exact_mod_cast hS2_pos
    have h1 : B₀ * (b₂ - a₂) * (b₃ - a₃) / (S₂ : ℝ) ≤ 15 * B₀ := by
      calc B₀ * (b₂ - a₂) * (b₃ - a₃) / (S₂ : ℝ)
          ≤ B₀ * (b₂ - a₂) * (b₃ - a₃) := div_le_self (by positivity) hS2_ge1
        _ ≤ B₀ * 15 * 1 := by
            have h2 : b₂ - a₂ ≤ 15 := by linarith
            have h3 : b₃ - a₃ ≤ 1 := by linarith
            gcongr
        _ = 15 * B₀ := by ring
    calc ((Nat.totient h : ℝ) / (h : ℝ)) * (B₀ * (b₂ - a₂) * (b₃ - a₃) / (S₂ : ℝ))
        ≤ 1 * (15 * B₀) := mul_le_mul hphi h1 (by positivity) zero_le_one
      _ = 15 * B₀ := one_mul _
  have hU_card_le : (U_set.card : ℝ) ≤ 16 * A := by
    calc (U_set.card : ℝ) ≤ ((natInterval strict a₁ b₁ A).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 16 * A := natInterval_card_le_16 ha₁ hab₁ hb₁ hA_lo
  have hsum_K_err :
      |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) -
        (∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) * coeff| ≤
      1605632 * M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) := by
    rw [hdecomp, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ U_set, _|
        ≤ ∑ u ∈ U_set, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ U_set, (100352 * M * (h : ℝ) ^ ε * (B₀ / A ^ (1 / 4 : ℝ))) :=
          Finset.sum_le_sum hper_u
      _ = (U_set.card : ℝ) * (100352 * M * (h : ℝ) ^ ε * (B₀ / A ^ (1 / 4 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * A) * (100352 * M * (h : ℝ) ^ ε * (B₀ / A ^ (1 / 4 : ℝ))) := by gcongr
      _ = 1605632 * M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) := by ring
  -- Step 3: Apply `lemmaM_avg_one` via `lemma44_avg_one_real`.
  have hM_avg :
      |(∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S| ≤
      4 * M * (h : ℝ) ^ ε :=
    lemma44_avg_one_real (strict := strict) hA_lo hA_le hS_sqf hS_cop hS_eq hS02
      ha₁ hab₁ hb₁ (hM_bd 1 le_rfl (by nlinarith)).2.1 (hM_bd 1 le_rfl (by nlinarith)).2.2
  -- Step 4: Combine and divide by `A * B₀`.
  have hmain_id :
      ((A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff) / (A * B₀) =
      kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
        ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
    have hloc := localC_identity hh1 hS_sqf hS_cop
    have hS_R : (S : ℝ) = (S₀ : ℝ) * (S₂ : ℝ) := by exact_mod_cast hS_eq
    rw [hS_R] at hloc
    dsimp only [coeff]
    have hS0_ne : (S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hS2_ne : (S₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : ((A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S *
        (((Nat.totient h : ℝ) / (h : ℝ)) * (B₀ * (b₂ - a₂) * (b₃ - a₃) / (S₂ : ℝ)))) / (A * B₀) =
        (((Nat.totient h : ℝ) / (h : ℝ)) * (localC h S / ((S₀ : ℝ) * (S₂ : ℝ)))) *
          (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) := by
      field_simp [hA_pos.ne', hB_pos.ne', hS0_ne, hS2_ne]
    rw [hrew, hloc]; ring
  have htot_num :
      |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) -
        (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff| ≤
      2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / A ^ (1 / 4 : ℝ) := by
    have htri := abs_add_le
      (((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) -
        (∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) * coeff)
      ((∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) * coeff -
        (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff)
    have hrew : (((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) -
        (∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) * coeff) +
        ((∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) * coeff -
          (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff) =
        ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) -
          (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff := by ring
    rw [hrew] at htri
    have h2 : |(∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) * coeff -
        (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff| ≤
        60 * M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hcoeff_nn]
      have hA14_le : A ^ (1 / 4 : ℝ) ≤ A := by
        calc A ^ (1 / 4 : ℝ) ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = A := Real.rpow_one A
      have hB_le_ratio : B₀ ≤ (A * B₀) / A ^ (1 / 4 : ℝ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hA_pos _)]
        have := mul_le_mul_of_nonneg_left hA14_le hB_pos.le
        linarith
      calc |(∑ u ∈ U_set, (Nat.totient u : ℝ) / (u : ℝ)) - (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S| * coeff
          ≤ (4 * M * (h : ℝ) ^ ε) * (15 * B₀) := mul_le_mul hM_avg hcoeff_le hcoeff_nn (by positivity)
        _ = 60 * M * (h : ℝ) ^ ε * B₀ := by ring
        _ ≤ 60 * M * (h : ℝ) ^ ε * ((A * B₀) / A ^ (1 / 4 : ℝ)) := by gcongr
        _ = 60 * M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) := by ring
    have hS34_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hS_pos) (by norm_num)
    have hbase_nn : 0 ≤ M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) := by positivity
    have hsum_le : 1605632 * M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) +
        60 * M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ) =
        1605692 * (M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ)) := by ring
    calc |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) -
            (A * (b₁ - a₁) / (S₀ : ℝ)) * localC h S * coeff|
        ≤ 1605692 * (M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ)) := by linarith
      _ ≤ 2000000 * ((S : ℝ) ^ (3 / 4 : ℝ) * (M * (h : ℝ) ^ ε * (A * B₀) / A ^ (1 / 4 : ℝ))) := by
          have := mul_le_mul_of_nonneg_right hS34_ge1 hbase_nn
          linarith
      _ = 2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / A ^ (1 / 4 : ℝ) := by ring
  rw [← hmain_id, ← sub_div, abs_div, abs_of_pos (mul_pos hA_pos hB_pos)]
  calc |_| / (A * B₀)
      ≤ (2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / A ^ (1 / 4 : ℝ)) / (A * B₀) :=
        div_le_div_of_nonneg_right htot_num (mul_pos hA_pos hB_pos).le
    _ = 2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / A ^ (1 / 4 : ℝ) := by
        have hAB_ne : A * B₀ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
        field_simp [hAB_ne]

/-- Per-`(v, e)` Lemma K estimate for Case 2 (`B₀ < A`). -/
private lemma lemma44_case2_per_ve {h S S₀ S₂ v e : ℕ} {l_crt : ℤ} {A B₀ a₁ b₁ k_a k_b u_star : ℝ}
    {strict strict_k : Bool}
    (hA_lo : 2 ≤ A) (hB_lo : 2 ≤ B₀)
    (hv_lo : B₀ ≤ (v : ℝ)) (hv_hi : (v : ℝ) ≤ 16 * B₀)
    (hS_eq : S = S₀ * S₂) (hS0_pos : 1 ≤ S₀) (hS2_pos : 1 ≤ S₂)
    (he_pos : 1 ≤ e) (he_dvd : e ∣ h)
    (hS_cop : Nat.Coprime S h) (hS02 : Nat.Coprime S₀ S₂)
    (hcop_vh : Nat.Coprime v h) (hcop_vS0 : Nat.Coprime v S₀)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16)
    (hka_le : k_a ≤ k_b) (hk_len : k_b - k_a ≤ 16) :
    let q : ℕ := S₂ * v
    let K_int := intInterval strict_k ((v : ℝ) * k_a - (h : ℝ) / u_star) ((v : ℝ) * k_b - (h : ℝ) / u_star)
    |(((natInterval strict a₁ b₁ A ×ˢ K_int).filter fun uk =>
        (S₀ * e) ∣ uk.1 ∧
        (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod q) = ((-(h : ℤ) : ℤ) : ZMod q)).card : ℝ) -
      (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) * ((v : ℝ) * (k_b - k_a))| ≤
    3332 * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
      (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ)) := by
  intro q K_int
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hv1 : 1 ≤ v := by exact_mod_cast (show (1 : ℝ) ≤ (v : ℝ) by linarith)
  have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS0e_pos : 1 ≤ S₀ * e := Nat.mul_pos (by omega) (by omega)
  have hS0eR : (0 : ℝ) < ((S₀ * e : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have : NeZero q := ⟨by omega⟩
  have hcop_S0e_q : Nat.Coprime (S₀ * e) q := by
    have hcop_S0_q : Nat.Coprime S₀ q := hS02.mul_right hcop_vS0.symm
    have hcop_e_S2 : Nat.Coprime e S₂ :=
      Nat.Coprime.coprime_dvd_left he_dvd
        (Nat.Coprime.coprime_dvd_right ⟨S₀, by rw [mul_comm]; exact hS_eq⟩ hS_cop.symm)
    have hcop_e_v : Nat.Coprime e v := Nat.Coprime.coprime_dvd_left he_dvd hcop_vh.symm
    exact hcop_S0_q.mul_left (hcop_e_S2.mul_right hcop_e_v)
  have hcop_hq : Nat.Coprime h q :=
    (Nat.Coprime.coprime_dvd_right ⟨S₀, by rw [mul_comm]; exact hS_eq⟩ hS_cop.symm).mul_right hcop_vh.symm
  let c_inv : ℕ := (((S₀ * e : ℕ) : ZMod q)⁻¹).val
  have hS0e_inv : ((S₀ * e : ℕ) : ZMod q) * (c_inv : ZMod q) = 1 := by
    dsimp only [c_inv]
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one (S₀ * e) hcop_S0e_q]
  let a_mod : ℤ := -(h : ℤ) * (c_inv : ℤ)
  -- Bijection `(u, k) ↦ (u / (S₀ e), k)` into `intInterval × K_int` with shift `-l_crt * v`.
  have hbij :
      ((natInterval strict a₁ b₁ A ×ˢ K_int).filter fun uk =>
        (S₀ * e) ∣ uk.1 ∧
        (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod q) = ((-(h : ℤ) : ℤ) : ZMod q)).card =
      ((intInterval strict (a₁ * (A / ((S₀ * e : ℕ) : ℝ))) (b₁ * (A / ((S₀ * e : ℕ) : ℝ))) ×ˢ K_int).filter
        fun kl : ℤ × ℤ => (kl.1 : ZMod q) * ((kl.2 + (-l_crt * (v : ℤ)) : ℤ) : ZMod q) = (a_mod : ZMod q)).card := by
    refine Finset.card_bij (fun uk _ => (((uk.1 / (S₀ * e) : ℕ) : ℤ), uk.2)) ?_ ?_ ?_
    · rintro ⟨u, k⟩ huk
      rcases Finset.mem_filter.mp huk with ⟨hprod, hdvd, hcong⟩
      rcases Finset.mem_product.mp hprod with ⟨huU, hkK⟩
      have hu_mem := (mem_natInterval ha₁ hab₁ hA_lo).mp huU
      have hu_eq : (u : ℝ) = ((S₀ * e : ℕ) : ℝ) * ((u / (S₀ * e) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      have hu''_mem : (((u / (S₀ * e) : ℕ) : ℤ)) ∈
          intInterval strict (a₁ * (A / ((S₀ * e : ℕ) : ℝ))) (b₁ * (A / ((S₀ * e : ℕ) : ℝ))) := by
        rw [mem_intInterval]
        have hrat : ((((u / (S₀ * e) : ℕ) : ℤ) : ℝ)) = (u : ℝ) / ((S₀ * e : ℕ) : ℝ) := by
          rw [Int.cast_natCast, hu_eq]; field_simp [hS0eR.ne']
        rw [hrat]
        unfold memInterval at hu_mem ⊢
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_mem ⊢
        · exact ⟨by rw [le_div_iff₀ hS0eR]; rw [le_div_iff₀ hA_pos] at hu_mem; field_simp [hS0eR.ne']; linarith [hu_mem.1],
                 by rw [div_le_iff₀ hS0eR]; rw [div_le_iff₀ hA_pos] at hu_mem; field_simp [hS0eR.ne']; linarith [hu_mem.2]⟩
        · exact ⟨by rw [lt_div_iff₀ hS0eR]; rw [lt_div_iff₀ hA_pos] at hu_mem; field_simp [hS0eR.ne']; linarith [hu_mem.1],
                 by rw [div_lt_iff₀ hS0eR]; rw [div_lt_iff₀ hA_pos] at hu_mem; field_simp [hS0eR.ne']; linarith [hu_mem.2]⟩
      have hcong' : (((u / (S₀ * e) : ℕ) : ℤ) : ZMod q) * ((k + (-l_crt * (v : ℤ)) : ℤ) : ZMod q) = (a_mod : ZMod q) := by
        have hu_mod : ((u : ℤ) : ZMod q) = ((S₀ * e : ℕ) : ZMod q) * (((u / (S₀ * e) : ℕ) : ℤ) : ZMod q) := by
          have : u = (S₀ * e) * (u / (S₀ * e)) := (Nat.mul_div_cancel' hdvd).symm
          conv_lhs => rw [this]
          rw [Int.cast_natCast, Nat.cast_mul, Int.cast_natCast]
        have hk_sub : k + (-l_crt * (v : ℤ)) = k - l_crt * (v : ℤ) := by ring
        rw [hk_sub]
        have hcong2 : ((S₀ * e : ℕ) : ZMod q) * ((((u / (S₀ * e) : ℕ) : ℤ) : ZMod q) *
            ((k - l_crt * (v : ℤ) : ℤ) : ZMod q)) = -(h : ZMod q) := by
          have h3 : ((u : ℤ) : ZMod q) * ((k - l_crt * (v : ℤ) : ℤ) : ZMod q) = -(h : ZMod q) := by
            simpa [Int.cast_mul, Int.cast_neg] using hcong
          rw [hu_mod] at h3
          linear_combination h3
        dsimp only [a_mod]
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        calc (((u / (S₀ * e) : ℕ) : ZMod q)) * ((k - l_crt * (v : ℤ) : ℤ) : ZMod q)
            = (((S₀ * e : ℕ) : ZMod q) * (c_inv : ZMod q)) *
              ((((u / (S₀ * e) : ℕ) : ℤ) : ZMod q) * ((k - l_crt * (v : ℤ) : ℤ) : ZMod q)) := by
              rw [hS0e_inv, one_mul, Int.cast_natCast]
          _ = (((S₀ * e : ℕ) : ZMod q) * ((((u / (S₀ * e) : ℕ) : ℤ) : ZMod q) *
                ((k - l_crt * (v : ℤ) : ℤ) : ZMod q))) * (c_inv : ZMod q) := by ring
          _ = -(h : ZMod q) * (c_inv : ZMod q) := by rw [hcong2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu''_mem, hkK⟩, hcong'⟩
    · rintro ⟨u₁, k₁⟩ h₁ ⟨u₂, k₂⟩ h₂ heq
      have hd1 : S₀ * e ∣ u₁ := (Finset.mem_filter.mp h₁).2.1
      have hd2 : S₀ * e ∣ u₂ := (Finset.mem_filter.mp h₂).2.1
      have hq1 : u₁ / (S₀ * e) = u₂ / (S₀ * e) := by
        have := congrArg Prod.fst heq; dsimp only at this; exact_mod_cast this
      have hk_eq : k₁ = k₂ := congrArg Prod.snd heq
      have hu_eq : u₁ = u₂ := by
        calc u₁ = (S₀ * e) * (u₁ / (S₀ * e)) := (Nat.mul_div_cancel' hd1).symm
          _ = (S₀ * e) * (u₂ / (S₀ * e)) := by rw [hq1]
          _ = u₂ := Nat.mul_div_cancel' hd2
      exact Prod.ext hu_eq hk_eq
    · rintro ⟨m, k⟩ hmk
      rcases Finset.mem_filter.mp hmk with ⟨hprod, hcong⟩
      rcases Finset.mem_product.mp hprod with ⟨hm_mem, hkK⟩
      have hm_real := mem_intInterval.mp hm_mem
      have hm_nn : 0 ≤ m := by
        have hposR : (0 : ℝ) < a₁ * (A / ((S₀ * e : ℕ) : ℝ)) := by positivity
        unfold memInterval at hm_real
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm_real <;>
          exact_mod_cast (show (0 : ℝ) ≤ (m : ℝ) by linarith [hm_real.1])
      let u : ℕ := (S₀ * e) * m.toNat
      have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
      have hu_div : u / (S₀ * e) = m.toNat := Nat.mul_div_cancel_left m.toNat (by omega)
      have huU : u ∈ natInterval strict a₁ b₁ A := by
        rw [mem_natInterval ha₁ hab₁ hA_lo]
        have hu_rat : (u : ℝ) / A = (m : ℝ) / (A / ((S₀ * e : ℕ) : ℝ)) := by
          have : (u : ℝ) = ((S₀ * e : ℕ) : ℝ) * (m : ℝ) := by
            dsimp only [u]; rw [Nat.cast_mul, ← Int.cast_natCast (m.toNat), hm_cast]
          rw [this]; field_simp [hS0eR.ne', hA_pos.ne']
        rw [hu_rat]
        unfold memInterval at hm_real ⊢
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm_real ⊢
        · exact ⟨(le_div_iff₀ (by positivity)).mpr hm_real.1, (div_le_iff₀ (by positivity)).mpr hm_real.2⟩
        · exact ⟨(lt_div_iff₀ (by positivity)).mpr hm_real.1, (div_lt_iff₀ (by positivity)).mpr hm_real.2⟩
      have hcong' : (((u : ℤ) * (k - l_crt * (v : ℤ)) : ℤ) : ZMod q) = ((-(h : ℤ) : ℤ) : ZMod q) := by
        have hu_mod : ((u : ℤ) : ZMod q) = ((S₀ * e : ℕ) : ZMod q) * (m : ZMod q) := by
          dsimp only [u]; rw [Int.cast_natCast, Nat.cast_mul, ← Int.cast_natCast (m.toNat), hm_cast]
        have hk_sub : k - l_crt * (v : ℤ) = k + (-l_crt * (v : ℤ)) := by ring
        rw [hk_sub, Int.cast_mul, hu_mod]
        calc ((S₀ * e : ℕ) : ZMod q) * (m : ZMod q) * ((k + (-l_crt * (v : ℤ)) : ℤ) : ZMod q)
            = ((S₀ * e : ℕ) : ZMod q) * ((m : ZMod q) * ((k + (-l_crt * (v : ℤ)) : ℤ) : ZMod q)) := by ring
          _ = ((S₀ * e : ℕ) : ZMod q) * (a_mod : ZMod q) := by rw [hcong]
          _ = -(h : ZMod q) * (((S₀ * e : ℕ) : ZMod q) * (c_inv : ZMod q)) := by
              dsimp only [a_mod]; simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]; ring
          _ = ((-(h : ℤ) : ℤ) : ZMod q) := by rw [hS0e_inv, mul_one]; simp
      refine ⟨(u, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hkK⟩,
        dvd_mul_right (S₀ * e) m.toNat, hcong'⟩, Prod.ext (by dsimp only; rw [hu_div, hm_cast]) rfl⟩
  rw [hbij]
  -- Apply `lemmaK_real_box_shift` with `q = S₂ * v`.
  have ha_gcd : Int.gcd a_mod q = 1 := by
    have h1 : IsUnit (a_mod : ZMod q) := by
      dsimp only [a_mod]
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      have hu_h : IsUnit (-(h : ZMod q)) := ((ZMod.isUnit_iff_coprime h q).mpr hcop_hq).neg
      have hu_inv : IsUnit (c_inv : ZMod q) :=
        isUnit_iff_exists_inv.mpr ⟨((S₀ * e : ℕ) : ZMod q), by rw [mul_comm, hS0e_inv]⟩
      exact hu_h.mul hu_inv
    have hcopZ := (ZMod.coe_int_isUnit_iff_isCoprime a_mod q).mp h1
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm] at hcopZ
    exact hcopZ
  have hcard1 : |((intInterval strict (a₁ * (A / ((S₀ * e : ℕ) : ℝ))) (b₁ * (A / ((S₀ * e : ℕ) : ℝ)))).card : ℝ) -
        A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)| ≤ 2 := by
    have h_app := intInterval_card_approx (strict := strict)
      (a := a₁ * (A / ((S₀ * e : ℕ) : ℝ))) (b := b₁ * (A / ((S₀ * e : ℕ) : ℝ))) (by gcongr)
    have hdiff : b₁ * (A / ((S₀ * e : ℕ) : ℝ)) - a₁ * (A / ((S₀ * e : ℕ) : ℝ)) =
        A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ) := by ring
    rw [hdiff] at h_app; linarith
  have hcard2 : |(K_int.card : ℝ) - (v : ℝ) * (k_b - k_a)| ≤ 2 := by
    dsimp only [K_int]
    have h_app := intInterval_card_approx (strict := strict_k)
      (a := (v : ℝ) * k_a - (h : ℝ) / u_star) (b := (v : ℝ) * k_b - (h : ℝ) / u_star)
      (by nlinarith)
    have hdiff : ((v : ℝ) * k_b - (h : ℝ) / u_star) - ((v : ℝ) * k_a - (h : ℝ) / u_star) =
        (v : ℝ) * (k_b - k_a) := by ring
    rw [hdiff] at h_app; linarith
  have hK :
      |((((intInterval strict (a₁ * (A / ((S₀ * e : ℕ) : ℝ))) (b₁ * (A / ((S₀ * e : ℕ) : ℝ))) ×ˢ K_int).filter
          fun kl : ℤ × ℤ => (kl.1 : ZMod q) * ((kl.2 + (-l_crt * (v : ℤ)) : ℤ) : ZMod q) = (a_mod : ZMod q)).card : ℕ) : ℝ) -
        (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) * ((v : ℝ) * (k_b - k_a))| ≤
      (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Real.log (2 * (q : ℝ))) ^ 2 *
        (1 + (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ)) *
        (1 + ((v : ℝ) * (k_b - k_a)) / (q : ℝ)) := by
    dsimp only [K_int] at hcard2 ⊢
    unfold intInterval at hcard1 hcard2 ⊢
    cases strict <;> cases strict_k <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcard1 hcard2 ⊢
    · exact lemmaK_real_box_shift hq_pos ha_gcd _ _ _ _ _ (by positivity) (by positivity) hcard1 hcard2
    · exact lemmaK_real_box_shift hq_pos ha_gcd _ _ _ _ _ (by positivity) (by positivity) hcard1 hcard2
    · exact lemmaK_real_box_shift hq_pos ha_gcd _ _ _ _ _ (by positivity) (by positivity) hcard1 hcard2
    · exact lemmaK_real_box_shift hq_pos ha_gcd _ _ _ _ _ (by positivity) (by positivity) hcard1 hcard2
  -- Simplify error bound factors.
  have hS0e_ge1 : (1 : ℝ) ≤ ((S₀ * e : ℕ) : ℝ) := by exact_mod_cast hS0e_pos
  have hS2_ge1 : (1 : ℝ) ≤ (S₂ : ℝ) := by exact_mod_cast hS2_pos
  have hR2_le : 1 + ((v : ℝ) * (k_b - k_a)) / (q : ℝ) ≤ 17 := by
    have hqR : (q : ℝ) = (S₂ : ℝ) * (v : ℝ) := by dsimp only [q]; push_cast; rfl
    have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hqR]
    have hsimp : (v : ℝ) * (k_b - k_a) / ((S₂ : ℝ) * (v : ℝ)) = (k_b - k_a) / (S₂ : ℝ) := by
      field_simp [hvR]
    rw [hsimp]
    have : (k_b - k_a) / (S₂ : ℝ) ≤ 16 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hq_lo : B₀ ≤ (q : ℝ) := by
    have hqR : (q : ℝ) = (S₂ : ℝ) * (v : ℝ) := by dsimp only [q]; push_cast; rfl
    rw [hqR]; nlinarith
  have hq_hi : (q : ℝ) ≤ 16 * (S : ℝ) * B₀ := by
    have hS2_le : (S₂ : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast (show S₂ ≤ S by rw [hS_eq]; exact Nat.le_mul_of_pos_left S₂ (by omega))
    have hqR : (q : ℝ) = (S₂ : ℝ) * (v : ℝ) := by dsimp only [q]; push_cast; rfl
    rw [hqR]; nlinarith
  have hq_factor : (q : ℝ) ^ (3 / 4 : ℝ) * (1 + (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ)) ≤
      16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ) := by
    rw [mul_add, mul_one]
    have hterm1 : (q : ℝ) ^ (3 / 4 : ℝ) ≤ 16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) := by
      calc (q : ℝ) ^ (3 / 4 : ℝ)
          ≤ (16 * (S : ℝ) * B₀) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hq_hi (by norm_num)
        _ = (16 : ℝ) ^ (3 / 4 : ℝ) * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) := by
            rw [Real.mul_rpow (by positivity) hB_pos.le, Real.mul_rpow (by norm_num) (Nat.cast_nonneg S)]
        _ ≤ 16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) := by
            gcongr
            calc (16 : ℝ) ^ (3 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 16 := Real.rpow_one 16
    have hterm2 : (q : ℝ) ^ (3 / 4 : ℝ) * ((A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ)) ≤
        15 * A / B₀ ^ (1 / 4 : ℝ) := by
      have hR1_le : A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ) ≤ 15 * A := by
        calc A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)
            ≤ A * (b₁ - a₁) := div_le_self (by positivity) hS0e_ge1
          _ ≤ A * 15 := mul_le_mul_of_nonneg_left (by linarith) hA_pos.le
          _ = 15 * A := by ring
      have hq_cancel : (q : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ) = 1 / (q : ℝ) ^ (1 / 4 : ℝ) := by
        have hq1 : (q : ℝ) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) = (q : ℝ) := by
          rw [← Real.rpow_add hqR_pos]; norm_num
        have hq14_ne : (q : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hqR_pos _).ne'
        field_simp [hqR_pos.ne', hq14_ne]
        linarith
      have hq14_ge : B₀ ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hB_pos.le hq_lo (by norm_num)
      calc (q : ℝ) ^ (3 / 4 : ℝ) * ((A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ))
          = (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) * ((q : ℝ) ^ (3 / 4 : ℝ) / (q : ℝ)) := by ring
        _ = (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ) ^ (1 / 4 : ℝ) := by rw [hq_cancel]; ring
        _ ≤ (15 * A) / B₀ ^ (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) hR1_le (Real.rpow_pos_of_pos hB_pos _) hq14_ge
    linarith
  calc |_|
      ≤ (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
          ((q : ℝ) ^ (3 / 4 : ℝ) * (1 + (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ))) *
          (1 + ((v : ℝ) * (k_b - k_a)) / (q : ℝ)) := by
        have hrew : (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
              (Real.log (2 * (q : ℝ))) ^ 2 *
              (1 + (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ)) *
              (1 + ((v : ℝ) * (k_b - k_a)) / (q : ℝ)) =
            (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
              ((q : ℝ) ^ (3 / 4 : ℝ) * (1 + (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) / (q : ℝ))) *
              (1 + ((v : ℝ) * (k_b - k_a)) / (q : ℝ)) := by ring
        linarith
    _ ≤ (9 * C_K + 16) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
          (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ)) * 17 := by
        unfold C_K; gcongr
    _ = 3332 * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
          (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ)) := by
        unfold C_K; ring

/-- Auxiliary fixed-`k`-interval count for Case 2 (`B₀ < A`) of Lemma 4.4'. -/
private lemma lemma44_case2_fixed_k {ε M : ℝ} (hM_pos : 0 < M)
    {h S S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ a₁ b₁ a₂ b₂ k_a k_b u_star : ℝ}
    {strict strict_k : Bool}
    (hA_lo : 2 ≤ A) (hB_lo : 2 ≤ B₀) (hA_le : A ≤ (h : ℝ)) (hB_le : B₀ ≤ (h : ℝ))
    (hBA : B₀ < A)
    (hS_sqf : Squarefree S) (hS_le : S ≤ h) (hS_cop : Nat.Coprime S h)
    (hS_eq : S = S₀ * S₂) (hS02 : Nat.Coprime S₀ S₂)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (hka_le : k_a ≤ k_b) (hk_len : k_b - k_a ≤ 16)
    (hM_bd : ∀ q : ℕ, 1 ≤ q → q ≤ 16 * h ^ 2 →
      (h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 ≤ M * (h : ℝ) ^ ε ∧
      (h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤ M * (h : ℝ) ^ ε ∧
      (1 : ℝ) ≤ M * (h : ℝ) ^ ε) :
    let V_set := (natInterval strict a₂ b₂ B₀).filter (fun v => Nat.Coprime v (h * S₀))
    let U_set := natInterval strict a₁ b₁ A
    |(∑ v ∈ V_set,
        (((U_set ×ˢ intInterval strict_k ((v : ℝ) * k_a - (h : ℝ) / u_star)
            ((v : ℝ) * k_b - (h : ℝ) / u_star)).filter fun uk =>
          S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
          (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
            ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))).card : ℝ)) / (A * B₀) -
      kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (k_b - k_a) *
        ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
    2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) := by
  intro V_set U_set
  have hh2 : 2 ≤ h := by
    have : (2 : ℝ) ≤ (h : ℝ) := le_trans hA_lo hA_le
    exact_mod_cast this
  have hh1 : 1 ≤ h := by omega
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  have hS0_pos : 1 ≤ S₀ := by
    by_contra h0; push Not at h0
    have : S₀ = 0 := by omega
    rw [this, zero_mul] at hS_eq; omega
  have hS2_pos : 1 ≤ S₂ := by
    by_contra h0; push Not at h0
    have : S₂ = 0 := by omega
    rw [this, mul_zero] at hS_eq; omega
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hI₂_sub : {x : ℝ | memInterval strict a₂ b₂ x} ⊆ Set.Icc 1 16 := memInterval_subset_Icc ha₂ hb₂
  let coeff : ℝ := ((Nat.totient h : ℝ) / (h : ℝ)) * (A * (b₁ - a₁) * (k_b - k_a) / ((S₀ : ℝ) * (S₂ : ℝ)))
  -- Step 1: Per-`v` estimate using Möbius expansion and `lemma44_case2_per_ve`.
  have hper_v : ∀ v ∈ V_set,
      |(((U_set ×ˢ intInterval strict_k ((v : ℝ) * k_a - (h : ℝ) / u_star)
            ((v : ℝ) * k_b - (h : ℝ) / u_star)).filter fun uk =>
          S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
          (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
            ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))).card : ℝ) -
        ((Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff| ≤
      3332 * M * (h : ℝ) ^ ε * (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) +
        15 * A / B₀ ^ (1 / 4 : ℝ)) := by
    intro v hv
    have hv_mem := Finset.mem_filter.mp hv
    have hv_nat : memInterval strict a₂ b₂ ((v : ℝ) / B₀) := (mem_natInterval ha₂ hab₂ hB_lo).mp hv_mem.1
    have hv_lo : B₀ ≤ (v : ℝ) := by
      have := (hI₂_sub hv_nat).1; rw [le_div_iff₀ hB_pos] at this; linarith
    have hv_hi : (v : ℝ) ≤ 16 * B₀ := by
      have := (hI₂_sub hv_nat).2; rw [div_le_iff₀ hB_pos] at this; linarith
    have hv1 : 1 ≤ v := by exact_mod_cast (show (1 : ℝ) ≤ (v : ℝ) by linarith)
    have hcop_vh : Nat.Coprime v h := (Nat.Coprime.coprime_mul_right hv_mem.2.symm).symm
    have hcop_vS0 : Nat.Coprime v S₀ := (Nat.Coprime.coprime_mul_left hv_mem.2.symm).symm
    let q : ℕ := S₂ * v
    have hq_pos : 1 ≤ q := Nat.mul_pos (by omega) (by omega)
    have hq_le : q ≤ 16 * h ^ 2 := by
      have hS2_le : (S₂ : ℝ) ≤ (h : ℝ) := by
        have : S₂ ≤ S := by rw [hS_eq]; exact Nat.le_mul_of_pos_left S₂ (by omega)
        exact_mod_cast this.trans hS_le
      have : (q : ℝ) ≤ 16 * (h : ℝ) ^ 2 := by dsimp only [q]; push_cast; nlinarith
      exact_mod_cast this
    let K_int := intInterval strict_k ((v : ℝ) * k_a - (h : ℝ) / u_star) ((v : ℝ) * k_b - (h : ℝ) / u_star)
    let Q_uk : ℕ × ℤ → Prop := fun uk =>
      (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod q) = ((-(h : ℤ) : ℤ) : ZMod q)
    -- Möbius expansion of `Nat.Coprime uk.1 h`.
    have hmob_v :
        (((U_set ×ˢ K_int).filter fun uk => S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧ Q_uk uk).card : ℝ) =
        ∑ e ∈ h.divisors, mob e *
          (((U_set ×ˢ K_int).filter fun uk => (S₀ * e) ∣ uk.1 ∧ Q_uk uk).card : ℝ) := by
      have hboole :
          (((U_set ×ˢ K_int).filter fun uk => S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧ Q_uk uk).card : ℝ) =
          ∑ uk ∈ U_set ×ˢ K_int,
            ∑ e ∈ h.divisors, if (S₀ * e) ∣ uk.1 ∧ Q_uk uk then mob e else 0 := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun uk _ => ?_
        by_cases hSQ : S₀ ∣ uk.1 ∧ Q_uk uk
        · have hleft : (if S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧ Q_uk uk then (1 : ℝ) else 0) =
              if Nat.Coprime uk.1 h then 1 else 0 := by
            by_cases hcop : Nat.Coprime uk.1 h <;> simp [hSQ.1, hSQ.2, hcop]
          rw [hleft, ← sum_mob_dvd_coprime hh1]
          refine Finset.sum_congr rfl fun e he => ?_
          have hcop_S0e : Nat.Coprime S₀ e :=
            Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
              (Nat.Coprime.coprime_dvd_left ⟨S₂, hS_eq⟩ hS_cop)
          have hdvd_iff : S₀ * e ∣ uk.1 ↔ e ∣ uk.1 :=
            ⟨fun h => dvd_trans (dvd_mul_left e S₀) h, fun h => hcop_S0e.mul_dvd_of_dvd_of_dvd hSQ.1 h⟩
          by_cases heu : e ∣ uk.1 <;> simp [hdvd_iff, heu, hSQ.2]
        · have hleft : ¬ (S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧ Q_uk uk) :=
            fun h => hSQ ⟨h.1, h.2.2⟩
          simp only [hleft, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun e _ => ?_
          have hnot : ¬ ((S₀ * e) ∣ uk.1 ∧ Q_uk uk) :=
            fun h => hSQ ⟨dvd_trans (dvd_mul_right S₀ e) h.1, h.2⟩
          simp [hnot]
      rw [hboole, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hmain_sum :
        ((Nat.totient q : ℝ) / (q : ℝ)) * coeff =
        ∑ e ∈ h.divisors, mob e * ((Nat.totient q : ℝ) / (q : ℝ) ^ 2 *
          (A * (b₁ - a₁) / ((S₀ * e : ℕ) : ℝ)) * ((v : ℝ) * (k_b - k_a))) := by
      dsimp only [coeff]
      rw [← sum_mob_div_eq_totient_div hh1, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hqR : (q : ℝ) = (S₂ : ℝ) * (v : ℝ) := by dsimp only [q]; push_cast; rfl
      have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
      have hS0R : (S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hS2R : (S₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hqR, Nat.cast_mul]; field_simp [hvR, heR, hS0R, hS2R]
    change |(((U_set ×ˢ K_int).filter fun uk => S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧ Q_uk uk).card : ℝ) -
      ((Nat.totient q : ℝ) / (q : ℝ)) * coeff| ≤ _
    rw [hmob_v, hmain_sum, ← Finset.sum_sub_distrib]
    have hM_q := (hM_bd q hq_pos hq_le).1
    calc |∑ e ∈ h.divisors, _|
        ≤ ∑ e ∈ h.divisors, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ h.divisors, (3332 * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
            (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ))) := by
          refine Finset.sum_le_sum fun e he => ?_
          rw [← mul_sub, abs_mul]
          have hK := lemma44_case2_per_ve (strict := strict) (strict_k := strict_k)
            (l_crt := l_crt) (u_star := u_star) hA_lo hB_lo hv_lo hv_hi hS_eq hS0_pos hS2_pos
            (Nat.pos_of_mem_divisors he) (Nat.dvd_of_mem_divisors he) hS_cop hS02
            hcop_vh hcop_vS0 ha₁ hab₁ hb₁ hka_le hk_len
          calc |mob e| * |_|
              ≤ 1 * (3332 * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 *
                  (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ))) :=
                mul_le_mul (abs_mob_le_one e) hK (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = 3332 * ((h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2) *
            (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 3332 * (M * (h : ℝ) ^ ε) *
            (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ)) := by gcongr
      _ = 3332 * M * (h : ℝ) ^ ε *
            (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ)) := by ring
  -- Step 2: Sum over `v ∈ V_set`, apply `lemmaM_avg_two`, and divide by `A * B₀`.
  have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hcoeff_le : coeff ≤ 240 * A := by
    dsimp only [coeff]
    have hphi : (Nat.totient h : ℝ) / (h : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.totient_le h)
    have hS_ge1 : (1 : ℝ) ≤ (S₀ : ℝ) * (S₂ : ℝ) := by
      have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
      have hS_R : (S : ℝ) = (S₀ : ℝ) * (S₂ : ℝ) := by exact_mod_cast hS_eq
      linarith
    have h1 : A * (b₁ - a₁) * (k_b - k_a) / ((S₀ : ℝ) * (S₂ : ℝ)) ≤ 240 * A := by
      calc A * (b₁ - a₁) * (k_b - k_a) / ((S₀ : ℝ) * (S₂ : ℝ))
          ≤ A * (b₁ - a₁) * (k_b - k_a) := div_le_self (by positivity) hS_ge1
        _ ≤ A * 15 * 16 := by
            have : b₁ - a₁ ≤ 15 := by linarith
            gcongr
        _ = 240 * A := by ring
    calc ((Nat.totient h : ℝ) / (h : ℝ)) * (A * (b₁ - a₁) * (k_b - k_a) / ((S₀ : ℝ) * (S₂ : ℝ)))
        ≤ 1 * (240 * A) := mul_le_mul hphi h1 (by positivity) zero_le_one
      _ = 240 * A := one_mul _
  have hV_card_le : (V_set.card : ℝ) ≤ 16 * B₀ := by
    calc (V_set.card : ℝ) ≤ ((natInterval strict a₂ b₂ B₀).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 16 * B₀ := natInterval_card_le_16 ha₂ hab₂ hb₂ hB_lo
  have hS34_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hS_pos) (by norm_num)
  have hB34_le : B₀ ^ (3 / 4 : ℝ) ≤ A / B₀ ^ (1 / 4 : ℝ) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hB_pos _)]
    have hB1 : B₀ ^ (3 / 4 : ℝ) * B₀ ^ (1 / 4 : ℝ) = B₀ := by
      rw [← Real.rpow_add hB_pos]; norm_num
    linarith
  have hsum_K_err :
      |(∑ v ∈ V_set,
          (((U_set ×ˢ intInterval strict_k ((v : ℝ) * k_a - (h : ℝ) / u_star)
              ((v : ℝ) * k_b - (h : ℝ) / u_star)).filter fun uk =>
            S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
            (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
              ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))).card : ℝ)) -
        (∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff| ≤
      1652672 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hbr : 16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ) ≤
        31 * (S : ℝ) ^ (3 / 4 : ℝ) * (A / B₀ ^ (1 / 4 : ℝ)) := by
      have h1 : 16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) ≤
          16 * (S : ℝ) ^ (3 / 4 : ℝ) * (A / B₀ ^ (1 / 4 : ℝ)) := by gcongr
      have h2 : 15 * A / B₀ ^ (1 / 4 : ℝ) ≤ 15 * (S : ℝ) ^ (3 / 4 : ℝ) * (A / B₀ ^ (1 / 4 : ℝ)) := by
        have hnn : 0 ≤ 15 * (A / B₀ ^ (1 / 4 : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hS34_ge1 hnn
        have hrew1 : 15 * A / B₀ ^ (1 / 4 : ℝ) = 1 * (15 * (A / B₀ ^ (1 / 4 : ℝ))) := by ring
        have hrew2 : 15 * (S : ℝ) ^ (3 / 4 : ℝ) * (A / B₀ ^ (1 / 4 : ℝ)) =
            (S : ℝ) ^ (3 / 4 : ℝ) * (15 * (A / B₀ ^ (1 / 4 : ℝ))) := by ring
        linarith
      linarith
    calc |∑ v ∈ V_set, _|
        ≤ ∑ v ∈ V_set, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ V_set, (3332 * M * (h : ℝ) ^ ε *
            (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ))) :=
          Finset.sum_le_sum hper_v
      _ = (V_set.card : ℝ) * (3332 * M * (h : ℝ) ^ ε *
            (16 * (S : ℝ) ^ (3 / 4 : ℝ) * B₀ ^ (3 / 4 : ℝ) + 15 * A / B₀ ^ (1 / 4 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * B₀) * (3332 * M * (h : ℝ) ^ ε * (31 * (S : ℝ) ^ (3 / 4 : ℝ) * (A / B₀ ^ (1 / 4 : ℝ)))) := by
          gcongr
      _ = 1652672 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by ring
  have hM_avg :
      |(∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) -
        B₀ * (b₂ - a₂) * localC h S| ≤
      4 * M * (h : ℝ) ^ ε :=
    lemma44_avg_two_real (strict := strict) hB_lo hB_le hS_sqf hS_cop hS_eq hS02
      ha₂ hab₂ hb₂ (hM_bd 1 le_rfl (by nlinarith)).2.1 (hM_bd 1 le_rfl (by nlinarith)).2.2
  have hmain_id :
      (B₀ * (b₂ - a₂) * localC h S * coeff) / (A * B₀) =
      kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (k_b - k_a) *
        ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
    have hloc := localC_identity hh1 hS_sqf hS_cop
    have hS_R : (S : ℝ) = (S₀ : ℝ) * (S₂ : ℝ) := by exact_mod_cast hS_eq
    rw [hS_R] at hloc
    dsimp only [coeff]
    have hS0_ne : (S₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hS2_ne : (S₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (B₀ * (b₂ - a₂) * localC h S *
        (((Nat.totient h : ℝ) / (h : ℝ)) * (A * (b₁ - a₁) * (k_b - k_a) / ((S₀ : ℝ) * (S₂ : ℝ))))) / (A * B₀) =
        (((Nat.totient h : ℝ) / (h : ℝ)) * (localC h S / ((S₀ : ℝ) * (S₂ : ℝ)))) *
          (b₁ - a₁) * (b₂ - a₂) * (k_b - k_a) := by
      field_simp [hA_pos.ne', hB_pos.ne', hS0_ne, hS2_ne]
    rw [hrew, hloc]; ring
  let tot_sum : ℝ := ∑ v ∈ V_set,
    (((U_set ×ˢ intInterval strict_k ((v : ℝ) * k_a - (h : ℝ) / u_star)
        ((v : ℝ) * k_b - (h : ℝ) / u_star)).filter fun uk =>
      S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
      (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
        ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))).card : ℝ)
  change |tot_sum / (A * B₀) - _| ≤ _
  have htot_num :
      |tot_sum - B₀ * (b₂ - a₂) * localC h S * coeff| ≤
      2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by
    have htri := abs_add_le
      (tot_sum - (∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff)
      ((∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff -
        B₀ * (b₂ - a₂) * localC h S * coeff)
    have hrew : (tot_sum - (∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff) +
        ((∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff -
          B₀ * (b₂ - a₂) * localC h S * coeff) =
        tot_sum - B₀ * (b₂ - a₂) * localC h S * coeff := by ring
    rw [hrew] at htri
    have h2 : |(∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff -
        B₀ * (b₂ - a₂) * localC h S * coeff| ≤
        960 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hcoeff_nn]
      have hB14_le : B₀ ^ (1 / 4 : ℝ) ≤ B₀ := by
        calc B₀ ^ (1 / 4 : ℝ) ≤ B₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = B₀ := Real.rpow_one B₀
      have hA_le_ratio : A ≤ (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hB_pos _)]
        have := mul_le_mul_of_nonneg_left hB14_le hA_pos.le
        linarith
      have hA_le_S : A ≤ (S : ℝ) ^ (3 / 4 : ℝ) * ((A * B₀) / B₀ ^ (1 / 4 : ℝ)) := by
        calc A ≤ 1 * ((A * B₀) / B₀ ^ (1 / 4 : ℝ)) := by rw [one_mul]; exact hA_le_ratio
          _ ≤ (S : ℝ) ^ (3 / 4 : ℝ) * ((A * B₀) / B₀ ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hS34_ge1 (by positivity)
      calc |(∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) -
              B₀ * (b₂ - a₂) * localC h S| * coeff
          ≤ (4 * M * (h : ℝ) ^ ε) * (240 * A) := mul_le_mul hM_avg hcoeff_le hcoeff_nn (by positivity)
        _ = 960 * M * (h : ℝ) ^ ε * A := by ring
        _ ≤ 960 * M * (h : ℝ) ^ ε * ((S : ℝ) ^ (3 / 4 : ℝ) * ((A * B₀) / B₀ ^ (1 / 4 : ℝ))) := by gcongr
        _ = 960 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by ring
    change |tot_sum - (∑ v ∈ V_set, (Nat.totient (S₂ * v) : ℝ) / ((S₂ * v : ℕ) : ℝ)) * coeff| ≤ _ at hsum_K_err
    have hbase_nn : 0 ≤ M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by positivity
    have hsum_le :
        1652672 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) +
        960 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) ≤
        2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) := by
      have hrew1 :
          2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) -
          (1652672 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ) +
            960 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ)) =
          346368 * (M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ)) := by ring
      linarith
    linarith
  rw [← hmain_id, ← sub_div, abs_div, abs_of_pos (mul_pos hA_pos hB_pos)]
  calc |_| / (A * B₀)
      ≤ (2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) * (A * B₀) / B₀ ^ (1 / 4 : ℝ)) / (A * B₀) :=
        div_le_div_of_nonneg_right htot_num (mul_pos hA_pos hB_pos).le
    _ = 2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) := by
        have hAB_ne : A * B₀ ≠ 0 := (mul_pos hA_pos hB_pos).ne'
        field_simp [hAB_ne]

/-- Case 2 of Lemma 4.4' (`B₀ < A`), clamping `h / (u v)` by `η₁ = h L₁ / (2 A B₀)`. -/
private lemma lemma44_case2 {ε M : ℝ} (hM_pos : 0 < M)
    {h S S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} {strict : Bool}
    (hA_lo : 2 ≤ A) (hB_lo : 2 ≤ B₀) (hA_le : A ≤ (h : ℝ)) (hB_le : B₀ ≤ (h : ℝ))
    (hh_le : (h : ℝ) ≤ A * B₀) (hBA : B₀ < A)
    (hS_sqf : Squarefree S) (hS_le : S ≤ h) (hS_cop : Nat.Coprime S h)
    (hS_eq : S = S₀ * S₂) (hS02 : Nat.Coprime S₀ S₂)
    (ha₁ : 1 ≤ a₁) (hab₁ : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16)
    (ha₂ : 1 ≤ a₂) (hab₂ : a₂ ≤ b₂) (hb₂ : b₂ ≤ 16)
    (ha₃ : 0 ≤ a₃) (hab₃ : a₃ ≤ b₃) (hb₃ : b₃ ≤ 1)
    (hM_bd : ∀ q : ℕ, 1 ≤ q → q ≤ 16 * h ^ 2 →
      (h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 ≤ M * (h : ℝ) ^ ε ∧
      (h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤ M * (h : ℝ) ^ ε ∧
      (1 : ℝ) ≤ M * (h : ℝ) ^ ε) :
    let I₁ := {x : ℝ | memInterval strict a₁ b₁ x}
    let I₂ := {x : ℝ | memInterval strict a₂ b₂ x}
    let I₃ := {x : ℝ | memInterval strict a₃ b₃ x}
    |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) -
      kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
        ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
    2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) +
      (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
  intro I₁ I₂ I₃
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hAB_pos : 0 < A * B₀ := mul_pos hA_pos hB_pos
  have hI₁_sub : I₁ ⊆ Set.Icc 1 16 := memInterval_subset_Icc ha₁ hb₁
  have hI₂_sub : I₂ ⊆ Set.Icc 1 16 := memInterval_subset_Icc ha₂ hb₂
  have hI₃_sub : I₃ ⊆ Set.Icc a₃ b₃ := memInterval_subset_Icc le_rfl le_rfl
  let u_star : ℝ := A * (a₁ + b₁) / 2
  have hu_star_ge : A ≤ u_star := by dsimp only [u_star]; nlinarith
  let η₁ : ℝ := (h : ℝ) * (b₁ - a₁) / (2 * A * B₀)
  have hη₁_nn : 0 ≤ η₁ := by dsimp only [η₁]; positivity
  have hclamp : ∀ (u v : ℕ), memInterval strict a₁ b₁ ((u : ℝ) / A) →
      memInterval strict a₂ b₂ ((v : ℝ) / B₀) →
      |(h : ℝ) / ((u : ℝ) * (v : ℝ)) - (h : ℝ) / (u_star * (v : ℝ))| ≤ η₁ := by
    intro u v hu hv
    have hu_lo : A ≤ (u : ℝ) := by
      have := (hI₁_sub hu).1; rw [le_div_iff₀ hA_pos] at this; linarith
    have hv_lo : B₀ ≤ (v : ℝ) := by
      have := (hI₂_sub hv).1; rw [le_div_iff₀ hB_pos] at this; linarith
    have hu_close : |(u : ℝ) - u_star| ≤ A * (b₁ - a₁) / 2 := by
      have h1 : a₁ * A ≤ (u : ℝ) ∧ (u : ℝ) ≤ b₁ * A := by
        unfold memInterval at hu
        cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu
        · exact ⟨(le_div_iff₀ hA_pos).mp hu.1, (div_le_iff₀ hA_pos).mp hu.2⟩
        · exact ⟨((lt_div_iff₀ hA_pos).mp hu.1).le, ((div_lt_iff₀ hA_pos).mp hu.2).le⟩
      dsimp only [u_star]
      rw [abs_le]; constructor <;> linarith
    have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
    have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
    have hus_pos : (0 : ℝ) < u_star := by linarith
    have hdiff : (h : ℝ) / ((u : ℝ) * (v : ℝ)) - (h : ℝ) / (u_star * (v : ℝ)) =
        (h : ℝ) * (u_star - (u : ℝ)) / ((u : ℝ) * u_star * (v : ℝ)) := by
      field_simp [hu_pos.ne', hv_pos.ne', hus_pos.ne']
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg h),
      abs_of_pos (by positivity : 0 < (u : ℝ) * u_star * (v : ℝ)), abs_sub_comm]
    have hden : A * A * B₀ ≤ (u : ℝ) * u_star * (v : ℝ) :=
      mul_le_mul (mul_le_mul hu_lo hu_star_ge hA_pos.le hu_pos.le) hv_lo hB_pos.le (by positivity)
    calc (h : ℝ) * |(u : ℝ) - u_star| / ((u : ℝ) * u_star * (v : ℝ))
        ≤ (h : ℝ) * (A * (b₁ - a₁) / 2) / (A * A * B₀) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu_close (Nat.cast_nonneg h))
            (by positivity) hden
      _ = η₁ := by dsimp only [η₁]; field_simp [hA_pos.ne', hB_pos.ne']
  let V_set := (natInterval strict a₂ b₂ B₀).filter (fun v => Nat.Coprime v (h * S₀))
  let U_set := natInterval strict a₁ b₁ A
  -- Upper comparison: `N_box ≤ count_plus`.
  have hupper_count :
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) ≤
      ∑ v ∈ V_set,
        (((U_set ×ˢ intInterval false ((v : ℝ) * (a₃ - η₁) - (h : ℝ) / u_star)
            ((v : ℝ) * (b₃ + η₁) - (h : ℝ) / u_star)).filter fun uk =>
          S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
          (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
            ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))).card : ℝ) := by
    have hmaps : ∀ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃, uv.2 ∈ V_set := by
      intro uv huv
      rw [mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub] at huv
      refine Finset.mem_filter.mpr ⟨(mem_natInterval ha₂ hab₂ hB_lo).mpr huv.2.2.1, ?_⟩
      exact (Nat.Coprime.coprime_mul_left huv.1.2.2.2).mul_right
        (lemmaP_coprime_v_S0 huv.1 huv.2.2.2.2.1)
    have hcard_sum : ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) =
        ∑ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃, (1 : ℝ) := by simp
    rw [hcard_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card_of_injOn (fun uv : ℕ × ℕ => (uv.1, k_r h uv.1 v))
      (fun uv huv => by
        rcases Finset.mem_filter.mp huv with ⟨hmem, hv_eq⟩
        rw [mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub] at hmem
        subst hv_eq
        have ⟨_, _, _, hreal⟩ := lemmaP_identities hmem.1
        have hline := (lemmaP_line_equiv hS_sqf hS_cop hS_eq hS02 l_crt hmem.1).mp
          ⟨hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩
        have hcl := abs_le.mp (hclamp uv.1 uv.2 hmem.2.1 hmem.2.2.1)
        have hv_pos : (0 : ℝ) < (uv.2 : ℝ) := Nat.cast_pos.mpr hmem.1.2.1
        have hI3_bd := hI₃_sub hmem.2.2.2.1
        rw [hreal] at hI3_bd
        have hk_mem : k_r h uv.1 uv.2 ∈ intInterval false
            ((uv.2 : ℝ) * (a₃ - η₁) - (h : ℝ) / u_star) ((uv.2 : ℝ) * (b₃ + η₁) - (h : ℝ) / u_star) := by
          rw [mem_intInterval]; unfold memInterval; simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : a₃ - η₁ ≤ (k_r h uv.1 uv.2 : ℝ) / (uv.2 : ℝ) + (h : ℝ) / (u_star * (uv.2 : ℝ)) := by
            linarith [hI3_bd.1, hcl.2]
          have h2 : (k_r h uv.1 uv.2 : ℝ) / (uv.2 : ℝ) + (h : ℝ) / (u_star * (uv.2 : ℝ)) ≤ b₃ + η₁ := by
            linarith [hI3_bd.2, hcl.1]
          have hrew : (uv.2 : ℝ) * ((k_r h uv.1 uv.2 : ℝ) / (uv.2 : ℝ) + (h : ℝ) / (u_star * (uv.2 : ℝ))) =
              (k_r h uv.1 uv.2 : ℝ) + (h : ℝ) / u_star := by field_simp [hv_pos.ne']
          have hmul1 : (uv.2 : ℝ) * (a₃ - η₁) ≤ (k_r h uv.1 uv.2 : ℝ) + (h : ℝ) / u_star := by
            linarith [mul_le_mul_of_nonneg_left h1 hv_pos.le]
          have hmul2 : (k_r h uv.1 uv.2 : ℝ) + (h : ℝ) / u_star ≤ (uv.2 : ℝ) * (b₃ + η₁) := by
            linarith [mul_le_mul_of_nonneg_left h2 hv_pos.le]
          exact ⟨by linarith, by linarith⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(mem_natInterval ha₁ hab₁ hA_lo).mpr hmem.2.1, hk_mem⟩,
          hmem.2.2.2.2.1, Nat.Coprime.coprime_mul_right hmem.1.2.2.2, hline.2⟩)
      (fun uv₁ h₁ uv₂ h₂ heq => by
        dsimp only at heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        exact Prod.ext (congrArg (Prod.fst : ℕ × ℤ → ℕ) heq) (h1'.trans h2'.symm))
  have hL3p_le16 : (b₃ + η₁) - (a₃ - η₁) ≤ 16 := by
    have hη_le : 2 * η₁ ≤ 15 := by
      dsimp only [η₁]
      have h1 : (h : ℝ) / (A * B₀) ≤ 1 := (div_le_one hAB_pos).mpr hh_le
      have hrew : 2 * ((h : ℝ) * (b₁ - a₁) / (2 * A * B₀)) = (b₁ - a₁) * ((h : ℝ) / (A * B₀)) := by
        field_simp [hA_pos.ne', hB_pos.ne']
      rw [hrew]; nlinarith
    linarith
  have hup_est := lemma44_case2_fixed_k (l_crt := l_crt) (strict := strict) (strict_k := false) (u_star := u_star)
    (k_a := a₃ - η₁) (k_b := b₃ + η₁) hM_pos hA_lo hB_lo hA_le hB_le hBA
    hS_sqf hS_le hS_cop hS_eq hS02 ha₁ hab₁ hb₁ ha₂ hab₂ hb₂
    (by linarith) hL3p_le16 hM_bd
  have hprod_le1 : (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => by positivity) fun p _ =>
      (div_le_one (by positivity : (0 : ℝ) < (p : ℝ) + 1)).mpr (by linarith)
  have hprod_nn : 0 ≤ ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hpref_le1 : kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 := by
    calc kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (kappaH_le_one h) zeta2Inv_le_one zeta2Inv_pos.le zero_le_one)
            hprod_le1 hprod_nn (by norm_num)
      _ = 1 := by norm_num
  have hη_shift : (b₁ - a₁) * (b₂ - a₂) * (2 * η₁) = (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
    dsimp only [η₁]; field_simp [hA_pos.ne', hB_pos.ne']
  have hsh_nn : 0 ≤ (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
    have : 0 ≤ b₂ - a₂ := by linarith
    positivity
  have hupper_bd :
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) -
        kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
          ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) ≤
      2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) +
        (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
    have h1 := div_le_div_of_nonneg_right hupper_count hAB_pos.le
    have h2 := (abs_le.mp hup_est).2
    have hdiff_main :
        kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * ((b₃ + η₁) - (a₃ - η₁)) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) -
          kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤
        (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
      have hrew : kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * ((b₃ + η₁) - (a₃ - η₁)) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) -
          kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) =
          (kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) *
            ((b₁ - a₁) * (b₂ - a₂) * (2 * η₁)) := by ring
      rw [hrew, hη_shift]
      calc _ ≤ 1 * ((b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀)) :=
            mul_le_mul_of_nonneg_right hpref_le1 hsh_nn
        _ = _ := one_mul _
    linarith
  have hlower_bd :
      -(2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) +
        (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀)) ≤
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) -
        kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
          ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
    by_cases hshr : 2 * η₁ < b₃ - a₃
    · have hlower_count :
          ∑ v ∈ V_set,
            (((U_set ×ˢ intInterval true ((v : ℝ) * (a₃ + η₁) - (h : ℝ) / u_star)
                ((v : ℝ) * (b₃ - η₁) - (h : ℝ) / u_star)).filter fun uk =>
              S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
              (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
                ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))).card : ℝ) ≤
          ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) := by
        have hmaps : ∀ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃, uv.2 ∈ V_set := by
          intro uv huv
          rw [mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub] at huv
          refine Finset.mem_filter.mpr ⟨(mem_natInterval ha₂ hab₂ hB_lo).mpr huv.2.2.1, ?_⟩
          exact (Nat.Coprime.coprime_mul_left huv.1.2.2.2).mul_right
            (lemmaP_coprime_v_S0 huv.1 huv.2.2.2.2.1)
        have hcard_sum : ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) =
            ∑ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃, (1 : ℝ) := by simp
        rw [hcard_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum fun v hv => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hv_mem := Finset.mem_filter.mp hv
        have hv_nat : memInterval strict a₂ b₂ ((v : ℝ) / B₀) := (mem_natInterval ha₂ hab₂ hB_lo).mp hv_mem.1
        have hv1 : 1 ≤ v := by
          have : 1 ≤ (v : ℝ) / B₀ := (hI₂_sub hv_nat).1
          rw [le_div_iff₀ hB_pos] at this
          exact_mod_cast (show (1 : ℝ) ≤ (v : ℝ) by linarith)
        have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcop_vh : Nat.Coprime v h := (Nat.Coprime.coprime_mul_right hv_mem.2.symm).symm
        have hbij_v := lemmaP_bij_fixed_v hv1 hcop_vh
        have hextract : ∀ uk : ℕ × ℤ,
            uk ∈ (U_set ×ˢ intInterval true ((v : ℝ) * (a₃ + η₁) - (h : ℝ) / u_star)
                ((v : ℝ) * (b₃ - η₁) - (h : ℝ) / u_star)).filter (fun uk =>
              S₀ ∣ uk.1 ∧ Nat.Coprime uk.1 h ∧
              (((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) : ℤ) : ZMod (S₂ * v)) =
                ((-(h : ℤ) : ℤ) : ZMod (S₂ * v))) →
            (uk.1, v) ∈ basepointSet h ∧ uk.2 = k_r h uk.1 v ∧
            a₃ < (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / ((uk.1 : ℝ) * (v : ℝ)) ∧
            (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / ((uk.1 : ℝ) * (v : ℝ)) < b₃ := by
          intro uk huk
          rcases Finset.mem_filter.mp huk with ⟨hprod, _, hcop_uh, hcong⟩
          rcases Finset.mem_product.mp hprod with ⟨huU, hkK⟩
          have hu_nat : memInterval strict a₁ b₁ ((uk.1 : ℝ) / A) := (mem_natInterval ha₁ hab₁ hA_lo).mp huU
          have hu2 : 2 ≤ uk.1 := by
            have : 1 ≤ (uk.1 : ℝ) / A := (hI₁_sub hu_nat).1
            rw [le_div_iff₀ hA_pos] at this
            exact_mod_cast (show (2 : ℝ) ≤ (uk.1 : ℝ) by linarith)
          have hk_real := mem_intInterval.mp hkK
          unfold memInterval at hk_real; simp only [↓reduceIte] at hk_real
          have hcl := abs_le.mp (hclamp uk.1 v hu_nat hv_nat)
          have hrat_mid_lo : a₃ + η₁ < (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / (u_star * (v : ℝ)) := by
            have h1 : (v : ℝ) * (a₃ + η₁) < (uk.2 : ℝ) + (h : ℝ) / u_star := by linarith [hk_real.1]
            have h2 := div_lt_div_of_pos_right h1 hv_pos
            have hrew1 : (v : ℝ) * (a₃ + η₁) / (v : ℝ) = a₃ + η₁ := by field_simp [hv_pos.ne']
            have hrew2 : ((uk.2 : ℝ) + (h : ℝ) / u_star) / (v : ℝ) =
                (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / (u_star * (v : ℝ)) := by field_simp [hv_pos.ne']
            linarith
          have hrat_mid_hi : (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / (u_star * (v : ℝ)) < b₃ - η₁ := by
            have h1 : (uk.2 : ℝ) + (h : ℝ) / u_star < (v : ℝ) * (b₃ - η₁) := by linarith [hk_real.2]
            have h2 := div_lt_div_of_pos_right h1 hv_pos
            have hrew1 : (v : ℝ) * (b₃ - η₁) / (v : ℝ) = b₃ - η₁ := by field_simp [hv_pos.ne']
            have hrew2 : ((uk.2 : ℝ) + (h : ℝ) / u_star) / (v : ℝ) =
                (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / (u_star * (v : ℝ)) := by field_simp [hv_pos.ne']
            linarith
          have hrat_lo : a₃ < (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / ((uk.1 : ℝ) * (v : ℝ)) := by linarith
          have hrat_hi : (uk.2 : ℝ) / (v : ℝ) + (h : ℝ) / ((uk.1 : ℝ) * (v : ℝ)) < b₃ := by linarith
          have hmod_v : (uk.1 : ZMod v) * (uk.2 : ZMod v) = -(h : ZMod v) := by
            have hdvd_S2v : ((S₂ * v : ℕ) : ℤ) ∣ (uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) - (-(h : ℤ)) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
              exact sub_eq_zero.mpr hcong
            have hdvd_v : (v : ℤ) ∣ (uk.1 : ℤ) * uk.2 - (-(h : ℤ)) := by
              have h1 : (v : ℤ) ∣ (uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) - (-(h : ℤ)) :=
                dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left v S₂)) hdvd_S2v
              have h2 : (v : ℤ) ∣ (uk.1 : ℤ) * (l_crt * (v : ℤ)) := ⟨(uk.1 : ℤ) * l_crt, by ring⟩
              have hrew : (uk.1 : ℤ) * uk.2 - (-(h : ℤ)) =
                  ((uk.1 : ℤ) * (uk.2 - l_crt * (v : ℤ)) - (-(h : ℤ))) + (uk.1 : ℤ) * (l_crt * (v : ℤ)) := by ring
              rw [hrew]; exact dvd_add h1 h2
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mpr hdvd_v
            push_cast at h0; exact sub_eq_zero.mp h0
          obtain ⟨u', ⟨_, hcop_u'⟩, hu'_eq⟩ := hbij_v.2.2 ⟨hu2, hcop_uh, hmod_v, by linarith, by linarith⟩
          have hu_eq : u' = uk.1 := congrArg Prod.fst hu'_eq
          have hk_eq : k_r h uk.1 v = uk.2 := by rw [← hu_eq]; exact congrArg Prod.snd hu'_eq
          have hcop_uv : Nat.Coprime uk.1 v := by
            rw [← hu_eq]; exact (Nat.Coprime.coprime_mul_right hcop_u'.symm).symm
          exact ⟨⟨hu2, hv1, hcop_uv, hcop_uh.mul_left hcop_vh⟩, hk_eq.symm, hrat_lo, hrat_hi⟩
        exact_mod_cast Finset.card_le_card_of_injOn (fun uk : ℕ × ℤ => (uk.1, v))
          (fun uk huk => by
            have ⟨huv_bp, hk_eq, hrat_lo, hrat_hi⟩ := hextract uk huk
            rcases Finset.mem_filter.mp huk with ⟨hprod, hS0u, _, hcong⟩
            have hu_nat := (mem_natInterval ha₁ hab₁ hA_lo).mp (Finset.mem_product.mp hprod).1
            have hline := (lemmaP_line_equiv hS_sqf hS_cop hS_eq hS02 l_crt huv_bp).mpr
              ⟨hS0u, hk_eq ▸ hcong⟩
            have hwr_eq := (lemmaP_identities huv_bp).2.2.2
            have hwr_I3 : memInterval strict a₃ b₃ ((w_r h uk.1 v : ℝ) / (uk.1 : ℝ)) := by
              rw [hwr_eq, ← hk_eq]; unfold memInterval
              cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · exact ⟨hrat_lo.le, hrat_hi.le⟩
              · exact ⟨hrat_lo, hrat_hi⟩
            exact Finset.mem_filter.mpr ⟨(mem_basepointBoxFinset hA_lo hB_lo hI₁_sub hI₂_sub).mpr
              ⟨huv_bp, hu_nat, hv_nat, hwr_I3, hS0u, hline.2⟩, rfl⟩)
          (fun uk₁ h₁ uk₂ h₂ heq => by
            dsimp only at heq
            have hu_eq : uk₁.1 = uk₂.1 := congrArg (Prod.fst : ℕ × ℕ → ℕ) heq
            exact Prod.ext hu_eq (by
              rw [(hextract uk₁ (Finset.mem_coe.mp h₁)).2.1,
                (hextract uk₂ (Finset.mem_coe.mp h₂)).2.1, hu_eq]))
      have hlo_est := lemma44_case2_fixed_k (l_crt := l_crt) (strict := strict) (strict_k := true) (u_star := u_star)
        (k_a := a₃ + η₁) (k_b := b₃ - η₁) hM_pos hA_lo hB_lo hA_le hB_le hBA
        hS_sqf hS_le hS_cop hS_eq hS02 ha₁ hab₁ hb₁ ha₂ hab₂ hb₂
        (by linarith) (by linarith) hM_bd
      have h1 := div_le_div_of_nonneg_right hlower_count hAB_pos.le
      have h2 := (abs_le.mp hlo_est).1
      have hdiff_main :
          kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
              (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) -
            kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * ((b₃ - η₁) - (a₃ + η₁)) *
              (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤
          (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
        have hrew : kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
              (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) -
            kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * ((b₃ - η₁) - (a₃ + η₁)) *
              (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) =
            (kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) *
              ((b₁ - a₁) * (b₂ - a₂) * (2 * η₁)) := by ring
        rw [hrew, hη_shift]
        calc _ ≤ 1 * ((b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀)) :=
              mul_le_mul_of_nonneg_right hpref_le1 hsh_nn
          _ = _ := one_mul _
      linarith
    · push Not at hshr
      have hnn : 0 ≤ ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) := by positivity
      have herr_nn : 0 ≤ 2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) := by positivity
      have hmain_le :
          kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤
          (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
        have hrew : kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
            (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) =
            (kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) *
              ((b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃)) := by ring
        rw [hrew, ← hη_shift]
        have h1 : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) ≤ (b₁ - a₁) * (b₂ - a₂) * (2 * η₁) :=
          mul_le_mul_of_nonneg_left hshr (mul_nonneg (by linarith) (by linarith))
        have h1_nn : 0 ≤ (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        calc _ ≤ 1 * ((b₁ - a₁) * (b₂ - a₂) * (2 * η₁)) :=
              mul_le_mul hpref_le1 h1 h1_nn zero_le_one
          _ = _ := one_mul _
      linarith
  exact abs_le.mpr ⟨hlower_bd, hupper_bd⟩

/-- **Lemma 4.4' (General Interval-Set Version)**: holds for any sets `I₁, I₂, I₃` sandwiched
between open and closed intervals (`Ioo aᵢ bᵢ ⊆ Iᵢ ⊆ Icc aᵢ bᵢ`), including `Icc`, `Ico`, `Ioc`, `Ioo`. -/
theorem lemma44_basepoint_equidist_sets {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h S S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
        {I₁ I₂ I₃ : Set ℝ},
        2 ≤ A → 2 ≤ B₀ → A ≤ (h : ℝ) → B₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * B₀ →
        Squarefree S → S ≤ h → Nat.Coprime S h → S = S₀ * S₂ → Nat.Coprime S₀ S₂ →
        1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
        1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
        0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        Set.Ioo a₁ b₁ ⊆ I₁ → I₁ ⊆ Set.Icc a₁ b₁ →
        Set.Ioo a₂ b₂ ⊆ I₂ → I₂ ⊆ Set.Icc a₂ b₂ →
        Set.Ioo a₃ b₃ ⊆ I₃ → I₃ ⊆ Set.Icc a₃ b₃ →
        |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) -
          kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
            ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
        C * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
          C * (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
  obtain ⟨M, hM_pos, hM⟩ := divisors_log_bound_h hε
  let C : ℝ := max (2000000 * M) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro h S S₀ S₂ l_crt A B₀ a₁ b₁ a₂ b₂ a₃ b₃ I₁ I₂ I₃
    hA_lo hB_lo hA_le hB_le hh_le hS_sqf hS_le hS_cop hS_eq hS02
    ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ hI₁_lo hI₁_hi hI₂_lo hI₂_hi hI₃_lo hI₃_hi
  have hh2 : 2 ≤ h := by
    have : (2 : ℝ) ≤ (h : ℝ) := le_trans hA_lo hA_le
    exact_mod_cast this
  have hS_pos : 1 ≤ S := Nat.pos_of_ne_zero hS_sqf.ne_zero
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hAB_pos : 0 < A * B₀ := mul_pos hA_pos hB_pos
  have hM_bd : ∀ q : ℕ, 1 ≤ q → q ≤ 16 * h ^ 2 →
      (h.divisors.card : ℝ) * (q.divisors.card : ℝ) ^ 2 * (Real.log (2 * (q : ℝ))) ^ 2 ≤ M * (h : ℝ) ^ ε ∧
      (h.divisors.card : ℝ) * (S.divisors.card : ℝ) * (1 + Real.log ((16 * h + 2 : ℕ) : ℝ)) ≤ M * (h : ℝ) ^ ε ∧
      (1 : ℝ) ≤ M * (h : ℝ) ^ ε :=
    fun q hq1 hq2 => hM h S q hh2 hS_pos hS_le hq1 hq2
  have hsub_lo : basepointBoxFinset h S₀ S₂ l_crt A B₀
      {x | memInterval true a₁ b₁ x} {x | memInterval true a₂ b₂ x} {x | memInterval true a₃ b₃ x} ⊆
      basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃ := by
    intro uv huv
    unfold basepointBoxFinset at huv ⊢
    rcases Finset.mem_filter.mp huv with ⟨hprod, hbp, h1, h2, h3, hS0, hS2⟩
    exact Finset.mem_filter.mpr ⟨hprod, hbp, hI₁_lo h1, hI₂_lo h2, hI₃_lo h3, hS0, hS2⟩
  have hsub_hi : basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃ ⊆
      basepointBoxFinset h S₀ S₂ l_crt A B₀
      {x | memInterval false a₁ b₁ x} {x | memInterval false a₂ b₂ x} {x | memInterval false a₃ b₃ x} := by
    intro uv huv
    unfold basepointBoxFinset at huv ⊢
    rcases Finset.mem_filter.mp huv with ⟨hprod, hbp, h1, h2, h3, hS0, hS2⟩
    exact Finset.mem_filter.mpr ⟨hprod, hbp, hI₁_hi h1, hI₂_hi h2, hI₃_hi h3, hS0, hS2⟩
  have hcard_lo :
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ {x | memInterval true a₁ b₁ x}
          {x | memInterval true a₂ b₂ x} {x | memInterval true a₃ b₃ x}).card : ℝ) / (A * B₀) ≤
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_lo) hAB_pos.le
  have hcard_hi :
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) ≤
      ((basepointBoxFinset h S₀ S₂ l_crt A B₀ {x | memInterval false a₁ b₁ x}
          {x | memInterval false a₂ b₂ x} {x | memInterval false a₃ b₃ x}).card : ℝ) / (A * B₀) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_hi) hAB_pos.le
  have hstrict : ∀ strict : Bool,
      |((basepointBoxFinset h S₀ S₂ l_crt A B₀ {x | memInterval strict a₁ b₁ x}
          {x | memInterval strict a₂ b₂ x} {x | memInterval strict a₃ b₃ x}).card : ℝ) / (A * B₀) -
        kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
          ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
      C * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
        C * (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
    intro strict
    have hC1 : 2000000 * M ≤ C := le_max_left _ _
    have hC2 : 1 ≤ C := le_max_right _ _
    have hsh_nn : 0 ≤ (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
      have : 0 ≤ b₂ - a₂ := by linarith
      positivity
    by_cases hAB : A ≤ B₀
    · rw [min_eq_left hAB]
      have h1 := lemma44_case1 (l_crt := l_crt) (strict := strict) hM_pos hA_lo hB_lo hA_le hB_le hAB
        hS_sqf hS_le hS_cop hS_eq hS02 ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ hM_bd
      have h2 : 2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / A ^ (1 / 4 : ℝ) ≤
          C * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / A ^ (1 / 4 : ℝ) := by gcongr
      have h3 : 0 ≤ C * (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
        have : 0 ≤ b₂ - a₂ := by linarith
        positivity
      linarith
    · push Not at hAB
      rw [min_eq_right hAB.le]
      have h1 := lemma44_case2 (l_crt := l_crt) (strict := strict) hM_pos hA_lo hB_lo hA_le hB_le hh_le hAB
        hS_sqf hS_le hS_cop hS_eq hS02 ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ hM_bd
      have h2 : 2000000 * M * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) ≤
          C * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / B₀ ^ (1 / 4 : ℝ) := by gcongr
      have h3 : (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) ≤
          C * (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) := by
        have hrew : C * (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀) =
            C * ((b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀)) := by ring
        rw [hrew]
        exact le_mul_of_one_le_left hsh_nn hC2
      linarith
  have hlo := (abs_le.mp (hstrict true)).1
  have hhi := (abs_le.mp (hstrict false)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 4.4' (Basepoint Equidistribution with `q^{3/4}` Kloosterman Bound)**:
For any `ε > 0`, there exists `C > 0` (depending only on `ε`) such that for all admissible
scales `2 ≤ A, B₀ ≤ h ≤ A * B₀`, squarefree `S ≤ h` (`Nat.Coprime S h`, `S = S₀ * S₂`,
`Nat.Coprime S₀ S₂`), `l_crt : ℤ`, and closed boxes `[a₁, b₁] ⊆ [1, 16]`, `[a₂, b₂] ⊆ [1, 16]`,
`[a₃, b₃] ⊆ [0, 1]`, the normalized basepoint count `N_box / (A * B₀)` matches
`κ_h * ζ(2)⁻¹ * L₁ * L₂ * L₃ * ∏_{p ∣ S} (p + 1)⁻¹` up to
`C * h^ε * S^{3/4} / (min A B₀)^{1/4} + C * L₁² * L₂ * h / (A * B₀)`. -/
theorem lemma44_basepoint_equidist {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {h S S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ},
        2 ≤ A → 2 ≤ B₀ → A ≤ (h : ℝ) → B₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * B₀ →
        Squarefree S → S ≤ h → Nat.Coprime S h → S = S₀ * S₂ → Nat.Coprime S₀ S₂ →
        1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
        1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
        0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        let L₁ : ℝ := b₁ - a₁
        let L₂ : ℝ := b₂ - a₂
        let L₃ : ℝ := b₃ - a₃
        let N_box : ℕ := (basepointBoxFinset h S₀ S₂ l_crt A B₀
          (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) (Set.Icc a₃ b₃)).card
        |(N_box : ℝ) / (A * B₀) -
          kappaH h * zeta2Inv * L₁ * L₂ * L₃ *
            ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
        C * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
          C * L₁ ^ 2 * L₂ * (h : ℝ) / (A * B₀) := by
  obtain ⟨C, hC_pos, hmain⟩ := lemma44_basepoint_equidist_sets hε
  refine ⟨C, hC_pos, fun hA_lo hB_lo hA_le hB_le hh_le hS_sqf hS_le hS_cop hS_eq hS02
    ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ => ?_⟩
  exact hmain hA_lo hB_lo hA_le hB_le hh_le hS_sqf hS_le hS_cop hS_eq hS02
    ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃
    Set.Ioo_subset_Icc_self Set.Subset.rfl
    Set.Ioo_subset_Icc_self Set.Subset.rfl
    Set.Ioo_subset_Icc_self Set.Subset.rfl

/-! ## Section 5: Anisotropic Grid Averaging (Proposition 4.8) and Lipschitz Boundary Bound -/

noncomputable section

/-- Left endpoint of the `i`-th cell in the `s`-direction (`[1, 16]` divided into `M₁` steps of `15 / M₁`). -/
def gridXLo (M₁ : ℕ) (i : Fin M₁) : ℝ := 1 + (i.val : ℝ) * (15 / (M₁ : ℝ))

/-- Right endpoint of the `i`-th cell in the `s`-direction. -/
def gridXHi (M₁ : ℕ) (i : Fin M₁) : ℝ := 1 + ((i.val + 1 : ℕ) : ℝ) * (15 / (M₁ : ℝ))

/-- Left endpoint of the `j`-th cell in the `t₀`-direction (`[1, 2]` divided into `M₁` steps of `1 / M₁`). -/
def gridYLo (M₁ : ℕ) (j : Fin M₁) : ℝ := 1 + (j.val : ℝ) * (1 / (M₁ : ℝ))

/-- Right endpoint of the `j`-th cell in the `t₀`-direction. -/
def gridYHi (M₁ : ℕ) (j : Fin M₁) : ℝ := 1 + ((j.val + 1 : ℕ) : ℝ) * (1 / (M₁ : ℝ))

/-- Left endpoint of the `k`-th cell in the `r̃`-direction (`[0, 1)` divided into `M₂` steps of `1 / M₂`). -/
def gridZLo (M₂ : ℕ) (k : Fin M₂) : ℝ := (k.val : ℝ) * (1 / (M₂ : ℝ))

/-- Right endpoint of the `k`-th cell in the `r̃`-direction. -/
def gridZHi (M₂ : ℕ) (k : Fin M₂) : ℝ := ((k.val + 1 : ℕ) : ℝ) * (1 / (M₂ : ℝ))

/-- `i`-th cell interval in `[1, 16]` (half-open `[xLo, xHi)` except the last cell `[xLo, 16]`). -/
def gridCellX (M₁ : ℕ) (i : Fin M₁) : Set ℝ :=
  if i.val + 1 = M₁ then Set.Icc (gridXLo M₁ i) (gridXHi M₁ i) else Set.Ico (gridXLo M₁ i) (gridXHi M₁ i)

/-- `j`-th cell interval in `[1, 2]` (half-open `[yLo, yHi)` except the last cell `[yLo, 2]`). -/
def gridCellY (M₁ : ℕ) (j : Fin M₁) : Set ℝ :=
  if j.val + 1 = M₁ then Set.Icc (gridYLo M₁ j) (gridYHi M₁ j) else Set.Ico (gridYLo M₁ j) (gridYHi M₁ j)

/-- `k`-th cell interval `[zLo, zHi)` in `[0, 1)`. -/
def gridCellZ (M₂ : ℕ) (k : Fin M₂) : Set ℝ :=
  Set.Ico (gridZLo M₂ k) (gridZHi M₂ k)

/-- Anisotropic grid cell `C_{i, j, k} ⊆ [1, 16] × [1, 2] × [0, 1)` of dimensions `(15/M₁) × (1/M₁) × (1/M₂)`. -/
def gridCell (M₁ M₂ : ℕ) (c : Fin M₁ × Fin M₁ × Fin M₂) : Set (ℝ × ℝ × ℝ) :=
  gridCellX M₁ c.1 ×ˢ (gridCellY M₁ c.2.1 ×ˢ gridCellZ M₂ c.2.2)

/-- Basepoints `(u, v) ∈ basepointSet h` matching line data `(S₀, S₂, l_crt)` with
`(u/A, v/B₀, w_r(u,v)/u) ∈ [1, 16] × [1, 2] × [0, 1)`. -/
def pathBasepoints (h S₀ S₂ : ℕ) (l_crt : ℤ) (A B₀ : ℝ) : Finset (ℕ × ℕ) :=
  basepointBoxFinset h S₀ S₂ l_crt A B₀ (Set.Icc 1 16) (Set.Icc 1 2) (Set.Ico 0 1)

private def grid1DLo (a L : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  a + (i.val : ℝ) * (L / (M : ℝ))

private def grid1DHi (a L : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  a + ((i.val + 1 : ℕ) : ℝ) * (L / (M : ℝ))

private def grid1DCell (a L : ℝ) (M : ℕ) (i : Fin M) : Set ℝ :=
  if i.val + 1 = M then Set.Icc (grid1DLo a L M i) (grid1DHi a L M i)
  else Set.Ico (grid1DLo a L M i) (grid1DHi a L M i)

private lemma grid1D_hi_sub_lo (a L : ℝ) (M : ℕ) (i : Fin M) :
    grid1DHi a L M i - grid1DLo a L M i = L / (M : ℝ) := by
  unfold grid1DHi grid1DLo; push_cast; ring

private lemma grid1D_bounds (a : ℝ) {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 1 ≤ M) (i : Fin M) :
    a ≤ grid1DLo a L M i ∧ grid1DLo a L M i < grid1DHi a L M i ∧ grid1DHi a L M i ≤ a + L := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 0 < L / (M : ℝ) := div_pos hL hM_pos
  have hi_le : ((i.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.isLt
  unfold grid1DLo grid1DHi
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ (i.val : ℝ) * (L / (M : ℝ)) := mul_nonneg (Nat.cast_nonneg _) hstep.le
    linarith
  · push_cast; nlinarith
  · have h1 : ((i.val + 1 : ℕ) : ℝ) * (L / (M : ℝ)) ≤ (M : ℝ) * (L / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hi_le hstep.le
    have h2 : (M : ℝ) * (L / (M : ℝ)) = L := mul_div_cancel₀ L hM_pos.ne'
    linarith

private lemma grid1D_Ioo_sub (a L : ℝ) (M : ℕ) (i : Fin M) :
    Set.Ioo (grid1DLo a L M i) (grid1DHi a L M i) ⊆ grid1DCell a L M i := by
  unfold grid1DCell; split_ifs
  · exact Set.Ioo_subset_Icc_self
  · exact Set.Ioo_subset_Ico_self

private lemma grid1D_sub_Icc (a L : ℝ) (M : ℕ) (i : Fin M) :
    grid1DCell a L M i ⊆ Set.Icc (grid1DLo a L M i) (grid1DHi a L M i) := by
  unfold grid1DCell; split_ifs
  · exact Set.Subset.rfl
  · exact Set.Ico_subset_Icc_self

private lemma grid1D_sub_full (a : ℝ) {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 1 ≤ M) (i : Fin M) :
    grid1DCell a L M i ⊆ Set.Icc a (a + L) := by
  have hb := grid1D_bounds a hL hM i
  intro x hx
  have hx' := grid1D_sub_Icc a L M i hx
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

private lemma grid1D_disjoint (a : ℝ) {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 1 ≤ M) {i j : Fin M}
    (hij : i ≠ j) : Disjoint (grid1DCell a L M i) (grid1DCell a L M j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 0 < L / (M : ℝ) := div_pos hL hM_pos
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hne : i.val + 1 ≠ M := by omega
    unfold grid1DCell at hxi
    simp only [hne, ↓reduceIte] at hxi
    have hxj' := grid1D_sub_Icc a L M j hxj
    have hle : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have hbound : grid1DHi a L M i ≤ grid1DLo a L M j := by
      unfold grid1DHi grid1DLo
      have := mul_le_mul_of_nonneg_right hle hstep.le
      linarith
    linarith [hxi.2, hxj'.1]
  · have hne : j.val + 1 ≠ M := by omega
    unfold grid1DCell at hxj
    simp only [hne, ↓reduceIte] at hxj
    have hxi' := grid1D_sub_Icc a L M i hxi
    have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hgt
    have hbound : grid1DHi a L M j ≤ grid1DLo a L M i := by
      unfold grid1DHi grid1DLo
      have := mul_le_mul_of_nonneg_right hle hstep.le
      linarith
    linarith [hxj.2, hxi'.1]

private lemma grid1D_cover (a : ℝ) {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 1 ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc a (a + L)) : ∃ i : Fin M, x ∈ grid1DCell a L M i := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases htop : x = a + L
  · refine ⟨⟨M - 1, by omega⟩, ?_⟩
    unfold grid1DCell
    have hlast : M - 1 + 1 = M := by omega
    simp only [hlast, ↓reduceIte]
    have hb := grid1D_bounds a hL hM ⟨M - 1, by omega⟩
    have hhi : grid1DHi a L M ⟨M - 1, by omega⟩ = a + L := by
      unfold grid1DHi; dsimp only; rw [hlast, mul_div_cancel₀ L hM_pos.ne']
    rw [htop, hhi]
    exact ⟨by linarith [hb.2.1], le_rfl⟩
  · have hx_lt : x < a + L := lt_of_le_of_ne hx.2 htop
    let t : ℝ := (x - a) * (M : ℝ) / L
    have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg (by linarith [hx.1]) hM_pos.le) hL.le
    have ht_lt : t < (M : ℝ) := by
      dsimp only [t]
      rw [div_lt_iff₀ hL]
      nlinarith
    let idx : ℕ := Nat.floor t
    have hidx_lt : idx < M := by
      have : (idx : ℝ) < (M : ℝ) := lt_of_le_of_lt (Nat.floor_le ht_nn) ht_lt
      exact_mod_cast this
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    have hlo : grid1DLo a L M ⟨idx, hidx_lt⟩ ≤ x := by
      unfold grid1DLo; dsimp only
      have hfl : (idx : ℝ) ≤ t := Nat.floor_le ht_nn
      have h1 : (idx : ℝ) * (L / (M : ℝ)) ≤ t * (L / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hfl (div_nonneg hL.le hM_pos.le)
      have h2 : t * (L / (M : ℝ)) = x - a := by
        dsimp only [t]; field_simp [hL.ne', hM_pos.ne']
      linarith
    have hhi : x < grid1DHi a L M ⟨idx, hidx_lt⟩ := by
      unfold grid1DHi; dsimp only
      have hfl : t < ((idx + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one t
      have h1 : t * (L / (M : ℝ)) < ((idx + 1 : ℕ) : ℝ) * (L / (M : ℝ)) :=
        mul_lt_mul_of_pos_right hfl (div_pos hL hM_pos)
      have h2 : t * (L / (M : ℝ)) = x - a := by
        dsimp only [t]; field_simp [hL.ne', hM_pos.ne']
      linarith
    unfold grid1DCell; split_ifs
    · exact ⟨hlo, hhi.le⟩
    · exact ⟨hlo, hhi⟩

-- Syntactic wrappers for `gridX*` and `gridY*` (defeq to `grid1D*`).
private lemma gridX_hi_sub_lo (M₁ : ℕ) (i : Fin M₁) :
    gridXHi M₁ i - gridXLo M₁ i = 15 / (M₁ : ℝ) :=
  grid1D_hi_sub_lo 1 15 M₁ i

private lemma gridX_bounds {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (i : Fin M₁) :
    1 ≤ gridXLo M₁ i ∧ gridXLo M₁ i < gridXHi M₁ i ∧ gridXHi M₁ i ≤ 16 := by
  have hb := grid1D_bounds 1 (L := 15) (by norm_num) hM₁ i
  exact ⟨hb.1, hb.2.1, hb.2.2.trans_eq (by norm_num)⟩

private lemma gridX_Ioo_sub (M₁ : ℕ) (i : Fin M₁) :
    Set.Ioo (gridXLo M₁ i) (gridXHi M₁ i) ⊆ gridCellX M₁ i :=
  grid1D_Ioo_sub 1 15 M₁ i

private lemma gridX_sub_Icc (M₁ : ℕ) (i : Fin M₁) :
    gridCellX M₁ i ⊆ Set.Icc (gridXLo M₁ i) (gridXHi M₁ i) :=
  grid1D_sub_Icc 1 15 M₁ i

private lemma gridX_sub_full {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (i : Fin M₁) :
    gridCellX M₁ i ⊆ Set.Icc 1 16 := by
  have h := grid1D_sub_full 1 (L := 15) (by norm_num) hM₁ i
  norm_num at h; exact h

private lemma gridY_hi_sub_lo (M₁ : ℕ) (j : Fin M₁) :
    gridYHi M₁ j - gridYLo M₁ j = 1 / (M₁ : ℝ) :=
  grid1D_hi_sub_lo 1 1 M₁ j

private lemma gridY_bounds {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (j : Fin M₁) :
    1 ≤ gridYLo M₁ j ∧ gridYLo M₁ j < gridYHi M₁ j ∧ gridYHi M₁ j ≤ 2 := by
  have hb := grid1D_bounds 1 (L := 1) (by norm_num) hM₁ j
  exact ⟨hb.1, hb.2.1, hb.2.2.trans_eq (by norm_num)⟩

private lemma gridY_Ioo_sub (M₁ : ℕ) (j : Fin M₁) :
    Set.Ioo (gridYLo M₁ j) (gridYHi M₁ j) ⊆ gridCellY M₁ j :=
  grid1D_Ioo_sub 1 1 M₁ j

private lemma gridY_sub_Icc (M₁ : ℕ) (j : Fin M₁) :
    gridCellY M₁ j ⊆ Set.Icc (gridYLo M₁ j) (gridYHi M₁ j) :=
  grid1D_sub_Icc 1 1 M₁ j

private lemma gridY_sub_full {M₁ : ℕ} (hM₁ : 1 ≤ M₁) (j : Fin M₁) :
    gridCellY M₁ j ⊆ Set.Icc 1 2 := by
  have h := grid1D_sub_full 1 (L := 1) (by norm_num) hM₁ j
  norm_num at h; exact h

private lemma gridZ_hi_sub_lo (M₂ : ℕ) (k : Fin M₂) :
    gridZHi M₂ k - gridZLo M₂ k = 1 / (M₂ : ℝ) := by
  unfold gridZHi gridZLo; push_cast; ring

private lemma gridZ_bounds {M₂ : ℕ} (hM₂ : 1 ≤ M₂) (k : Fin M₂) :
    0 ≤ gridZLo M₂ k ∧ gridZLo M₂ k < gridZHi M₂ k ∧ gridZHi M₂ k ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 0 < 1 / (M₂ : ℝ) := div_pos one_pos hM_pos
  have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast k.isLt
  unfold gridZLo gridZHi
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep.le, ?_, ?_⟩
  · push_cast; nlinarith
  · calc ((k.val + 1 : ℕ) : ℝ) * (1 / (M₂ : ℝ))
        ≤ (M₂ : ℝ) * (1 / (M₂ : ℝ)) := mul_le_mul_of_nonneg_right hk_le hstep.le
      _ = 1 := mul_div_cancel₀ 1 hM_pos.ne'

private lemma gridZ_sub_Ico {M₂ : ℕ} (hM₂ : 1 ≤ M₂) (k : Fin M₂) :
    gridCellZ M₂ k ⊆ Set.Ico 0 1 := by
  have hb := gridZ_bounds hM₂ k
  intro z hz
  exact ⟨le_trans hb.1 hz.1, lt_of_lt_of_le hz.2 hb.2.2⟩

private lemma gridZ_disjoint {M₂ : ℕ} (hM₂ : 1 ≤ M₂) {k l : Fin M₂} (hkl : k ≠ l) :
    Disjoint (gridCellZ M₂ k) (gridCellZ M₂ l) := by
  rw [Set.disjoint_left]
  intro z hzk hzl
  have hM_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 0 < 1 / (M₂ : ℝ) := div_pos one_pos hM_pos
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
  · have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast hlt
    have hb : gridZHi M₂ k ≤ gridZLo M₂ l := by
      unfold gridZHi gridZLo; exact mul_le_mul_of_nonneg_right hle hstep.le
    linarith [hzk.2, hzl.1]
  · have hle : ((l.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hgt
    have hb : gridZHi M₂ l ≤ gridZLo M₂ k := by
      unfold gridZHi gridZLo; exact mul_le_mul_of_nonneg_right hle hstep.le
    linarith [hzl.2, hzk.1]

private lemma gridZ_cover {M₂ : ℕ} (hM₂ : 1 ≤ M₂) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    ∃ k : Fin M₂, z ∈ gridCellZ M₂ k := by
  have hM_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let t : ℝ := z * (M₂ : ℝ)
  have ht_nn : 0 ≤ t := mul_nonneg hz.1 hM_pos.le
  have ht_lt : t < (M₂ : ℝ) := by dsimp only [t]; nlinarith [hz.2]
  let idx : ℕ := Nat.floor t
  have hidx_lt : idx < M₂ := by
    have : (idx : ℝ) < (M₂ : ℝ) := lt_of_le_of_lt (Nat.floor_le ht_nn) ht_lt
    exact_mod_cast this
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
  · unfold gridZLo; dsimp only
    have h1 : (idx : ℝ) * (1 / (M₂ : ℝ)) ≤ t * (1 / (M₂ : ℝ)) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le ht_nn) (div_nonneg zero_le_one hM_pos.le)
    have h2 : t * (1 / (M₂ : ℝ)) = z := by dsimp only [t]; field_simp [hM_pos.ne']
    linarith
  · unfold gridZHi; dsimp only
    have hfl : t < ((idx + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
    have h1 : t * (1 / (M₂ : ℝ)) < ((idx + 1 : ℕ) : ℝ) * (1 / (M₂ : ℝ)) :=
      mul_lt_mul_of_pos_right hfl (div_pos one_pos hM_pos)
    have h2 : t * (1 / (M₂ : ℝ)) = z := by dsimp only [t]; field_simp [hM_pos.ne']
    linarith

private lemma gridCell_nonempty {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (c : Fin M₁ × Fin M₁ × Fin M₂) : (gridCell M₁ M₂ c).Nonempty := by
  refine ⟨(gridXLo M₁ c.1, gridYLo M₁ c.2.1, gridZLo M₂ c.2.2), ?_, ?_, ?_⟩
  · have hb := gridX_bounds hM₁ c.1
    unfold gridCellX; split_ifs
    · exact ⟨le_rfl, hb.2.1.le⟩
    · exact ⟨le_rfl, hb.2.1⟩
  · have hb := gridY_bounds hM₁ c.2.1
    unfold gridCellY; split_ifs
    · exact ⟨le_rfl, hb.2.1.le⟩
    · exact ⟨le_rfl, hb.2.1⟩
  · have hb := gridZ_bounds hM₂ c.2.2
    exact ⟨le_rfl, hb.2.1⟩

private lemma sum_pathBasepoints_eq_sum_gridCells
    {h S₀ S₂ : ℕ} {l_crt : ℤ} {A B₀ : ℝ} {M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (f : ℝ × ℝ × ℝ → ℝ) :
    ∑ uv ∈ pathBasepoints h S₀ S₂ l_crt A B₀,
      f ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) =
    ∑ c : Fin M₁ × Fin M₁ × Fin M₂,
      ∑ uv ∈ basepointBoxFinset h S₀ S₂ l_crt A B₀
        (gridCellX M₁ c.1) (gridCellY M₁ c.2.1) (gridCellZ M₂ c.2.2),
        f ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) := by
  have hpart : pathBasepoints h S₀ S₂ l_crt A B₀ =
      (Finset.univ : Finset (Fin M₁ × Fin M₁ × Fin M₂)).biUnion fun c =>
        basepointBoxFinset h S₀ S₂ l_crt A B₀
          (gridCellX M₁ c.1) (gridCellY M₁ c.2.1) (gridCellZ M₂ c.2.2) := by
    unfold pathBasepoints basepointBoxFinset
    ext uv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨hprod, hbp, hx, hy, hz, hS0, hS2⟩
      obtain ⟨i, hi⟩ := grid1D_cover 1 (L := 15) (by norm_num) hM₁ (show (uv.1 : ℝ) / A ∈ Set.Icc 1 (1 + 15) by
        norm_num; exact hx)
      obtain ⟨j, hj⟩ := grid1D_cover 1 (L := 1) (by norm_num) hM₁ (show (uv.2 : ℝ) / B₀ ∈ Set.Icc 1 (1 + 1) by
        norm_num; exact hy)
      obtain ⟨k, hk⟩ := gridZ_cover hM₂ hz
      exact ⟨(i, j, k), hprod, hbp, hi, hj, hk, hS0, hS2⟩
    · rintro ⟨⟨i, j, k⟩, hprod, hbp, hi, hj, hk, hS0, hS2⟩
      exact ⟨hprod, hbp, gridX_sub_full hM₁ i hi, gridY_sub_full hM₁ j hj,
        gridZ_sub_Ico hM₂ k hk, hS0, hS2⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin M₁ × Fin M₁ × Fin M₂)))
      (fun c : Fin M₁ × Fin M₁ × Fin M₂ =>
        basepointBoxFinset h S₀ S₂ l_crt A B₀
          (gridCellX M₁ c.1) (gridCellY M₁ c.2.1) (gridCellZ M₂ c.2.2)) := by
    intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro uv huv₁ huv₂
    unfold basepointBoxFinset at huv₁ huv₂
    rcases Finset.mem_filter.mp huv₁ with ⟨_, _, hx₁, hy₁, hz₁, _, _⟩
    rcases Finset.mem_filter.mp huv₂ with ⟨_, _, hx₂, hy₂, hz₂, _, _⟩
    by_cases h1 : c₁.1 ≠ c₂.1
    · exact Set.disjoint_left.mp (grid1D_disjoint 1 (L := 15) (by norm_num) hM₁ h1) hx₁ hx₂
    · push Not at h1
      by_cases h2 : c₁.2.1 ≠ c₂.2.1
      · exact Set.disjoint_left.mp (grid1D_disjoint 1 (L := 1) (by norm_num) hM₁ h2) hy₁ hy₂
      · push Not at h2
        have h3 : c₁.2.2 ≠ c₂.2.2 := fun h3 => hne (Prod.ext h1 (Prod.ext h2 h3))
        exact Set.disjoint_left.mp (gridZ_disjoint hM₂ h3) hz₁ hz₂
  rw [hpart, Finset.sum_biUnion hdisj]

private lemma intervalIntegrable_of_measurable_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff]
  have hconst : IntervalIntegrable (fun _ : ℝ => C) MeasureTheory.volume a b :=
    intervalIntegrable_const
  exact hconst.def'.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

private lemma measurable_intervalIntegral_prod {α : Type*} [MeasurableSpace α]
    {F : α × ℝ → ℝ} (hF : Measurable F) {a b : ℝ} (hab : a ≤ b) :
    Measurable (fun x : α => ∫ t in a..b, F (x, t)) := by
  have hrew : (fun x : α => ∫ t in a..b, F (x, t)) =
      fun x : α => ∫ t, F (x, t) ∂(MeasureTheory.volume.restrict (Set.Ioc a b)) := by
    funext x
    exact intervalIntegral.integral_of_le hab
  rw [hrew]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private lemma intervalIntegral_subdiv {f : ℝ → ℝ} {a L : ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hint : ∀ i : Fin M, IntervalIntegrable f MeasureTheory.volume
      (a + (i.val : ℝ) * (L / (M : ℝ))) (a + ((i.val + 1 : ℕ) : ℝ) * (L / (M : ℝ)))) :
    ∑ i : Fin M, ∫ x in (a + (i.val : ℝ) * (L / (M : ℝ)))..(a + ((i.val + 1 : ℕ) : ℝ) * (L / (M : ℝ))), f x =
    ∫ x in a..(a + L), f x := by
  let g : ℕ → ℝ := fun n => a + (n : ℝ) * (L / (M : ℝ))
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg0 : g 0 = a := by simp [g]
  have hgM : g M = a + L := by simp [g, mul_div_cancel₀ L hM_ne]
  rw [Fin.sum_univ_eq_sum_range (fun n => ∫ x in g n..g (n + 1), f x)]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k hk => hint ⟨k, hk⟩), hg0, hgM]

/-- Triple integral of `ind` over a single anisotropic grid cell `c`. -/
def cellIntegral (M₁ M₂ : ℕ) (ind : ℝ × ℝ × ℝ → ℝ)
    (c : Fin M₁ × Fin M₁ × Fin M₂) : ℝ :=
  ∫ x in gridXLo M₁ c.1..gridXHi M₁ c.1,
    ∫ y in gridYLo M₁ c.2.1..gridYHi M₁ c.2.1,
      ∫ z in gridZLo M₂ c.2.2..gridZHi M₂ c.2.2, ind (x, y, z)

private lemma cellIntegral_bounds {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {ind : ℝ × ℝ × ℝ → ℝ} (hind_meas : Measurable ind)
    (hind_bd : ∀ p, 0 ≤ ind p ∧ ind p ≤ 1) (c : Fin M₁ × Fin M₁ × Fin M₂) :
    0 ≤ cellIntegral M₁ M₂ ind c ∧
    cellIntegral M₁ M₂ ind c ≤ 15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by
  have hx_bd := gridX_bounds hM₁ c.1
  have hy_bd := gridY_bounds hM₁ c.2.1
  have hz_bd := gridZ_bounds hM₂ c.2.2
  have hx_len := gridX_hi_sub_lo M₁ c.1
  have hy_len := gridY_hi_sub_lo M₁ c.2.1
  have hz_len := gridZ_hi_sub_lo M₂ c.2.2
  have hind_abs : ∀ p, |ind p| ≤ 1 := fun p => by
    rw [abs_of_nonneg (hind_bd p).1]; exact (hind_bd p).2
  let G : ℝ × ℝ → ℝ := fun xy => ∫ z in gridZLo M₂ c.2.2..gridZHi M₂ c.2.2, ind (xy.1, xy.2, z)
  have hG_meas : Measurable G :=
    measurable_intervalIntegral_prod
      (hind_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      hz_bd.2.1.le
  have hG_bd : ∀ xy, 0 ≤ G xy ∧ G xy ≤ 1 / (M₂ : ℝ) := fun xy => by
    have hz_int : IntervalIntegrable (fun z => ind (xy.1, xy.2, z)) MeasureTheory.volume
        (gridZLo M₂ c.2.2) (gridZHi M₂ c.2.2) :=
      intervalIntegrable_of_measurable_bounded
        (hind_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (fun z => hind_abs (xy.1, xy.2, z))
    refine ⟨intervalIntegral.integral_nonneg hz_bd.2.1.le (fun z _ => (hind_bd _).1), ?_⟩
    calc G xy ≤ ∫ _ in gridZLo M₂ c.2.2..gridZHi M₂ c.2.2, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hz_bd.2.1.le hz_int intervalIntegrable_const
            (fun z _ => (hind_bd _).2)
      _ = 1 / (M₂ : ℝ) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hz_len]
  let H : ℝ → ℝ := fun x => ∫ y in gridYLo M₁ c.2.1..gridYHi M₁ c.2.1, G (x, y)
  have hH_meas : Measurable H := measurable_intervalIntegral_prod hG_meas hy_bd.2.1.le
  have hH_bd : ∀ x, 0 ≤ H x ∧ H x ≤ (1 / (M₁ : ℝ)) * (1 / (M₂ : ℝ)) := fun x => by
    have hy_int : IntervalIntegrable (fun y => G (x, y)) MeasureTheory.volume
        (gridYLo M₁ c.2.1) (gridYHi M₁ c.2.1) :=
      intervalIntegrable_of_measurable_bounded
        (hG_meas.comp (measurable_const.prodMk measurable_id))
        (fun y => by rw [abs_of_nonneg (hG_bd (x, y)).1]; exact (hG_bd (x, y)).2)
    refine ⟨intervalIntegral.integral_nonneg hy_bd.2.1.le (fun y _ => (hG_bd (x, y)).1), ?_⟩
    calc H x ≤ ∫ _ in gridYLo M₁ c.2.1..gridYHi M₁ c.2.1, (1 / (M₂ : ℝ)) :=
          intervalIntegral.integral_mono_on hy_bd.2.1.le hy_int intervalIntegrable_const
            (fun y _ => (hG_bd (x, y)).2)
      _ = (1 / (M₁ : ℝ)) * (1 / (M₂ : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hy_len]
  have hx_int : IntervalIntegrable H MeasureTheory.volume (gridXLo M₁ c.1) (gridXHi M₁ c.1) :=
    intervalIntegrable_of_measurable_bounded hH_meas
      (fun x => by rw [abs_of_nonneg (hH_bd x).1]; exact (hH_bd x).2)
  change 0 ≤ (∫ x in gridXLo M₁ c.1..gridXHi M₁ c.1, H x) ∧
    (∫ x in gridXLo M₁ c.1..gridXHi M₁ c.1, H x) ≤ 15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
  refine ⟨intervalIntegral.integral_nonneg hx_bd.2.1.le (fun x _ => (hH_bd x).1), ?_⟩
  calc ∫ x in gridXLo M₁ c.1..gridXHi M₁ c.1, H x
      ≤ ∫ _ in gridXLo M₁ c.1..gridXHi M₁ c.1, ((1 / (M₁ : ℝ)) * (1 / (M₂ : ℝ))) :=
        intervalIntegral.integral_mono_on hx_bd.2.1.le hx_int intervalIntegrable_const
          (fun x _ => (hH_bd x).2)
    _ = (15 / (M₁ : ℝ)) * ((1 / (M₁ : ℝ)) * (1 / (M₂ : ℝ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hx_len]
    _ = 15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by ring

private lemma cellIntegral_eq_of_const {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {ind : ℝ × ℝ × ℝ → ℝ} {c : Fin M₁ × Fin M₁ × Fin M₂} {v : ℝ}
    (hconst : ∀ p ∈ gridCell M₁ M₂ c, ind p = v) :
    cellIntegral M₁ M₂ ind c = v * (15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))) := by
  have hx_bd := gridX_bounds hM₁ c.1
  have hy_bd := gridY_bounds hM₁ c.2.1
  have hz_bd := gridZ_bounds hM₂ c.2.2
  have hx_len := gridX_hi_sub_lo M₁ c.1
  have hy_len := gridY_hi_sub_lo M₁ c.2.1
  have hz_len := gridZ_hi_sub_lo M₂ c.2.2
  unfold cellIntegral
  have h1 : (Set.Ioo (gridXLo M₁ c.1) (gridXHi M₁ c.1)).EqOn
      (fun x => ∫ y in gridYLo M₁ c.2.1..gridYHi M₁ c.2.1,
        ∫ z in gridZLo M₂ c.2.2..gridZHi M₂ c.2.2, ind (x, y, z))
      (fun _ => (1 / (M₁ : ℝ)) * ((1 / (M₂ : ℝ)) * v)) := by
    intro x hx
    dsimp only
    have hx_cell : x ∈ gridCellX M₁ c.1 := gridX_Ioo_sub M₁ c.1 hx
    have h2 : (Set.Ioo (gridYLo M₁ c.2.1) (gridYHi M₁ c.2.1)).EqOn
        (fun y => ∫ z in gridZLo M₂ c.2.2..gridZHi M₂ c.2.2, ind (x, y, z))
        (fun _ => (1 / (M₂ : ℝ)) * v) := by
      intro y hy
      dsimp only
      have hy_cell : y ∈ gridCellY M₁ c.2.1 := gridY_Ioo_sub M₁ c.2.1 hy
      rw [intervalIntegral.integral_congr_Ioo_of_le hz_bd.2.1.le (g := fun _ => v)
            (fun z hz => hconst (x, y, z) ⟨hx_cell, hy_cell, Set.Ioo_subset_Ico_self hz⟩),
          intervalIntegral.integral_const, smul_eq_mul, hz_len]
    rw [intervalIntegral.integral_congr_Ioo_of_le hy_bd.2.1.le h2,
        intervalIntegral.integral_const, smul_eq_mul, hy_len]
  rw [intervalIntegral.integral_congr_Ioo_of_le hx_bd.2.1.le h1,
      intervalIntegral.integral_const, smul_eq_mul, hx_len]
  ring

private lemma triple_integral_eq_sum_gridCells {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {ind : ℝ × ℝ × ℝ → ℝ} (hind_meas : Measurable ind)
    (hind_bd : ∀ p, 0 ≤ ind p ∧ ind p ≤ 1) :
    (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind (x, y, z)) =
    ∑ c : Fin M₁ × Fin M₁ × Fin M₂, cellIntegral M₁ M₂ ind c := by
  have hind_abs : ∀ p, |ind p| ≤ 1 := fun p => by
    rw [abs_of_nonneg (hind_bd p).1]; exact (hind_bd p).2
  let G : Fin M₂ → ℝ × ℝ → ℝ := fun k xy =>
    ∫ z in gridZLo M₂ k..gridZHi M₂ k, ind (xy.1, xy.2, z)
  have hG_meas : ∀ k : Fin M₂, Measurable (G k) := fun k =>
    measurable_intervalIntegral_prod
      (hind_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      (gridZ_bounds hM₂ k).2.1.le
  have hG_abs : ∀ (k : Fin M₂) (xy : ℝ × ℝ), |G k xy| ≤ 1 := fun k xy => by
    have hz_bd := gridZ_bounds hM₂ k
    have hz_int : IntervalIntegrable (fun z => ind (xy.1, xy.2, z)) MeasureTheory.volume
        (gridZLo M₂ k) (gridZHi M₂ k) :=
      intervalIntegrable_of_measurable_bounded
        (hind_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (fun z => hind_abs (xy.1, xy.2, z))
    have hnn : 0 ≤ G k xy := intervalIntegral.integral_nonneg hz_bd.2.1.le (fun z _ => (hind_bd _).1)
    rw [abs_of_nonneg hnn]
    calc G k xy ≤ ∫ _ in gridZLo M₂ k..gridZHi M₂ k, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hz_bd.2.1.le hz_int intervalIntegrable_const
            (fun z _ => (hind_bd _).2)
      _ = 1 / (M₂ : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, gridZ_hi_sub_lo]
      _ ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hM₂)
  have hz_split : ∀ x y : ℝ,
      (∫ z in (0 : ℝ)..1, ind (x, y, z)) = ∑ k : Fin M₂, G k (x, y) := fun x y => by
    have h1 := intervalIntegral_subdiv (f := fun z => ind (x, y, z)) (a := 0) (L := 1) hM₂
      (fun k => intervalIntegrable_of_measurable_bounded
        (hind_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (fun z => hind_abs (x, y, z)))
    simp only [zero_add] at h1
    exact h1.symm
  let H : Fin M₁ → Fin M₂ → ℝ → ℝ := fun j k x =>
    ∫ y in gridYLo M₁ j..gridYHi M₁ j, G k (x, y)
  have hH_meas : ∀ (j : Fin M₁) (k : Fin M₂), Measurable (H j k) := fun j k =>
    measurable_intervalIntegral_prod (hG_meas k) (gridY_bounds hM₁ j).2.1.le
  have hH_abs : ∀ (j : Fin M₁) (k : Fin M₂) (x : ℝ), |H j k x| ≤ 1 := fun j k x => by
    have hy_bd := gridY_bounds hM₁ j
    have hy_int : IntervalIntegrable (fun y => G k (x, y)) MeasureTheory.volume
        (gridYLo M₁ j) (gridYHi M₁ j) :=
      intervalIntegrable_of_measurable_bounded
        ((hG_meas k).comp (measurable_const.prodMk measurable_id)) (fun y => hG_abs k (x, y))
    calc |H j k x|
        ≤ ∫ y in gridYLo M₁ j..gridYHi M₁ j, |G k (x, y)| :=
          intervalIntegral.abs_integral_le_integral_abs hy_bd.2.1.le
      _ ≤ ∫ _ in gridYLo M₁ j..gridYHi M₁ j, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hy_bd.2.1.le hy_int.abs intervalIntegrable_const
            (fun y _ => hG_abs k (x, y))
      _ = 1 / (M₁ : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, gridY_hi_sub_lo]
      _ ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hM₁)
  have hy_split : ∀ x : ℝ,
      (∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind (x, y, z)) =
      ∑ k : Fin M₂, ∑ j : Fin M₁, H j k x := fun x => by
    simp_rw [hz_split x]
    have hG_int : ∀ k : Fin M₂, IntervalIntegrable (fun y => G k (x, y)) MeasureTheory.volume 1 2 :=
      fun k => intervalIntegrable_of_measurable_bounded
        ((hG_meas k).comp (measurable_const.prodMk measurable_id)) (fun y => hG_abs k (x, y))
    rw [intervalIntegral.integral_finsetSum (f := fun k y => G k (x, y)) (fun k _ => hG_int k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := intervalIntegral_subdiv (f := fun y => G k (x, y)) (a := 1) (L := 1) hM₁
      (fun j => intervalIntegrable_of_measurable_bounded
        ((hG_meas k).comp (measurable_const.prodMk measurable_id)) (fun y => hG_abs k (x, y)))
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h2] at h1
    exact h1.symm
  simp_rw [hy_split]
  have hH_sum_int : ∀ k : Fin M₂,
      IntervalIntegrable (fun x => ∑ j : Fin M₁, H j k x) MeasureTheory.volume 1 16 := fun k => by
    have hfn : (fun x => ∑ j : Fin M₁, H j k x) = ∑ j : Fin M₁, H j k := by
      funext x; simp only [Finset.sum_apply]
    rw [hfn]
    exact IntervalIntegrable.sum Finset.univ fun j _ =>
      intervalIntegrable_of_measurable_bounded (hH_meas j k) (hH_abs j k)
  rw [intervalIntegral.integral_finsetSum (f := fun k x => ∑ j : Fin M₁, H j k x)
    (fun k _ => hH_sum_int k)]
  have hx_step : ∀ k : Fin M₂,
      (∫ x in (1 : ℝ)..16, ∑ j : Fin M₁, H j k x) =
      ∑ j : Fin M₁, ∑ i : Fin M₁, cellIntegral M₁ M₂ ind (i, j, k) := fun k => by
    rw [intervalIntegral.integral_finsetSum (f := fun j x => H j k x) (fun j _ =>
      intervalIntegrable_of_measurable_bounded (hH_meas j k) (hH_abs j k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := intervalIntegral_subdiv (f := H j k) (a := 1) (L := 15) hM₁
      (fun i => intervalIntegrable_of_measurable_bounded (hH_meas j k) (hH_abs j k))
    have h16 : (1 : ℝ) + 15 = 16 := by norm_num
    rw [h16] at h1
    exact h1.symm
  simp_rw [hx_step]
  calc ∑ k : Fin M₂, ∑ j : Fin M₁, ∑ i : Fin M₁, cellIntegral M₁ M₂ ind (i, j, k)
      = ∑ j : Fin M₁, ∑ k : Fin M₂, ∑ i : Fin M₁, cellIntegral M₁ M₂ ind (i, j, k) :=
        Finset.sum_comm
    _ = ∑ j : Fin M₁, ∑ i : Fin M₁, ∑ k : Fin M₂, cellIntegral M₁ M₂ ind (i, j, k) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i : Fin M₁, ∑ j : Fin M₁, ∑ k : Fin M₂, cellIntegral M₁ M₂ ind (i, j, k) :=
        Finset.sum_comm
    _ = ∑ c : Fin M₁ × Fin M₁ × Fin M₂, cellIntegral M₁ M₂ ind c := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]

/-- Per-path real estimate underlying Proposition 4.8. -/
private lemma prop48_per_path {ε C_44 : ℝ} (hC_44 : 0 < C_44)
    {h S S₀ S₂ S_max M₁ M₂ : ℕ} {l_crt : ℤ} {A B₀ : ℝ}
    (hA_lo : 2 ≤ A) (hB_lo : 2 ≤ B₀) (hA_le : A ≤ (h : ℝ))
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hS_le_max : S ≤ S_max)
    {ind : ℝ × ℝ × ℝ → ℝ} (hind_meas : Measurable ind) (hind_bd : ∀ p, 0 ≤ ind p ∧ ind p ≤ 1)
    {B_cells : Finset (Fin M₁ × Fin M₁ × Fin M₂)}
    (hconst_off : ∀ c : Fin M₁ × Fin M₁ × Fin M₂, c ∉ B_cells →
      ∃ v : ℝ, ∀ p ∈ gridCell M₁ M₂ c, ind p = v)
    (h44 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} {I₁ I₂ I₃ : Set ℝ},
      1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
      1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
      0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
      Set.Ioo a₁ b₁ ⊆ I₁ → I₁ ⊆ Set.Icc a₁ b₁ →
      Set.Ioo a₂ b₂ ⊆ I₂ → I₂ ⊆ Set.Icc a₂ b₂ →
      Set.Ioo a₃ b₃ ⊆ I₃ → I₃ ⊆ Set.Icc a₃ b₃ →
      |((basepointBoxFinset h S₀ S₂ l_crt A B₀ I₁ I₂ I₃).card : ℝ) / (A * B₀) -
        kappaH h * zeta2Inv * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) *
          ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)| ≤
      C_44 * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
        C_44 * (b₁ - a₁) ^ 2 * (b₂ - a₂) * (h : ℝ) / (A * B₀)) :
    |(∑ uv ∈ pathBasepoints h S₀ S₂ l_crt A B₀,
        ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))) / (A * B₀) -
      kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
        (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind (x, y, z))| ≤
    C_44 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
      225 * C_44 * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) +
      15 * (B_cells.card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hAB_pos : 0 < A * B₀ := mul_pos hA_pos hB_pos
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin_pos : 0 < min A B₀ := lt_min hA_pos hB_pos
  have hh_pos : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le hA_pos hA_le
  let pref : ℝ := kappaH h * zeta2Inv * ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
  have hpref_nn : 0 ≤ pref := by
    dsimp only [pref]
    exact mul_nonneg (mul_nonneg (kappaH_nonneg h) zeta2Inv_pos.le)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hpref_le1 : pref ≤ 1 := by
    dsimp only [pref]
    have hprod_le1 : (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => by positivity) fun p _ =>
        (div_le_one (by positivity : (0 : ℝ) < (p : ℝ) + 1)).mpr (by linarith)
    have hkz : kappaH h * zeta2Inv ≤ 1 := by
      calc kappaH h * zeta2Inv ≤ 1 * 1 := mul_le_mul (kappaH_le_one h) zeta2Inv_le_one zeta2Inv_pos.le zero_le_one
        _ = 1 := one_mul 1
    calc kappaH h * zeta2Inv * (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1))
        ≤ 1 * 1 := mul_le_mul hkz hprod_le1 (Finset.prod_nonneg fun _ _ => by positivity) zero_le_one
      _ = 1 := one_mul 1
  let vol : ℝ := 15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
  let E_cell : ℝ :=
    C_44 * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
    C_44 * (225 / (M₁ : ℝ) ^ 3) * (h : ℝ) / (A * B₀)
  have hE_nn : 0 ≤ E_cell := by dsimp only [E_cell]; positivity
  let cellBox : Fin M₁ × Fin M₁ × Fin M₂ → Finset (ℕ × ℕ) := fun c =>
    basepointBoxFinset h S₀ S₂ l_crt A B₀
      (gridCellX M₁ c.1) (gridCellY M₁ c.2.1) (gridCellZ M₂ c.2.2)
  have hcell_eq : ∀ c : Fin M₁ × Fin M₁ × Fin M₂,
      |((cellBox c).card : ℝ) / (A * B₀) - pref * vol| ≤ E_cell := by
    intro c
    have hx_bd := gridX_bounds hM₁ c.1
    have hy_bd := gridY_bounds hM₁ c.2.1
    have hz_bd := gridZ_bounds hM₂ c.2.2
    have h44_c := h44
      hx_bd.1 hx_bd.2.1.le hx_bd.2.2
      hy_bd.1 hy_bd.2.1.le (by linarith [hy_bd.2.2])
      hz_bd.1 hz_bd.2.1.le hz_bd.2.2
      (gridX_Ioo_sub M₁ c.1) (gridX_sub_Icc M₁ c.1)
      (gridY_Ioo_sub M₁ c.2.1) (gridY_sub_Icc M₁ c.2.1)
      Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self
    have hx_len := gridX_hi_sub_lo M₁ c.1
    have hy_len := gridY_hi_sub_lo M₁ c.2.1
    have hz_len := gridZ_hi_sub_lo M₂ c.2.2
    have hmain_rew :
        kappaH h * zeta2Inv * (gridXHi M₁ c.1 - gridXLo M₁ c.1) *
          (gridYHi M₁ c.2.1 - gridYLo M₁ c.2.1) * (gridZHi M₂ c.2.2 - gridZLo M₂ c.2.2) *
          ∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) = pref * vol := by
      rw [hx_len, hy_len, hz_len]; dsimp only [pref, vol]; ring
    have hsh_rew :
        C_44 * (gridXHi M₁ c.1 - gridXLo M₁ c.1) ^ 2 *
          (gridYHi M₁ c.2.1 - gridYLo M₁ c.2.1) * (h : ℝ) / (A * B₀) =
        C_44 * (225 / (M₁ : ℝ) ^ 3) * (h : ℝ) / (A * B₀) := by
      rw [hx_len, hy_len]; ring
    have hS_pow : (S : ℝ) ^ (3 / 4 : ℝ) ≤ (S_max : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg S) (by exact_mod_cast hS_le_max) (by norm_num)
    have h1 : C_44 * (h : ℝ) ^ ε * (S : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) ≤
        C_44 * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) := by
      gcongr
    rw [hmain_rew, hsh_rew] at h44_c
    exact h44_c.trans (by dsimp only [E_cell]; linarith)
  -- Rewrite both global terms as sums over cells `c : Fin M₁ × Fin M₁ × Fin M₂`.
  rw [sum_pathBasepoints_eq_sum_gridCells hM₁ hM₂ ind,
      triple_integral_eq_sum_gridCells hM₁ hM₂ hind_meas hind_bd,
      Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hper_cell : ∀ c : Fin M₁ × Fin M₁ × Fin M₂,
      |(∑ uv ∈ cellBox c,
          ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))) / (A * B₀) -
        pref * cellIntegral M₁ M₂ ind c| ≤
      E_cell + if c ∈ B_cells then vol else 0 := by
    intro c
    by_cases hc : c ∈ B_cells
    · simp only [hc, ↓reduceIte]
      have hsum_nn : 0 ≤ (∑ uv ∈ cellBox c,
          ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))) / (A * B₀) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => (hind_bd _).1) hAB_pos.le
      have hsum_le : (∑ uv ∈ cellBox c,
          ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))) / (A * B₀) ≤
          vol + E_cell := by
        have h1 : (∑ uv ∈ cellBox c,
            ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))) ≤
            ((cellBox c).card : ℝ) := by
          calc ∑ uv ∈ cellBox c, ind _ ≤ ∑ _uv ∈ cellBox c, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => (hind_bd _).2
            _ = ((cellBox c).card : ℝ) := by simp
        have h2 := div_le_div_of_nonneg_right h1 hAB_pos.le
        have h3 := (abs_le.mp (hcell_eq c)).2
        have h4 : pref * vol ≤ vol := by
          calc pref * vol ≤ 1 * vol := mul_le_mul_of_nonneg_right hpref_le1 (by dsimp only [vol]; positivity)
            _ = vol := one_mul vol
        linarith
      have hint_bd := cellIntegral_bounds hM₁ hM₂ hind_meas hind_bd c
      have hint_nn : 0 ≤ pref * cellIntegral M₁ M₂ ind c := mul_nonneg hpref_nn hint_bd.1
      have hint_le : pref * cellIntegral M₁ M₂ ind c ≤ vol := by
        calc pref * cellIntegral M₁ M₂ ind c
            ≤ 1 * vol := mul_le_mul hpref_le1 hint_bd.2 hint_bd.1 zero_le_one
          _ = vol := one_mul vol
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [hc, ↓reduceIte, add_zero]
      obtain ⟨v, hv⟩ := hconst_off c hc
      obtain ⟨p₀, hp₀⟩ := gridCell_nonempty hM₁ hM₂ c
      have hv_nn : 0 ≤ v := by rw [← hv p₀ hp₀]; exact (hind_bd p₀).1
      have hv_le1 : v ≤ 1 := by rw [← hv p₀ hp₀]; exact (hind_bd p₀).2
      have hsum_eq : (∑ uv ∈ cellBox c,
          ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))) =
          v * ((cellBox c).card : ℝ) := by
        have hterm : ∀ uv ∈ cellBox c,
            ind ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) = v := by
          intro uv huv
          dsimp only [cellBox] at huv
          unfold basepointBoxFinset at huv
          rcases Finset.mem_filter.mp huv with ⟨_, _, hx, hy, hz, _, _⟩
          exact hv _ ⟨hx, hy, hz⟩
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_eq, cellIntegral_eq_of_const hM₁ hM₂ hv]
      have hrew : v * ((cellBox c).card : ℝ) / (A * B₀) - pref * (v * vol) =
          v * (((cellBox c).card : ℝ) / (A * B₀) - pref * vol) := by ring
      rw [hrew, abs_mul, abs_of_nonneg hv_nn]
      calc v * |((cellBox c).card : ℝ) / (A * B₀) - pref * vol|
          ≤ 1 * E_cell := mul_le_mul hv_le1 (hcell_eq c) (abs_nonneg _) zero_le_one
        _ = E_cell := one_mul E_cell
  have hcard_univ : ((Finset.univ : Finset (Fin M₁ × Fin M₁ × Fin M₂)).card : ℝ) =
      (M₁ : ℝ) ^ 2 * (M₂ : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  calc |∑ c : Fin M₁ × Fin M₁ × Fin M₂, _|
      ≤ ∑ c : Fin M₁ × Fin M₁ × Fin M₂, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin M₁ × Fin M₁ × Fin M₂, (E_cell + if c ∈ B_cells then vol else 0) :=
        Finset.sum_le_sum fun c _ => hper_cell c
    _ = ((Finset.univ : Finset (Fin M₁ × Fin M₁ × Fin M₂)).card : ℝ) * E_cell +
          (B_cells.card : ℝ) * vol := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
    _ = C_44 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) / (min A B₀) ^ (1 / 4 : ℝ) +
          225 * C_44 * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) +
          15 * (B_cells.card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by
        rw [hcard_univ]; dsimp only [E_cell, vol]
        field_simp [hM1_pos.ne', hM2_pos.ne', hAB_pos.ne']

/-- **Proposition 4.8 (Anisotropic Grid Averaging over `[1, 16] × [1, 2] × [0, 1)`)**:
For any `ε > 0`, there exists `C_err > 0` (depending only on `ε`) such that for any finite family
of paths `π ∈ P_set` with complex weights `w_path π`, squarefree moduli `S_path π ≤ S_max ≤ h`
coprime to `h`, line splittings `S_path π = S₀ π * S₂ π` (`Nat.Coprime (S₀ π) (S₂ π)`),
`l_crt π : ℤ`, and measurable `[0, 1]`-valued (in particular `{0, 1}`-valued) indicators
`ind π : ℝ × ℝ × ℝ → ℝ` constant on every cell of the `M₁ × M₁ × M₂` anisotropic grid outside a
boundary set `B_cells π` of cardinality at most `N_bdry`, the weighted basepoint sum matches
`(κ_h * ζ(2)⁻¹) * ∑ π, w_path π * (∏_{p ∣ S_path π} (p + 1)⁻¹) * ∭ ind π` up to
`(∑ π, ‖w_path π‖) * (C_err * M₁² * M₂ * h^ε * S_max^{3/4} / (min A B₀)^{1/4} +
  C_err * (M₂ / M₁) * h / (A * B₀) + C_err * N_bdry / (M₁² * M₂))`. -/
theorem prop48_anisotropic_grid_average {ε : ℝ} (hε : 0 < ε) :
    ∃ C_err : ℝ, 0 < C_err ∧
      ∀ {ι : Type*} (P_set : Finset ι)
        {h S_max M₁ M₂ N_bdry : ℕ} {A B₀ : ℝ}
        (w_path : ι → ℂ) (S_path S₀ S₂ : ι → ℕ) (l_crt : ι → ℤ)
        (ind : ι → ℝ × ℝ × ℝ → ℝ)
        (B_cells : ι → Finset (Fin M₁ × Fin M₁ × Fin M₂)),
        2 ≤ A → 2 ≤ B₀ → A ≤ (h : ℝ) → B₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * B₀ →
        1 ≤ M₁ → 1 ≤ M₂ → S_max ≤ h →
        (∀ q ∈ P_set,
          Squarefree (S_path q) ∧ S_path q ≤ S_max ∧ Nat.Coprime (S_path q) h ∧
          S_path q = S₀ q * S₂ q ∧ Nat.Coprime (S₀ q) (S₂ q)) →
        (∀ q ∈ P_set, Measurable (ind q) ∧ ∀ p, 0 ≤ ind q p ∧ ind q p ≤ 1) →
        (∀ q ∈ P_set, (B_cells q).card ≤ N_bdry ∧
          ∀ c : Fin M₁ × Fin M₁ × Fin M₂, c ∉ B_cells q →
            ∃ v : ℝ, ∀ p ∈ gridCell M₁ M₂ c, ind q p = v) →
        let T_sum : ℂ := ∑ q ∈ P_set, w_path q *
          ((∑ uv ∈ pathBasepoints h (S₀ q) (S₂ q) (l_crt q) A B₀,
              ind q ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ)
        ‖T_sum / ((A * B₀ : ℝ) : ℂ) -
          ((kappaH h * zeta2Inv : ℝ) : ℂ) *
            ∑ q ∈ P_set, w_path q *
              ((∏ p ∈ (S_path q).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind q (x, y, z) : ℝ) : ℂ)‖ ≤
        (∑ q ∈ P_set, ‖w_path q‖) *
          (C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) /
              (min A B₀) ^ (1 / 4 : ℝ) +
            C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) +
            C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))) := by
  obtain ⟨C_44, hC_44, h44⟩ := lemma44_basepoint_equidist_sets hε
  let C_err : ℝ := max (225 * C_44) 15
  have hC_err_pos : 0 < C_err := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C_err, hC_err_pos, ?_⟩
  intro ι P_set h S_max M₁ M₂ N_bdry A B₀ w_path S_path S₀ S₂ l_crt ind B_cells
    hA_lo hB_lo hA_le hB_le hh_le hM₁ hM₂ hSmax_le hS_data hind_data hB_data
  dsimp only
  let E_tot : ℝ :=
    C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) /
        (min A B₀) ^ (1 / 4 : ℝ) +
      C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) +
      C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
  let S_base : ι → ℝ := fun q =>
    ∑ uv ∈ pathBasepoints h (S₀ q) (S₂ q) (l_crt q) A B₀,
      ind q ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ))
  let P_path : ι → ℝ := fun q => ∏ p ∈ (S_path q).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
  let I_path : ι → ℝ := fun q =>
    ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind q (x, y, z)
  have hdiff_eq :
      (∑ q ∈ P_set, w_path q * (S_base q : ℂ)) / ((A * B₀ : ℝ) : ℂ) -
        ((kappaH h * zeta2Inv : ℝ) : ℂ) *
          ∑ q ∈ P_set, w_path q * (P_path q : ℂ) * (I_path q : ℂ) =
      ∑ q ∈ P_set, w_path q *
        ((S_base q / (A * B₀) - kappaH h * zeta2Inv * P_path q * I_path q : ℝ) : ℂ) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring
  rw [hdiff_eq]
  have hC1 : C_44 ≤ C_err := le_trans (by linarith) (le_max_left (225 * C_44) 15)
  have hC2 : 225 * C_44 ≤ C_err := le_max_left _ _
  have hC3 : (15 : ℝ) ≤ C_err := le_max_right _ _
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B₀ := by linarith
  have hmin_pos : 0 < min A B₀ := lt_min hA_pos hB_pos
  have hh_pos : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le hA_pos hA_le
  have hper : ∀ q ∈ P_set,
      |S_base q / (A * B₀) - kappaH h * zeta2Inv * P_path q * I_path q| ≤ E_tot := by
    intro q hq
    rcases hS_data q hq with ⟨hSqf, hSle, hScop, hSeq, hS02⟩
    rcases hind_data q hq with ⟨hmeas, hbd⟩
    rcases hB_data q hq with ⟨hBcard, hconst⟩
    have hpp := prop48_per_path (ε := ε) (C_44 := C_44) (l_crt := l_crt q)
      hC_44 hA_lo hB_lo hA_le hM₁ hM₂ hSle hmeas hbd hconst
      (fun ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ hI1l hI1h hI2l hI2h hI3l hI3h =>
        h44 hA_lo hB_lo hA_le hB_le hh_le hSqf (le_trans hSle hSmax_le) hScop hSeq hS02
          ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ ha₃ hab₃ hb₃ hI1l hI1h hI2l hI2h hI3l hI3h)
    have h1 : C_44 * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) /
          (min A B₀) ^ (1 / 4 : ℝ) ≤
        C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ ε * (S_max : ℝ) ^ (3 / 4 : ℝ) /
          (min A B₀) ^ (1 / 4 : ℝ) := by gcongr
    have h2 : 225 * C_44 * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) ≤
        C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) := by gcongr
    have h3 : 15 * ((B_cells q).card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
        C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by
      have hcardR : ((B_cells q).card : ℝ) ≤ (N_bdry : ℝ) := by exact_mod_cast hBcard
      gcongr
    exact hpp.trans (by dsimp only [E_tot]; linarith)
  calc ‖∑ q ∈ P_set, w_path q *
          ((S_base q / (A * B₀) - kappaH h * zeta2Inv * P_path q * I_path q : ℝ) : ℂ)‖
      ≤ ∑ q ∈ P_set, ‖w_path q *
          ((S_base q / (A * B₀) - kappaH h * zeta2Inv * P_path q * I_path q : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ q ∈ P_set, ‖w_path q‖ *
          |S_base q / (A * B₀) - kappaH h * zeta2Inv * P_path q * I_path q| := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ q ∈ P_set, ‖w_path q‖ * E_tot :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hper q hq) (norm_nonneg _)
    _ = (∑ q ∈ P_set, ‖w_path q‖) * E_tot := (Finset.sum_mul _ _ _).symm

/-- **Lipschitz Boundary-Cell Count Bound**: on the `M₁ × M₁ × M₂` anisotropic grid
(`h₁ = 15 / M₁`, `h₂ = 1 / M₂`), a graph `t₀ = γ(s, r̃)` satisfying the Lipschitz bound
`|γ(s₁, r₁) - γ(s₂, r₂)| ≤ G_lip * (|s₁ - s₂| + |r₁ - r₂|)` on `[1, 16] × [0, 1]` intersects at most
`30 * M₁ * M₂ * (1 + G_lip * (h₁ + h₂) / h₁)` cells, contributing total volume at most
`30 * (h₁ + G_lip * (h₁ + h₂))`. -/
theorem boundary_cells_lipschitz_le {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {G_lip : ℝ} (hG : 0 ≤ G_lip) {γ : ℝ → ℝ → ℝ}
    (hγ : ∀ s₁ ∈ Set.Icc (1 : ℝ) 16, ∀ s₂ ∈ Set.Icc (1 : ℝ) 16,
      ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |γ s₁ r₁ - γ s₂ r₂| ≤ G_lip * (|s₁ - s₂| + |r₁ - r₂|)) :
    let h₁ : ℝ := 15 / (M₁ : ℝ)
    let h₂ : ℝ := 1 / (M₂ : ℝ)
    let B_graph : Finset (Fin M₁ × Fin M₁ × Fin M₂) :=
      Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.2.1 = γ p.1 p.2.2
    (B_graph.card : ℝ) ≤ 30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) ∧
    (B_graph.card : ℝ) * (15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))) ≤ 30 * (h₁ + G_lip * (h₁ + h₂)) := by
  dsimp only
  let h₁ : ℝ := 15 / (M₁ : ℝ)
  let h₂ : ℝ := 1 / (M₂ : ℝ)
  let B_graph : Finset (Fin M₁ × Fin M₁ × Fin M₂) :=
    Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.2.1 = γ p.1 p.2.2
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1_pos : 0 < h₁ := div_pos (by norm_num) hM1_pos
  have hh2_pos : 0 < h₂ := div_pos one_pos hM2_pos
  let Δ : ℝ := G_lip * (h₁ + h₂)
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hG (by linarith)
  -- For each `(i, k) : Fin M₁ × Fin M₂`, bound the number of `j : Fin M₁` with `(i, j, k) ∈ B_graph`.
  have hfib_le : ∀ ik : Fin M₁ × Fin M₂,
      (((Finset.univ : Finset (Fin M₁)).filter fun j => (ik.1, j, ik.2) ∈ B_graph).card : ℝ) ≤
      30 * (1 + Δ / h₁) := by
    rintro ⟨i, k⟩
    let s₀ : ℝ := gridXLo M₁ i
    let r₀ : ℝ := gridZLo M₂ k
    let y₀ : ℝ := γ s₀ r₀
    have hs0_mem : s₀ ∈ Set.Icc (1 : ℝ) 16 := by
      have hb := gridX_bounds hM₁ i
      exact ⟨hb.1, by linarith [hb.2.1, hb.2.2]⟩
    have hr0_mem : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
      have hb := gridZ_bounds hM₂ k
      exact ⟨hb.1, le_trans hb.2.1.le hb.2.2⟩
    let L : ℤ := Int.ceil ((M₁ : ℝ) * (y₀ - 1 - Δ) - 1)
    let U : ℤ := Int.floor ((M₁ : ℝ) * (y₀ - 1 + Δ))
    have hinj : (((Finset.univ : Finset (Fin M₁)).filter fun j => (i, j, k) ∈ B_graph).card : ℕ) ≤
        (Finset.Icc L U).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin M₁ => (j.val : ℤ)) ?_
        (fun j₁ _ j₂ _ heq => Fin.ext (Int.ofNat.inj heq))
      intro j hj
      have hjB : (i, j, k) ∈ B_graph := (Finset.mem_filter.mp hj).2
      rcases (Finset.mem_filter.mp hjB).2 with ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, hy_eq⟩
      dsimp only at hx hy hz hy_eq
      have hx_sub : x ∈ Set.Icc (gridXLo M₁ i) (gridXHi M₁ i) := gridX_sub_Icc M₁ i hx
      have hy_sub : y ∈ Set.Icc (gridYLo M₁ j) (gridYHi M₁ j) := gridY_sub_Icc M₁ j hy
      have hz_sub : z ∈ Set.Icc (gridZLo M₂ k) (gridZHi M₂ k) := Set.Ico_subset_Icc_self hz
      have hx_full : x ∈ Set.Icc (1 : ℝ) 16 := gridX_sub_full hM₁ i hx
      have hz_full : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self (gridZ_sub_Ico hM₂ k hz)
      have hx_dist : |x - s₀| ≤ h₁ := by
        have hlen := gridX_hi_sub_lo M₁ i
        rw [abs_of_nonneg (sub_nonneg.mpr hx_sub.1)]
        dsimp only [s₀, h₁]; linarith [hx_sub.2]
      have hz_dist : |z - r₀| ≤ h₂ := by
        have hlen := gridZ_hi_sub_lo M₂ k
        rw [abs_of_nonneg (sub_nonneg.mpr hz_sub.1)]
        dsimp only [r₀, h₂]; linarith [hz_sub.2]
      have hy_dist : |y - y₀| ≤ Δ := by
        rw [hy_eq]
        calc |γ x z - γ s₀ r₀|
            ≤ G_lip * (|x - s₀| + |z - r₀|) := hγ x hx_full s₀ hs0_mem z hz_full r₀ hr0_mem
          _ ≤ G_lip * (h₁ + h₂) := mul_le_mul_of_nonneg_left (add_le_add hx_dist hz_dist) hG
      have hy_lo_bd : y₀ - Δ ≤ y := by linarith [(abs_le.mp hy_dist).1]
      have hy_hi_bd : y ≤ y₀ + Δ := by linarith [(abs_le.mp hy_dist).2]
      have hj_lo : (M₁ : ℝ) * (y₀ - 1 - Δ) - 1 ≤ (j.val : ℝ) := by
        have h1 : y ≤ 1 + ((j.val : ℝ) + 1) * (1 / (M₁ : ℝ)) := by
          have := hy_sub.2; unfold gridYHi at this; push_cast at this; exact this
        have h2 : y₀ - 1 - Δ ≤ ((j.val : ℝ) + 1) / (M₁ : ℝ) := by
          have hrew : ((j.val : ℝ) + 1) * (1 / (M₁ : ℝ)) = ((j.val : ℝ) + 1) / (M₁ : ℝ) := by ring
          linarith
        rw [le_div_iff₀ hM1_pos] at h2
        linarith
      have hj_hi : (j.val : ℝ) ≤ (M₁ : ℝ) * (y₀ - 1 + Δ) := by
        have h1 : 1 + (j.val : ℝ) * (1 / (M₁ : ℝ)) ≤ y := hy_sub.1
        have h2 : (j.val : ℝ) / (M₁ : ℝ) ≤ y₀ - 1 + Δ := by
          have hrew : (j.val : ℝ) * (1 / (M₁ : ℝ)) = (j.val : ℝ) / (M₁ : ℝ) := by ring
          linarith
        rw [div_le_iff₀ hM1_pos] at h2
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast hj_lo),
        Int.le_floor.mpr (by exact_mod_cast hj_hi)⟩)
    have hIcc_le : ((Finset.Icc L U).card : ℝ) ≤ 2 + 2 * (M₁ : ℝ) * Δ := by
      by_cases hLU : L ≤ U
      · have hcard : ((Finset.Icc L U).card : ℝ) = (U : ℝ) - (L : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ U + 1 - L := by omega
          have hcast : ((U + 1 - L).toNat : ℤ) = U + 1 - L := Int.toNat_of_nonneg hnn
          have hR : (((U + 1 - L).toNat : ℕ) : ℝ) = ((U + 1 - L : ℤ) : ℝ) := by exact_mod_cast hcast
          rw [hR]; push_cast; ring
        rw [hcard]
        have hU_le : (U : ℝ) ≤ (M₁ : ℝ) * (y₀ - 1 + Δ) := Int.floor_le _
        have hL_ge : (M₁ : ℝ) * (y₀ - 1 - Δ) - 1 ≤ (L : ℝ) := Int.le_ceil _
        linarith
      · rw [Finset.Icc_eq_empty hLU, Finset.card_empty, Nat.cast_zero]
        positivity
    have hM1_eq : (M₁ : ℝ) * Δ = 15 * (Δ / h₁) := by
      dsimp only [h₁]; field_simp [hM1_pos.ne']
    have hcast : (((Finset.univ : Finset (Fin M₁)).filter fun j => (i, j, k) ∈ B_graph).card : ℝ) ≤
        ((Finset.Icc L U).card : ℝ) := by exact_mod_cast hinj
    linarith [hIcc_le, hM1_eq, div_nonneg hΔ_nn hh1_pos.le]
  -- Sum the fiber bound over `(i, k) : Fin M₁ × Fin M₂`.
  have hB_eq : B_graph.card =
      ∑ ik : Fin M₁ × Fin M₂,
        ((Finset.univ : Finset (Fin M₁)).filter fun j => (ik.1, j, ik.2) ∈ B_graph).card := by
    have hbi : B_graph =
        (Finset.univ : Finset (Fin M₁ × Fin M₂)).biUnion fun ik =>
          ((Finset.univ : Finset (Fin M₁)).filter fun j => (ik.1, j, ik.2) ∈ B_graph).image
            fun j => (ik.1, j, ik.2) := by
      ext ⟨i, j, k⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨(i, k), j, h, rfl, rfl, rfl⟩
      · rintro ⟨⟨i', k'⟩, j', hj', rfl, rfl, rfl⟩; exact hj'
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun ik _ => Finset.card_image_of_injective _
        (fun j₁ j₂ heq => (Prod.mk.inj (Prod.mk.inj heq).2).1)
    · intro ik₁ _ ik₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨j₂, _, heq⟩
      have h1 : ik₂.1 = ik₁.1 := congrArg (Prod.fst : Fin M₁ × Fin M₁ × Fin M₂ → Fin M₁) heq
      have h2 : ik₂.2 = ik₁.2 := congrArg (fun p : Fin M₁ × Fin M₁ × Fin M₂ => p.2.2) heq
      exact hne (Prod.ext h1.symm h2.symm)
  have hcount_bd : (B_graph.card : ℝ) ≤ 30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) := by
    rw [hB_eq, Nat.cast_sum]
    calc ∑ ik : Fin M₁ × Fin M₂,
            (((Finset.univ : Finset (Fin M₁)).filter fun j => (ik.1, j, ik.2) ∈ B_graph).card : ℝ)
        ≤ ∑ _ik : Fin M₁ × Fin M₂, (30 * (1 + Δ / h₁)) := Finset.sum_le_sum fun ik _ => hfib_le ik
      _ = ((Finset.univ : Finset (Fin M₁ × Fin M₂)).card : ℝ) * (30 * (1 + Δ / h₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) := by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
          dsimp only [Δ]; ring
  refine ⟨hcount_bd, ?_⟩
  have hvol_nn : 0 ≤ 15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by positivity
  calc (B_graph.card : ℝ) * (15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)))
      ≤ (30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁)) *
          (15 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcount_bd hvol_nn
    _ = 30 * (h₁ + G_lip * (h₁ + h₂)) := by
        dsimp only [h₁]
        field_simp [hM1_pos.ne', hM2_pos.ne']

end

end GoldbachE9
