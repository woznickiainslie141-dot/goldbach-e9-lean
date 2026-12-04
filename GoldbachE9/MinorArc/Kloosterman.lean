import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Kloosterman Sums, Elementary `q^{3/4}` Bounds, and Modular Hyperbola Counting (Lemma K)

This module formalizes:
1. Additive characters `eMod`, `eZMod` and Kloosterman sums `kloostermanSum`.
2. CRT multiplicativity for coprime moduli `q₁, q₂`.
3. Elementary `p^{3/4}` bound for primes via the elementary squaring identity and Parseval.
4. Elementary `p^{k * 3/4}` bound for prime powers `p^k` (`k ≥ 2`) via Hensel/additive linearization,
   plus the Ramanujan sum bound `‖kloostermanSum q m 0‖ ≤ Nat.gcd m.natAbs q`.
5. General modulus bound `‖kloostermanSum q a b‖ ≤ τ(q)^2 * q^{3/4} * gcd(a, b, q)^{1/4}`.
6. Lemma K: Modular hyperbola counting in integer boxes `Icc A₁ B₁ ×ˢ Icc A₂ B₂`.
-/

namespace GoldbachE9

open scoped BigOperators
open Complex Real Finset

/-! ## Section 1: Additive Characters and Kloosterman Sums -/

/-- The standard additive character `e(m / q) = exp(2πi m / q)`. -/
noncomputable def eMod (q : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ))

/-- The additive character `e(x / q)` on `ZMod q`. -/
noncomputable def eZMod {q : ℕ} [NeZero q] (x : ZMod q) : ℂ :=
  eMod q (x.val : ℤ)

/-- The Kloosterman sum `K(a, b; q) = ∑_{x ∈ (ZMod q)ˣ} e((a x + b x⁻¹) / q)`.
Returns `0` for `q = 0`. -/
noncomputable def kloostermanSum (q : ℕ) (a b : ℤ) : ℂ :=
  if hq : q = 0 then 0
  else
    haveI : NeZero q := ⟨hq⟩
    ∑ x : (ZMod q)ˣ,
      eMod q (a * ((x : ZMod q).val : ℤ) + b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ))

lemma kloostermanSum_eq_sum (q : ℕ) [NeZero q] (a b : ℤ) :
    kloostermanSum q a b =
      ∑ x : (ZMod q)ˣ,
        Complex.exp (2 * Real.pi * Complex.I *
          ((a * ((x : ZMod q).val : ℤ) +
            b * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ℂ) / (q : ℂ)) := by
  unfold kloostermanSum eMod
  simp [NeZero.ne q]

lemma eMod_zero (q : ℕ) : eMod q 0 = 1 := by
  simp [eMod]

lemma eMod_add (q : ℕ) (m n : ℤ) : eMod q (m + n) = eMod q m * eMod q n := by
  unfold eMod
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eMod_neg (q : ℕ) (m : ℤ) : eMod q (-m) = (eMod q m)⁻¹ := by
  unfold eMod
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eMod_sub (q : ℕ) (m n : ℤ) : eMod q (m - n) = eMod q m * (eMod q n)⁻¹ := by
  rw [sub_eq_add_neg, eMod_add, eMod_neg]

lemma norm_eMod (q : ℕ) (m : ℤ) : ‖eMod q m‖ = 1 := by
  unfold eMod
  have h : (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
      (((2 * Real.pi * (m : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_eMod (q : ℕ) (m : ℤ) : starRingEnd ℂ (eMod q m) = eMod q (-m) := by
  unfold eMod
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, map_ofNat]
  push_cast
  ring

lemma eMod_add_mul (q : ℕ) (hq : q ≠ 0) (m k : ℤ) : eMod q (m + (q : ℤ) * k) = eMod q m := by
  rw [eMod_add]
  have h1 : eMod q ((q : ℤ) * k) = 1 := by
    unfold eMod
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hexp : 2 * Real.pi * Complex.I * (((q : ℤ) * k : ℤ) : ℂ) / (q : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hqC]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

lemma eMod_eq_of_zmod_eq {q : ℕ} [NeZero q] {m n : ℤ} (h : (m : ZMod q) = (n : ZMod q)) :
    eMod q m = eMod q n := by
  have hdvd : (q : ℤ) ∣ m - n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hm : m = n + (q : ℤ) * k := by linarith
  rw [hm, eMod_add_mul q (NeZero.ne q)]

lemma eZMod_intCast {q : ℕ} [NeZero q] (m : ℤ) : eZMod (m : ZMod q) = eMod q m := by
  unfold eZMod
  apply eMod_eq_of_zmod_eq
  simp

lemma eZMod_natCast {q : ℕ} [NeZero q] (n : ℕ) : eZMod (n : ZMod q) = eMod q (n : ℤ) := by
  simpa using eZMod_intCast (q := q) (n : ℤ)

@[simp]
lemma eZMod_zero {q : ℕ} [NeZero q] : eZMod (0 : ZMod q) = 1 := by
  rw [← Int.cast_zero, eZMod_intCast, eMod_zero]

lemma eZMod_add {q : ℕ} [NeZero q] (x y : ZMod q) : eZMod (x + y) = eZMod x * eZMod y := by
  have hx : ((x.val : ℤ) : ZMod q) = x := by simp
  have hy : ((y.val : ℤ) : ZMod q) = y := by simp
  conv_lhs => rw [← hx, ← hy, ← Int.cast_add, eZMod_intCast]
  rw [eMod_add]
  rfl

lemma eZMod_neg {q : ℕ} [NeZero q] (x : ZMod q) : eZMod (-x) = (eZMod x)⁻¹ := by
  have hx : ((x.val : ℤ) : ZMod q) = x := by simp
  conv_lhs => rw [← hx, ← Int.cast_neg, eZMod_intCast]
  rw [eMod_neg]
  rfl

lemma eZMod_sub {q : ℕ} [NeZero q] (x y : ZMod q) : eZMod (x - y) = eZMod x * (eZMod y)⁻¹ := by
  rw [sub_eq_add_neg, eZMod_add, eZMod_neg]

lemma norm_eZMod {q : ℕ} [NeZero q] (x : ZMod q) : ‖eZMod x‖ = 1 :=
  norm_eMod q (x.val : ℤ)

lemma star_eZMod {q : ℕ} [NeZero q] (x : ZMod q) : starRingEnd ℂ (eZMod x) = eZMod (-x) := by
  rw [eZMod, star_eMod, ← eZMod_intCast]
  simp

lemma eZMod_ne_one_of_ne_zero {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    eZMod a ≠ 1 := by
  unfold eZMod eMod
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero two_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have hval : ((a.val : ℤ) : ℂ) / (q : ℂ) = (n : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I) * (((a.val : ℤ) : ℂ) / (q : ℂ)) =
        (2 * Real.pi * Complex.I) * (n : ℂ) := by
      have : 2 * Real.pi * Complex.I * ((a.val : ℤ) : ℂ) / (q : ℂ) =
          (2 * Real.pi * Complex.I) * (((a.val : ℤ) : ℂ) / (q : ℂ)) := by ring
      rw [← this, hn]
      ring
    exact mul_left_cancel₀ h2piI h1
  have hval2 : ((a.val : ℤ) : ℂ) = (n : ℂ) * (q : ℂ) := by
    rwa [div_eq_iff hqC] at hval
  have hvalZ : (a.val : ℤ) = n * (q : ℤ) := by
    exact_mod_cast hval2
  have hpos : 0 < a.val :=
    Nat.pos_of_ne_zero (fun h0 => ha (by rw [← ZMod.natCast_zmod_val a, h0]; simp))
  have hlt : a.val < q := a.val_lt
  have h1 : (0 : ℤ) < n * (q : ℤ) := by omega
  have h2 : n * (q : ℤ) < (q : ℤ) := by omega
  have hn1 : 1 ≤ n := by nlinarith
  nlinarith

/-- Discrete Fourier orthogonality on `ZMod q`. -/
lemma sum_eZMod_mul {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ x : ZMod q, eZMod (a * x) = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift : eZMod a * ∑ x : ZMod q, eZMod (a * x) = ∑ x : ZMod q, eZMod (a * x) := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod q, eZMod a * eZMod (a * x) = eZMod (a * (x + 1)) := by
        intro x
        rw [← eZMod_add]
        ring_nf
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ (fun _ => rfl)
    have hsub : (eZMod a - 1) * ∑ x : ZMod q, eZMod (a * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eZMod_ne_one_of_ne_zero ha))

lemma kloostermanSum_eq_sum_eZMod (q : ℕ) [NeZero q] (a b : ℤ) :
    kloostermanSum q a b =
      ∑ x : (ZMod q)ˣ,
        eZMod ((a : ZMod q) * (x : ZMod q) + (b : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  unfold kloostermanSum
  simp only [NeZero.ne q, ↓reduceDIte]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← eZMod_intCast]
  congr 1
  simp

lemma kloostermanSum_congr_mod {q : ℕ} [NeZero q] {a₁ a₂ b₁ b₂ : ℤ}
    (ha : (a₁ : ZMod q) = (a₂ : ZMod q)) (hb : (b₁ : ZMod q) = (b₂ : ZMod q)) :
    kloostermanSum q a₁ b₁ = kloostermanSum q a₂ b₂ := by
  simp only [kloostermanSum_eq_sum_eZMod, ha, hb]

lemma kloostermanSum_comm (q : ℕ) (a b : ℤ) :
    kloostermanSum q a b = kloostermanSum q b a := by
  by_cases hq : q = 0
  · simp [kloostermanSum, hq]
  have : NeZero q := ⟨hq⟩
  simp only [kloostermanSum_eq_sum_eZMod]
  refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ ?_
  intro x
  simp [add_comm]

lemma kloostermanSum_neg (q : ℕ) (a b : ℤ) :
    kloostermanSum q (-a) (-b) = kloostermanSum q a b := by
  by_cases hq : q = 0
  · simp [kloostermanSum, hq]
  have : NeZero q := ⟨hq⟩
  simp only [kloostermanSum_eq_sum_eZMod]
  refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod q)ˣ)) _ _ ?_
  intro x
  have hinv : ((-1 : (ZMod q)ˣ) * x)⁻¹ = (-1 : (ZMod q)ˣ) * x⁻¹ := by
    rw [mul_inv_rev]
    have : (-1 : (ZMod q)ˣ)⁻¹ = -1 := by ext; simp
    rw [this, mul_comm]
  change eZMod (((-a : ℤ) : ZMod q) * (x : ZMod q) + ((-b : ℤ) : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) =
    eZMod ((a : ZMod q) * (((-1 : (ZMod q)ˣ) * x : (ZMod q)ˣ) : ZMod q) +
      (b : ZMod q) * ((((-1 : (ZMod q)ˣ) * x)⁻¹ : (ZMod q)ˣ) : ZMod q))
  rw [hinv]
  simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_neg]
  congr 1
  ring

lemma star_kloostermanSum (q : ℕ) (a b : ℤ) :
    starRingEnd ℂ (kloostermanSum q a b) = kloostermanSum q a b := by
  by_cases hq : q = 0
  · simp [kloostermanSum, hq]
  have : NeZero q := ⟨hq⟩
  conv_rhs => rw [← kloostermanSum_neg]
  simp only [kloostermanSum_eq_sum_eZMod, map_sum, star_eZMod]
  refine Finset.sum_congr rfl ?_
  intro x _
  congr 1
  simp only [Int.cast_neg]
  ring

lemma kloostermanSum_one (a b : ℤ) : kloostermanSum 1 a b = 1 := by
  rw [kloostermanSum_eq_sum_eZMod]
  have hcard : Fintype.card (ZMod 1)ˣ = 1 := by
    rw [ZMod.card_units_eq_totient]; norm_num
  have hsub : Subsingleton (ZMod 1)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  rw [Fintype.sum_unique]
  have h0 : ((a : ZMod 1) * ((default : (ZMod 1)ˣ) : ZMod 1) +
      (b : ZMod 1) * (((default : (ZMod 1)ˣ)⁻¹ : (ZMod 1)ˣ) : ZMod 1)) = 0 :=
    Subsingleton.elim _ _
  rw [h0, eZMod_zero]

lemma kloostermanSum_zero_zero (q : ℕ) [NeZero q] :
    kloostermanSum q 0 0 = (Nat.totient q : ℂ) := by
  rw [kloostermanSum_eq_sum_eZMod]
  simp [ZMod.card_units_eq_totient]

lemma kloostermanSum_mul_unit {q : ℕ} [NeZero q] (a b : ℤ) (c : (ZMod q)ˣ) :
    kloostermanSum q (a * ((c : ZMod q).val : ℤ)) b =
      kloostermanSum q a (b * ((c : ZMod q).val : ℤ)) := by
  simp only [kloostermanSum_eq_sum_eZMod]
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ ?_
  intro x
  have hinv : (c * x)⁻¹ = c⁻¹ * x⁻¹ := by rw [mul_inv_rev, mul_comm]
  change eZMod (((a * ((c : ZMod q).val : ℤ) : ℤ) : ZMod q) * (x : ZMod q) +
      (b : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) =
    eZMod ((a : ZMod q) * ((c * x : (ZMod q)ˣ) : ZMod q) +
      ((b * ((c : ZMod q).val : ℤ) : ℤ) : ZMod q) * (((c * x)⁻¹ : (ZMod q)ˣ) : ZMod q))
  rw [hinv]
  simp only [Units.val_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 1
  have hc : (c : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    (a : ZMod q) * (c : ZMod q) * (x : ZMod q) + (b : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)
      = (a : ZMod q) * ((c : ZMod q) * (x : ZMod q)) +
          (b : ZMod q) * ((c : ZMod q) * ((c⁻¹ : (ZMod q)ˣ) : ZMod q)) *
            ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        rw [hc, mul_one, mul_assoc]
    _ = (a : ZMod q) * ((c : ZMod q) * (x : ZMod q)) +
          (b : ZMod q) * (c : ZMod q) * (((c⁻¹ : (ZMod q)ˣ) : ZMod q) *
            ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by ring

/-! ## Section 2: CRT Multiplicativity -/

lemma eMod_mul_coprime {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (m q₂_inv q₁_inv : ℤ)
    (hq₂_inv : (q₂_inv * (q₂ : ℤ) : ZMod q₁) = 1)
    (hq₁_inv : (q₁_inv * (q₁ : ℤ) : ZMod q₂) = 1) :
    eMod (q₁ * q₂) m = eMod q₁ (m * q₂_inv) * eMod q₂ (m * q₁_inv) := by
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have : NeZero q₂ := ⟨hq₂.ne'⟩
  have : NeZero (q₁ * q₂) := ⟨(Nat.mul_pos hq₁ hq₂).ne'⟩
  have hq₁C : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁.ne'
  have hq₂C : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne'
  have hprod : eMod q₁ (m * q₂_inv) * eMod q₂ (m * q₁_inv) =
      eMod (q₁ * q₂) (m * (q₂_inv * (q₂ : ℤ) + q₁_inv * (q₁ : ℤ))) := by
    unfold eMod
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hq₁C, hq₂C]
  rw [hprod]
  apply eMod_eq_of_zmod_eq
  apply (ZMod.chineseRemainder hcop).injective
  ext
  · simp only [map_intCast, Prod.fst_intCast]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero]
    have h2 : (q₂_inv : ZMod q₁) * (q₂ : ZMod q₁) = 1 := by
      simpa using hq₂_inv
    rw [h2, mul_one]
  · simp only [map_intCast, Prod.snd_intCast]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_add]
    have h1 : (q₁_inv : ZMod q₂) * (q₁ : ZMod q₂) = 1 := by
      simpa using hq₁_inv
    rw [h1, mul_one]

/-- CRT multiplicativity for Kloosterman sums. -/
theorem kloostermanSum_mul_coprime {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (a b q₂_inv q₁_inv : ℤ)
    (hq₂_inv : (q₂_inv * (q₂ : ℤ) : ZMod q₁) = 1)
    (hq₁_inv : (q₁_inv * (q₁ : ℤ) : ZMod q₂) = 1) :
    kloostermanSum (q₁ * q₂) a b =
      kloostermanSum q₁ (a * q₂_inv) (b * q₂_inv) *
        kloostermanSum q₂ (a * q₁_inv) (b * q₁_inv) := by
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have : NeZero q₂ := ⟨hq₂.ne'⟩
  have : NeZero (q₁ * q₂) := ⟨(Nat.mul_pos hq₁ hq₂).ne'⟩
  let eUnits : (ZMod (q₁ * q₂))ˣ ≃* (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  rw [kloostermanSum_eq_sum_eZMod, kloostermanSum_eq_sum_eZMod, kloostermanSum_eq_sum_eZMod]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eUnits.toEquiv _ _ ?_
  intro x
  have hcrt_fst : ∀ z : ZMod (q₁ * q₂), (ZMod.chineseRemainder hcop z).1 = ZMod.cast z := by
    intro z
    exact Prod.fst_zmod_cast z
  have hcrt_snd : ∀ z : ZMod (q₁ * q₂), (ZMod.chineseRemainder hcop z).2 = ZMod.cast z := by
    intro z
    exact Prod.snd_zmod_cast z
  have hx1 : ((eUnits x).1 : ZMod q₁) = ZMod.cast (x : ZMod (q₁ * q₂)) :=
    hcrt_fst (x : ZMod (q₁ * q₂))
  have hx2 : ((eUnits x).2 : ZMod q₂) = ZMod.cast (x : ZMod (q₁ * q₂)) :=
    hcrt_snd (x : ZMod (q₁ * q₂))
  have hx1_inv : (((eUnits x).1⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) =
      ZMod.cast ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) := by
    have : (eUnits x).1⁻¹ = (eUnits x⁻¹).1 := by
      rw [map_inv]; rfl
    rw [this]
    exact hcrt_fst ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))
  have hx2_inv : (((eUnits x).2⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) =
      ZMod.cast ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)) := by
    have : (eUnits x).2⁻¹ = (eUnits x⁻¹).2 := by
      rw [map_inv]; rfl
    rw [this]
    exact hcrt_snd ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))
  let m : ℤ := a * ((x : ZMod (q₁ * q₂)).val : ℤ) +
    b * (((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)).val : ℤ)
  have hlhs : eZMod ((a : ZMod (q₁ * q₂)) * (x : ZMod (q₁ * q₂)) +
      (b : ZMod (q₁ * q₂)) * ((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂))) = eMod (q₁ * q₂) m := by
    rw [← eZMod_intCast]
    congr 1
    simp [m]
  rw [hlhs, eMod_mul_coprime hq₁ hq₂ hcop m q₂_inv q₁_inv hq₂_inv hq₁_inv]
  change eMod q₁ (m * q₂_inv) * eMod q₂ (m * q₁_inv) =
    eZMod (((a * q₂_inv : ℤ) : ZMod q₁) * ((eUnits x).1 : ZMod q₁) +
      ((b * q₂_inv : ℤ) : ZMod q₁) * (((eUnits x).1⁻¹ : (ZMod q₁)ˣ) : ZMod q₁)) *
    eZMod (((a * q₁_inv : ℤ) : ZMod q₂) * ((eUnits x).2 : ZMod q₂) +
      ((b * q₁_inv : ℤ) : ZMod q₂) * (((eUnits x).2⁻¹ : (ZMod q₂)ˣ) : ZMod q₂))
  congr 1
  · rw [← eZMod_intCast]
    congr 1
    have hcast1 : (((x : ZMod (q₁ * q₂)).val : ℤ) : ZMod q₁) = ((eUnits x).1 : ZMod q₁) := by
      rw [hx1, Int.cast_natCast, ZMod.natCast_val]
    have hcast1' : ((((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)).val : ℤ) : ZMod q₁) =
        (((eUnits x).1⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := by
      rw [hx1_inv, Int.cast_natCast, ZMod.natCast_val]
    simp only [m, Int.cast_mul, Int.cast_add, hcast1, hcast1']
    ring
  · rw [← eZMod_intCast]
    congr 1
    have hcast2 : (((x : ZMod (q₁ * q₂)).val : ℤ) : ZMod q₂) = ((eUnits x).2 : ZMod q₂) := by
      rw [hx2, Int.cast_natCast, ZMod.natCast_val]
    have hcast2' : ((((x⁻¹ : (ZMod (q₁ * q₂))ˣ) : ZMod (q₁ * q₂)).val : ℤ) : ZMod q₂) =
        (((eUnits x).2⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
      rw [hx2_inv, Int.cast_natCast, ZMod.natCast_val]
    simp only [m, Int.cast_mul, Int.cast_add, hcast2, hcast2']
    ring

/-- CRT multiplicativity using canonical modular inverses `((q₂ : ZMod q₁)⁻¹.val : ℤ)` and
`((q₁ : ZMod q₂)⁻¹.val : ℤ)`. -/
theorem kloostermanSum_mul_coprime_inv {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) (a b : ℤ) :
    kloostermanSum (q₁ * q₂) a b =
      kloostermanSum q₁ (a * (((q₂ : ZMod q₁)⁻¹.val : ℕ) : ℤ))
        (b * (((q₂ : ZMod q₁)⁻¹.val : ℕ) : ℤ)) *
      kloostermanSum q₂ (a * (((q₁ : ZMod q₂)⁻¹.val : ℕ) : ℤ))
        (b * (((q₁ : ZMod q₂)⁻¹.val : ℕ) : ℤ)) := by
  have : NeZero q₁ := ⟨hq₁.ne'⟩
  have : NeZero q₂ := ⟨hq₂.ne'⟩
  apply kloostermanSum_mul_coprime hq₁ hq₂ hcop
  · push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one q₂ hcop.symm]
  · push_cast
    rw [ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one q₁ hcop]

/-! ## Section 3: Elementary `p^{3/4}` Bound for Primes -/

lemma kloostermanSum_two_norm (a b : ℤ) : ‖kloostermanSum 2 a b‖ = 1 := by
  rw [kloostermanSum_eq_sum_eZMod, Fintype.sum_unique]
  exact norm_eZMod _

theorem kloostermanSum_two_bound (a b : ℤ) :
    ‖kloostermanSum 2 a b‖ ≤
      4 * (2 : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd a b) 2 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [kloostermanSum_two_norm]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hg : (1 : ℝ) ≤ (Nat.gcd (Int.gcd a b) 2 : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (Int.gcd a b) (by norm_num)
  have h2 : (1 : ℝ) ≤ (Nat.gcd (Int.gcd a b) 2 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hg (by norm_num)
  nlinarith

lemma kloostermanSum_prime_dvd_both {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    kloostermanSum p a b = (p : ℂ) - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have ha0 : (a : ZMod p) = ((0 : ℤ) : ZMod p) := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
  have hb0 : (b : ZMod p) = ((0 : ℤ) : ZMod p) := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hb
  rw [kloostermanSum_congr_mod ha0 hb0, kloostermanSum_zero_zero, Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]

lemma sum_units_eZMod_prime {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : (ZMod p)ˣ, eZMod (a * (x : ZMod p)) = -1 := by
  have hbij : ∑ x : (ZMod p)ˣ, eZMod (a * (x : ZMod p)) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZMod (a * x) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod p)) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact Units.ext h
    · intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
    · intro x _; rfl
  rw [hbij, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : ZMod p)), sum_eZMod_mul]
  simp [ha]

lemma kloostermanSum_prime_dvd_right {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b) :
    kloostermanSum p a b = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hb
  rw [kloostermanSum_eq_sum_eZMod]
  simp only [hb0, zero_mul, add_zero]
  exact sum_units_eZMod_prime ha0

lemma kloostermanSum_prime_dvd_left {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    kloostermanSum p a b = -1 := by
  rw [kloostermanSum_comm]
  exact kloostermanSum_prime_dvd_right hp hb ha

/-- For an odd prime `p` and units `u, v ∈ (ZMod p)ˣ`, the number of ordered pairs
`(x, y) ∈ (ZMod p)ˣ × (ZMod p)ˣ` satisfying `x + y = u` and `x⁻¹ + y⁻¹ = v` is
`1 + legendreSym p (w * (w - 4))`, where `w = u * v`. -/
lemma card_kloosterman_fiber (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (u v : (ZMod p)ˣ) :
    ((Finset.univ.filter fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
      (xy.1 : ZMod p) + (xy.2 : ZMod p) = (u : ZMod p) ∧
      ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) = (v : ZMod p)).card : ℤ) =
    1 + legendreSym p ((((u * v : (ZMod p)ˣ) : ZMod p).val : ℤ) *
      ((((u * v : (ZMod p)ˣ) : ZMod p).val : ℤ) - 4)) := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  let d : ZMod p := (u : ZMod p) ^ 2 - 4 * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hcard :
      (Finset.univ.filter fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
        (xy.1 : ZMod p) + (xy.2 : ZMod p) = (u : ZMod p) ∧
        ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) = (v : ZMod p)).card =
      (Finset.univ.filter fun t : ZMod p => t ^ 2 = d).card := by
    refine Finset.card_bij (fun xy _ => 2 * (xy.1 : ZMod p) - (u : ZMod p)) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      rcases hxy with ⟨hsum, hinv⟩
      have hx_inv : ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.1 : ZMod p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hy_inv : ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.2 : ZMod p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hv_inv : (v : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hprod : (xy.1 : ZMod p) * (xy.2 : ZMod p) =
          (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        have h1 : (v : ZMod p) * ((xy.1 : ZMod p) * (xy.2 : ZMod p)) = (u : ZMod p) := by
          rw [← hinv, ← hsum]
          calc
            (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((xy.1 : ZMod p) * (xy.2 : ZMod p))
              = (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.1 : ZMod p)) * (xy.2 : ZMod p) +
                (((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.2 : ZMod p)) * (xy.1 : ZMod p) := by ring
            _ = (xy.1 : ZMod p) + (xy.2 : ZMod p) := by rw [hx_inv, hy_inv]; ring
        calc
          (xy.1 : ZMod p) * (xy.2 : ZMod p)
            = ((v : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((xy.1 : ZMod p) * (xy.2 : ZMod p)) := by rw [hv_inv, one_mul]
          _ = ((v : ZMod p) * ((xy.1 : ZMod p) * (xy.2 : ZMod p))) *
                ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
          _ = (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [h1]
      dsimp only [d]
      have hy : (xy.2 : ZMod p) = (u : ZMod p) - (xy.1 : ZMod p) := eq_sub_of_add_eq' hsum
      rw [hy] at hprod
      linear_combination -4 * hprod
    · intro xy₁ h₁ xy₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have h2x : (2 : ZMod p) * (xy₁.1 : ZMod p) = (2 : ZMod p) * (xy₂.1 : ZMod p) := by
        linear_combination heq
      have hx : (xy₁.1 : ZMod p) = (xy₂.1 : ZMod p) := mul_left_cancel₀ h2ne h2x
      have hy : (xy₁.2 : ZMod p) = (xy₂.2 : ZMod p) := by
        linear_combination h₁.1 - h₂.1 - hx
      exact Prod.ext (Units.ext hx) (Units.ext hy)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      let x₀ : ZMod p := (t + (u : ZMod p)) * (2 : ZMod p)⁻¹
      let y₀ : ZMod p := ((u : ZMod p) - t) * (2 : ZMod p)⁻¹
      have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      have hsum : x₀ + y₀ = (u : ZMod p) := by
        dsimp only [x₀, y₀]
        calc
          (t + (u : ZMod p)) * (2 : ZMod p)⁻¹ + ((u : ZMod p) - t) * (2 : ZMod p)⁻¹
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (u : ZMod p) := by ring
          _ = (u : ZMod p) := by rw [h2mul, one_mul]
      have hprod : x₀ * y₀ = (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        dsimp only [x₀, y₀]
        have h4 : (4 : ZMod p) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) = 1 := by
          calc
            (4 : ZMod p) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹)
              = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
            _ = 1 := by rw [h2mul, mul_one]
        calc
          (t + (u : ZMod p)) * (2 : ZMod p)⁻¹ * (((u : ZMod p) - t) * (2 : ZMod p)⁻¹)
            = ((u : ZMod p) ^ 2 - t ^ 2) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
          _ = ((u : ZMod p) ^ 2 - d) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by rw [ht]
          _ = ((4 : ZMod p) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹)) *
                ((u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) := by dsimp only [d]; ring
          _ = (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [h4, one_mul]
      have hprod_ne : x₀ * y₀ ≠ 0 := by
        rw [hprod]
        exact mul_ne_zero (Units.ne_zero u) (Units.ne_zero v⁻¹)
      have hx₀ : x₀ ≠ 0 := left_ne_zero_of_mul hprod_ne
      have hy₀ : y₀ ≠ 0 := right_ne_zero_of_mul hprod_ne
      let x : (ZMod p)ˣ := Units.mk0 x₀ hx₀
      let y : (ZMod p)ˣ := Units.mk0 y₀ hy₀
      refine ⟨(x, y), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hsum, ?_⟩
        have hx_inv : ((x⁻¹ : (ZMod p)ˣ) : ZMod p) * x₀ = 1 := by
          change ((x⁻¹ : (ZMod p)ˣ) : ZMod p) * (x : ZMod p) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hy_inv : ((y⁻¹ : (ZMod p)ˣ) : ZMod p) * y₀ = 1 := by
          change ((y⁻¹ : (ZMod p)ˣ) : ZMod p) * (y : ZMod p) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hv_inv : ((v⁻¹ : (ZMod p)ˣ) : ZMod p) * (v : ZMod p) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hmul : (((x⁻¹ : (ZMod p)ˣ) : ZMod p) + ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) * (x₀ * y₀) =
            (v : ZMod p) * (x₀ * y₀) := by
          calc
            (((x⁻¹ : (ZMod p)ˣ) : ZMod p) + ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) * (x₀ * y₀)
              = (((x⁻¹ : (ZMod p)ˣ) : ZMod p) * x₀) * y₀ +
                (((y⁻¹ : (ZMod p)ˣ) : ZMod p) * y₀) * x₀ := by ring
            _ = x₀ + y₀ := by rw [hx_inv, hy_inv]; ring
            _ = (u : ZMod p) := hsum
            _ = (u : ZMod p) * (((v⁻¹ : (ZMod p)ˣ) : ZMod p) * (v : ZMod p)) := by
              rw [hv_inv, mul_one]
            _ = (v : ZMod p) * ((u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
            _ = (v : ZMod p) * (x₀ * y₀) := by rw [hprod]
        exact mul_right_cancel₀ hprod_ne hmul
      · change 2 * x₀ - (u : ZMod p) = t
        dsimp only [x₀]
        calc
          2 * ((t + (u : ZMod p)) * (2 : ZMod p)⁻¹) - (u : ZMod p)
            = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (t + (u : ZMod p)) - (u : ZMod p) := by ring
          _ = t := by rw [h2mul]; ring
  rw [hcard]
  have hsqrt := legendreSym.card_sqrts p hp2 (d.val : ℤ)
  have hset : {x : ZMod p | x ^ 2 = ((d.val : ℤ) : ZMod p)}.toFinset =
      Finset.univ.filter fun t : ZMod p => t ^ 2 = d := by
    ext t
    simp
  rw [hset] at hsqrt
  rw [hsqrt, add_comm]
  congr 1
  -- Show `legendreSym p d.val = legendreSym p (w.val * (w.val - 4))` where `w = u * v`.
  let w : (ZMod p)ˣ := u * v
  have hd_eq : d = ((u * w⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2 * ((w : ZMod p) * ((w : ZMod p) - 4)) := by
    have hwinv : ((w⁻¹ : (ZMod p)ˣ) : ZMod p) * (w : ZMod p) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hw_eq : (w : ZMod p) = (u : ZMod p) * (v : ZMod p) := rfl
    have hwinv_eq : ((w⁻¹ : (ZMod p)ˣ) : ZMod p) =
        ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      have : w⁻¹ = u⁻¹ * v⁻¹ := by
        dsimp only [w]
        rw [mul_inv_rev, mul_comm]
      rw [this, Units.val_mul]
    have hu_inv : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hterm1 : (((u * w⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) * ((w : ZMod p) * (w : ZMod p)) =
        (u : ZMod p) ^ 2 := by
      simp only [Units.val_mul]
      calc
        ((u : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 * ((w : ZMod p) * (w : ZMod p))
          = (u : ZMod p) ^ 2 * (((w⁻¹ : (ZMod p)ˣ) : ZMod p) * (w : ZMod p)) ^ 2 := by ring
        _ = (u : ZMod p) ^ 2 := by rw [hwinv]; ring
    have hterm2 : (((u * w⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 2) * (w : ZMod p) =
        (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      simp only [Units.val_mul]
      calc
        ((u : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 * (w : ZMod p)
          = (u : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) *
              (((w⁻¹ : (ZMod p)ˣ) : ZMod p) * (w : ZMod p)) := by ring
        _ = (u : ZMod p) ^ 2 * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [hwinv, mul_one]
        _ = (u : ZMod p) * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
              ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [hwinv_eq]; ring
        _ = (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [hu_inv, mul_one]
    dsimp only [d]
    linear_combination -hterm1 + 4 * hterm2
  unfold legendreSym
  have hcast_d : (((d.val : ℤ) : ZMod p)) = d := by simp
  have hcast_w : ((((w : ZMod p).val : ℤ) * (((w : ZMod p).val : ℤ) - 4) : ℤ) : ZMod p) =
      (w : ZMod p) * ((w : ZMod p) - 4) := by
    push_cast
    simp
  rw [hcast_d, hcast_w, hd_eq, map_mul, quadraticChar_sq_one' (Units.ne_zero (u * w⁻¹)), one_mul]

/-- The 5-line elementary squaring identity for prime-modulus Kloosterman sums. -/
theorem kloostermanSum_prime_sq_identity (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    (kloostermanSum p a b) ^ 2 =
      (p : ℂ) + ∑ w ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ) *
          kloostermanSum p a (b * (w.val : ℤ)) := by
  have hp : p.Prime := Fact.out
  have ha' : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  rw [sq, kloostermanSum_eq_sum_eZMod]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hcombine : ∀ xy : (ZMod p)ˣ × (ZMod p)ˣ,
      eZMod ((a : ZMod p) * (xy.1 : ZMod p) + (b : ZMod p) * ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p)) *
      eZMod ((a : ZMod p) * (xy.2 : ZMod p) + (b : ZMod p) * ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
        (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
    intro xy
    rw [← eZMod_add]
    congr 1
    ring
  simp_rw [hcombine]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun xy : (ZMod p)ˣ × (ZMod p)ˣ => (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0)]
  -- Part 1: x + y = 0 gives (p - 1).
  have hpart1 :
      ∑ xy ∈ Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
          (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0),
        eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
          (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      (p : ℂ) - 1 := by
    have hterm : ∀ xy ∈ Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
        (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0),
        eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
          (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))) = 1 := by
      intro xy hxy
      have h0 : (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0 := (Finset.mem_filter.mp hxy).2
      have hy : xy.2 = -xy.1 := Units.ext (by rw [Units.val_neg]; linear_combination h0)
      have hinv0 : ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 := by
        rw [hy]
        have hneg : (-xy.1)⁻¹ = -(xy.1⁻¹) := by
          apply mul_left_cancel (a := -xy.1)
          simp
        rw [hneg, Units.val_neg, add_neg_cancel]
      rw [h0, hinv0]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
        (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0)).card = Fintype.card (ZMod p)ˣ := by
      refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
      · intro xy _; exact Finset.mem_univ _
      · intro xy₁ h₁ xy₂ h₂ heq
        have h01 : (xy₁.1 : ZMod p) + (xy₁.2 : ZMod p) = 0 := (Finset.mem_filter.mp h₁).2
        have h02 : (xy₂.1 : ZMod p) + (xy₂.2 : ZMod p) = 0 := (Finset.mem_filter.mp h₂).2
        have hy : (xy₁.2 : ZMod p) = (xy₂.2 : ZMod p) := by
          have hx : (xy₁.1 : ZMod p) = (xy₂.1 : ZMod p) := congrArg Units.val heq
          linear_combination h01 - h02 - hx
        exact Prod.ext heq (Units.ext hy)
      · intro x _
        refine ⟨(x, -x), ?_, rfl⟩
        simp
    rw [hcard, ZMod.card_units_eq_totient, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  -- Part 2: x + y ≠ 0, group by (u, v) = (x + y, x⁻¹ + y⁻¹) ∈ (ZMod p)ˣ × (ZMod p)ˣ.
  have hpart2 :
      ∑ xy ∈ Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
          ¬ (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0),
        eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
          (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      1 + ∑ w ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        (legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ) *
          kloostermanSum p a (b * (w.val : ℤ)) := by
    let S := Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
      ¬ (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0)
    -- Map each xy ∈ S to (u, v) ∈ (ZMod p)ˣ × (ZMod p)ˣ.
    have hinv_ne : ∀ xy : (ZMod p)ˣ × (ZMod p)ˣ,
        (xy.1 : ZMod p) + (xy.2 : ZMod p) ≠ 0 →
        ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := by
      intro xy hsum hinv
      have hx_inv : ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.1 : ZMod p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hy_inv : ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.2 : ZMod p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h0 : (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0 := by
        calc
          (xy.1 : ZMod p) + (xy.2 : ZMod p)
            = (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((xy.1 : ZMod p) * (xy.2 : ZMod p)) := by
              calc
                (xy.1 : ZMod p) + (xy.2 : ZMod p)
                  = (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.1 : ZMod p)) * (xy.2 : ZMod p) +
                    (((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) * (xy.2 : ZMod p)) * (xy.1 : ZMod p) := by
                      rw [hx_inv, hy_inv]; ring
                _ = _ := by ring
          _ = 0 := by rw [hinv, zero_mul]
      exact hsum h0
    let g : (ZMod p)ˣ × (ZMod p)ˣ → (ZMod p)ˣ × (ZMod p)ˣ := fun xy =>
      if h : (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0 then (1, 1)
      else (Units.mk0 _ h, Units.mk0 _ (hinv_ne xy h))
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := S) (t := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ))) (g := g)
      (fun _ _ => Finset.mem_univ _)
      (f := fun xy => eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
        (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))))).symm
    rw [hfib]
    have hfiber_eval : ∀ uv : (ZMod p)ˣ × (ZMod p)ˣ,
        ∑ xy ∈ S.filter (fun xy => g xy = uv),
          eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
            (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))) =
        (1 + (legendreSym p ((((uv.1 * uv.2 : (ZMod p)ˣ) : ZMod p).val : ℤ) *
            ((((uv.1 * uv.2 : (ZMod p)ˣ) : ZMod p).val : ℤ) - 4)) : ℂ)) *
          eZMod ((a : ZMod p) * (uv.1 : ZMod p) + (b : ZMod p) * (uv.2 : ZMod p)) := by
      intro uv
      have hfilt : S.filter (fun xy => g xy = uv) =
          Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
            (xy.1 : ZMod p) + (xy.2 : ZMod p) = (uv.1 : ZMod p) ∧
            ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) = (uv.2 : ZMod p)) := by
        ext xy
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hg⟩
          simp only [g, hne, ↓reduceDIte] at hg
          have h1 : Units.mk0 ((xy.1 : ZMod p) + (xy.2 : ZMod p)) hne = uv.1 := congrArg Prod.fst hg
          have h2 : Units.mk0 (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))
              (hinv_ne xy hne) = uv.2 := congrArg Prod.snd hg
          exact ⟨congrArg Units.val h1, congrArg Units.val h2⟩
        · rintro ⟨h1, h2⟩
          have hne : (xy.1 : ZMod p) + (xy.2 : ZMod p) ≠ 0 := by
            rw [h1]; exact Units.ne_zero uv.1
          refine ⟨hne, ?_⟩
          simp only [g, hne, ↓reduceDIte]
          exact Prod.ext (Units.ext h1) (Units.ext h2)
      rw [hfilt]
      have hconst : ∀ xy ∈ Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
            (xy.1 : ZMod p) + (xy.2 : ZMod p) = (uv.1 : ZMod p) ∧
            ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) = (uv.2 : ZMod p)),
          eZMod ((a : ZMod p) * ((xy.1 : ZMod p) + (xy.2 : ZMod p)) +
            (b : ZMod p) * (((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          eZMod ((a : ZMod p) * (uv.1 : ZMod p) + (b : ZMod p) * (uv.2 : ZMod p)) := by
        intro xy hxy
        rcases (Finset.mem_filter.mp hxy).2 with ⟨h1, h2⟩
        rw [h1, h2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hc := card_kloosterman_fiber p hp2 uv.1 uv.2
      have hcC : (((Finset.univ.filter fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
          (xy.1 : ZMod p) + (xy.2 : ZMod p) = (uv.1 : ZMod p) ∧
          ((xy.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((xy.2⁻¹ : (ZMod p)ˣ) : ZMod p) = (uv.2 : ZMod p)).card : ℕ) : ℂ) =
          1 + (legendreSym p ((((uv.1 * uv.2 : (ZMod p)ˣ) : ZMod p).val : ℤ) *
            ((((uv.1 * uv.2 : (ZMod p)ˣ) : ZMod p).val : ℤ) - 4)) : ℂ) := by
        exact_mod_cast hc
      rw [hcC]
    rw [Finset.sum_congr rfl (fun uv _ => hfiber_eval uv)]
    simp_rw [add_mul, one_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · -- First part: ∑_{(u, v)} eZMod(a u + b v) = (-1) * (-1) = 1.
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ u v : (ZMod p)ˣ,
          eZMod ((a : ZMod p) * (u : ZMod p) + (b : ZMod p) * (v : ZMod p)) =
          eZMod ((a : ZMod p) * (u : ZMod p)) * eZMod ((b : ZMod p) * (v : ZMod p)) := by
        intro u v; exact eZMod_add _ _
      simp_rw [hsplit, ← Finset.sum_mul_sum, sum_units_eZMod_prime ha', sum_units_eZMod_prime hb']
      ring
    · -- Second part: substitute w = u * v, i.e., v = u⁻¹ * w.
      rw [Fintype.sum_prod_type]
      have hreidx : ∀ u : (ZMod p)ˣ,
          ∑ v : (ZMod p)ˣ,
            (legendreSym p ((((u * v : (ZMod p)ˣ) : ZMod p).val : ℤ) *
              ((((u * v : (ZMod p)ˣ) : ZMod p).val : ℤ) - 4)) : ℂ) *
            eZMod ((a : ZMod p) * (u : ZMod p) + (b : ZMod p) * (v : ZMod p)) =
          ∑ w : (ZMod p)ˣ,
            (legendreSym p (((w : ZMod p).val : ℤ) * (((w : ZMod p).val : ℤ) - 4)) : ℂ) *
            eZMod ((a : ZMod p) * (u : ZMod p) +
              (b : ZMod p) * (w : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
        intro u
        refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ ?_
        intro v
        change _ = (legendreSym p ((((u * v : (ZMod p)ˣ) : ZMod p).val : ℤ) *
              ((((u * v : (ZMod p)ˣ) : ZMod p).val : ℤ) - 4)) : ℂ) *
            eZMod ((a : ZMod p) * (u : ZMod p) +
              (b : ZMod p) * ((u * v : (ZMod p)ˣ) : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
        congr 2
        have hu_inv : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        simp only [Units.val_mul]
        calc
          (a : ZMod p) * (u : ZMod p) + (b : ZMod p) * (v : ZMod p)
            = (a : ZMod p) * (u : ZMod p) +
                (b : ZMod p) * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (v : ZMod p) := by
              rw [hu_inv, mul_one]
          _ = (a : ZMod p) * (u : ZMod p) +
                (b : ZMod p) * ((u : ZMod p) * (v : ZMod p)) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
              ring
      simp_rw [hreidx]
      rw [Finset.sum_comm]
      have hfactor : ∀ w : (ZMod p)ˣ,
          ∑ u : (ZMod p)ˣ,
            (legendreSym p (((w : ZMod p).val : ℤ) * (((w : ZMod p).val : ℤ) - 4)) : ℂ) *
            eZMod ((a : ZMod p) * (u : ZMod p) +
              (b : ZMod p) * (w : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) =
          (legendreSym p (((w : ZMod p).val : ℤ) * (((w : ZMod p).val : ℤ) - 4)) : ℂ) *
            kloostermanSum p a (b * ((w : ZMod p).val : ℤ)) := by
        intro w
        rw [← Finset.mul_sum, kloostermanSum_eq_sum_eZMod]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro u _
        congr 1
        simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp_rw [hfactor]
      refine Finset.sum_bij (fun w _ => (w : ZMod p)) ?_ ?_ ?_ ?_
      · intro w _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ne_zero w⟩
      · intro w₁ _ w₂ _ h
        exact Units.ext h
      · intro w hw
        have hw0 : w ≠ 0 := (Finset.mem_filter.mp hw).2
        exact ⟨Units.mk0 w hw0, Finset.mem_univ _, rfl⟩
      · intro w _; rfl
  rw [hpart1, hpart2]
  ring

/-- Parseval identity for Kloosterman sums over a prime modulus. -/
theorem kloostermanSum_prime_parseval (p : ℕ) [Fact p.Prime] (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    ∑ w : ZMod p, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 = (p : ℝ) * ((p : ℝ) - 1) := by
  have hp : p.Prime := Fact.out
  have hb' : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  -- Lift equality to ℂ via `‖z‖^2 = z * conj z`.
  suffices hC : (∑ w : ZMod p, ((‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 : ℝ) : ℂ)) =
      (p : ℂ) * ((p : ℂ) - 1) by
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.sub_re,
      Complex.one_re, Complex.natCast_im, Complex.sub_im, Complex.one_im, sub_self, mul_zero,
      sub_zero] at hre
    exact hre
  have hnorm : ∀ w : ZMod p,
      ((‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 : ℝ) : ℂ) =
      kloostermanSum p a (b * (w.val : ℤ)) *
        starRingEnd ℂ (kloostermanSum p a (b * (w.val : ℤ))) := by
    intro w
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm, kloostermanSum_eq_sum_eZMod, map_sum, star_eZMod]
  have hexpand : ∀ w : ZMod p,
      (∑ x : (ZMod p)ˣ, eZMod ((a : ZMod p) * (x : ZMod p) +
        ((b * (w.val : ℤ) : ℤ) : ZMod p) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) *
      (∑ y : (ZMod p)ˣ, eZMod (-((a : ZMod p) * (y : ZMod p) +
        ((b * (w.val : ℤ) : ℤ) : ZMod p) * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
      ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        eZMod ((a : ZMod p) * ((x : ZMod p) - (y : ZMod p))) *
        eZMod (((b : ZMod p) * (((x⁻¹ : (ZMod p)ˣ) : ZMod p) - ((y⁻¹ : (ZMod p)ˣ) : ZMod p))) * w) := by
    intro w
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← eZMod_add, ← eZMod_add]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : ∀ x : (ZMod p)ˣ,
      ∑ w : ZMod p, ∑ y : (ZMod p)ˣ,
        eZMod ((a : ZMod p) * ((x : ZMod p) - (y : ZMod p))) *
        eZMod (((b : ZMod p) * (((x⁻¹ : (ZMod p)ˣ) : ZMod p) - ((y⁻¹ : (ZMod p)ˣ) : ZMod p))) * w) =
      (p : ℂ) := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : (ZMod p)ˣ,
        ∑ w : ZMod p,
          eZMod ((a : ZMod p) * ((x : ZMod p) - (y : ZMod p))) *
          eZMod (((b : ZMod p) * (((x⁻¹ : (ZMod p)ˣ) : ZMod p) - ((y⁻¹ : (ZMod p)ˣ) : ZMod p))) * w) =
        if y = x then (p : ℂ) else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_eZMod_mul]
      by_cases hyx : y = x
      · subst hyx
        simp only [sub_self, mul_zero, eZMod_zero, ↓reduceIte, one_mul]
      · have hne : (b : ZMod p) * (((x⁻¹ : (ZMod p)ˣ) : ZMod p) - ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) ≠ 0 := by
          apply mul_ne_zero hb'
          rw [sub_ne_zero]
          intro h
          have hinv : x⁻¹ = y⁻¹ := Units.ext h
          exact hyx (inv_injective hinv).symm
        simp only [hyx, hne, ↓reduceIte, mul_zero]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ x (fun _ => (p : ℂ))]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hswap]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp,
    nsmul_eq_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, mul_comm]

/-- Elementary Cauchy-Schwarz inequality `(∑_{x ∈ S} f x)^2 ≤ S.card * ∑_{x ∈ S} (f x)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
      2 * (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 - 2 * (∑ x ∈ S, f x) ^ 2 := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := fun x y => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- Elementary `p^{3/2}` bound for `‖K(a, b; p)‖^2` when `p` is an odd prime not dividing `a, b`. -/
theorem kloostermanSum_prime_sq_bound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a b : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ‖kloostermanSum p a b‖ ^ 2 ≤ 2 * (p : ℝ) ^ (3 / 2 : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  rw [← norm_pow, kloostermanSum_prime_sq_identity p hp2 a b ha hb]
  let S : Finset (ZMod p) := Finset.univ.filter (· ≠ 0)
  have htri :
      ‖(p : ℂ) + ∑ w ∈ S,
          (legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ) *
            kloostermanSum p a (b * (w.val : ℤ))‖ ≤
      (p : ℝ) + ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ := by
    calc
      ‖(p : ℂ) + ∑ w ∈ S,
          (legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ) *
            kloostermanSum p a (b * (w.val : ℤ))‖
        ≤ ‖(p : ℂ)‖ + ‖∑ w ∈ S,
            (legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ) *
              kloostermanSum p a (b * (w.val : ℤ))‖ := norm_add_le _ _
      _ ≤ (p : ℝ) + ∑ w ∈ S,
            ‖(legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ) *
              kloostermanSum p a (b * (w.val : ℤ))‖ := by
          rw [Complex.norm_natCast]
          gcongr
          exact norm_sum_le _ _
      _ ≤ (p : ℝ) + ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ := by
          gcongr with w _
          rw [norm_mul]
          have hleg : ‖(legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ)‖ ≤ 1 := by
            have hcases : legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) = 0 ∨
                legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) = 1 ∨
                legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) = -1 := by
              by_cases hz : (((w.val : ℤ) * ((w.val : ℤ) - 4) : ℤ) : ZMod p) = 0
              · left; exact (legendreSym.eq_zero_iff p _).mpr hz
              · right; exact legendreSym.eq_one_or_neg_one p hz
            rcases hcases with h | h | h
            · rw [h]; simp
            · rw [h]; simp
            · rw [h]; simp
          calc
            ‖(legendreSym p ((w.val : ℤ) * ((w.val : ℤ) - 4)) : ℂ)‖ *
                ‖kloostermanSum p a (b * (w.val : ℤ))‖
              ≤ 1 * ‖kloostermanSum p a (b * (w.val : ℤ))‖ := by gcongr
            _ = ‖kloostermanSum p a (b * (w.val : ℤ))‖ := one_mul _
  -- Bound the sum by Cauchy-Schwarz + Parseval.
  have hcs : (∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖) ^ 2 ≤
      (S.card : ℝ) * ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq S (fun w : ZMod p => ‖kloostermanSum p a (b * (w.val : ℤ))‖)
  have hScard : (S.card : ℝ) ≤ (p : ℝ) := by
    have : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at this
    exact_mod_cast this
  have hsum_sq : ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
    have hsub : ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 ≤
        ∑ w : ZMod p, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 := by
      refine Finset.sum_le_univ_sum_of_nonneg (fun w => sq_nonneg _)
    rw [kloostermanSum_prime_parseval p a b hb] at hsub
    nlinarith
  have hsq_le : (∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖) ^ 2 ≤
      ((p : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    have hrpow : ((p : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (p : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    rw [hrpow]
    calc
      (∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖) ^ 2
        ≤ (S.card : ℝ) * ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 := hcs
      _ ≤ (p : ℝ) * (p : ℝ) ^ 2 := by
          have h1 : 0 ≤ ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          nlinarith
      _ = (p : ℝ) ^ 3 := by ring
  have hsum_le : ∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖ ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by
    have hnonneg : 0 ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith [sq_nonneg ((∑ w ∈ S, ‖kloostermanSum p a (b * (w.val : ℤ))‖) - (p : ℝ) ^ (3 / 2 : ℝ))]
  have hp_le : (p : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
  linarith

/-- Uniform elementary `p^{3/4}` bound for all primes `p` and all `a, b : ℤ`. -/
theorem kloostermanSum_prime_bound {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    ‖kloostermanSum p a b‖ ≤
      4 * (p : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd a b) p : ℝ) ^ (1 / 4 : ℝ) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact kloostermanSum_two_bound a b
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hg_ge1 : (1 : ℝ) ≤ (Nat.gcd (Int.gcd a b) p : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right (Int.gcd a b) hp.pos
  have hg_rpow : (1 : ℝ) ≤ (Nat.gcd (Int.gcd a b) p : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hg_ge1 (by norm_num)
  have hp34_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow hp_ge1 (by norm_num)
  by_cases ha : (p : ℤ) ∣ a <;> by_cases hb : (p : ℤ) ∣ b
  · -- Both divisible by p
    rw [kloostermanSum_prime_dvd_both hp ha hb]
    have hnorm : ‖(p : ℂ) - 1‖ ≤ (p : ℝ) := by
      have hcast : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hgd : Nat.gcd (Int.gcd a b) p = p :=
      Nat.gcd_eq_right (Int.dvd_gcd ha hb)
    rw [hgd]
    have hsplit : (p : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      norm_num
    nlinarith
  · -- p ∣ a, ¬ p ∣ b
    rw [kloostermanSum_prime_dvd_left hp ha hb, norm_neg, norm_one]
    nlinarith
  · -- ¬ p ∣ a, p ∣ b
    rw [kloostermanSum_prime_dvd_right hp ha hb, norm_neg, norm_one]
    nlinarith
  · -- Neither divisible by p
    have hsq := kloostermanSum_prime_sq_bound p hp2 a b ha hb
    have hsq2 : ‖kloostermanSum p a b‖ ^ 2 ≤ (4 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
      have hr : ((p : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (p : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        norm_num
      have hnonneg : 0 ≤ (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc
        ‖kloostermanSum p a b‖ ^ 2 ≤ 2 * (p : ℝ) ^ (3 / 2 : ℝ) := hsq
        _ ≤ 16 * (p : ℝ) ^ (3 / 2 : ℝ) := by linarith
        _ = (4 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by rw [mul_pow, hr]; norm_num
    have h1 : ‖kloostermanSum p a b‖ ≤ 4 * (p : ℝ) ^ (3 / 4 : ℝ) := by
      have hpos : 0 ≤ 4 * (p : ℝ) ^ (3 / 4 : ℝ) := by positivity
      nlinarith [sq_nonneg (‖kloostermanSum p a b‖ - 4 * (p : ℝ) ^ (3 / 4 : ℝ))]
    calc
      ‖kloostermanSum p a b‖ ≤ 4 * (p : ℝ) ^ (3 / 4 : ℝ) := h1
      _ = 4 * (p : ℝ) ^ (3 / 4 : ℝ) * 1 := (mul_one _).symm
      _ ≤ 4 * (p : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd a b) p : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr

/-! ## Section 4: Prime Powers `p ^ k` (`k ≥ 2`) and Ramanujan Sums -/

lemma eMod_mul_left {d n : ℕ} (hd : d ≠ 0) (m : ℤ) :
    eMod (d * n) ((d : ℤ) * m) = eMod n m := by
  unfold eMod
  congr 1
  push_cast
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp [hdC]

/-- Every fiber of `ZMod.unitsMap : (ZMod (p ^ b))ˣ →* (ZMod (p ^ a))ˣ` (`1 ≤ a ≤ b`)
has cardinality exactly `p ^ (b - a)`. -/
lemma card_fiber_unitsMap_prime_pow {p a b : ℕ} [NeZero (p ^ b)] [NeZero (p ^ a)]
    (hp : p.Prime) (ha : 1 ≤ a) (hab : a ≤ b)
    (y : (ZMod (p ^ a))ˣ) :
    (Finset.univ.filter (fun x : (ZMod (p ^ b))ˣ =>
      ZMod.unitsMap (pow_dvd_pow p hab) x = y)).card = p ^ (b - a) := by
  let φ : (ZMod (p ^ b))ˣ →* (ZMod (p ^ a))ˣ := ZMod.unitsMap (pow_dvd_pow p hab)
  have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective (pow_dvd_pow p hab)
  -- All fibers have the same cardinality as the kernel fiber `{x | φ x = 1}`.
  have hfiber_eq : ∀ z : (ZMod (p ^ a))ˣ,
      (Finset.univ.filter (fun x : (ZMod (p ^ b))ˣ => φ x = z)).card =
      (Finset.univ.filter (fun x : (ZMod (p ^ b))ˣ => φ x = 1)).card := by
    intro z
    obtain ⟨x₀, hx₀⟩ := hsurj z
    refine Finset.card_bij (fun x _ => x * x₀⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_mul, map_inv, hx, hx₀, mul_inv_cancel]
    · intro x₁ _ x₂ _ h
      exact mul_right_cancel h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k * x₀, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_mul, hk, hx₀, one_mul]
  have htot : Fintype.card (ZMod (p ^ b))ˣ =
      Fintype.card (ZMod (p ^ a))ˣ *
        (Finset.univ.filter (fun x : (ZMod (p ^ b))ˣ => φ x = 1)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (ZMod (p ^ b))ˣ))
      (t := (Finset.univ : Finset (ZMod (p ^ a))ˣ)) (f := φ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]
    simp_rw [hfiber_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega : 0 < b),
    Nat.totient_prime_pow hp (by omega : 0 < a)] at htot
  have hpow : p ^ (b - 1) * (p - 1) = (p ^ (a - 1) * (p - 1)) * p ^ (b - a) := by
    have hsub : (a - 1) + (b - a) = b - 1 := by omega
    calc
      p ^ (b - 1) * (p - 1) = p ^ ((a - 1) + (b - a)) * (p - 1) := by rw [hsub]
      _ = p ^ (a - 1) * p ^ (b - a) * (p - 1) := by rw [pow_add]
      _ = (p ^ (a - 1) * (p - 1)) * p ^ (b - a) := by ring
  have hpos : 0 < p ^ (a - 1) * (p - 1) :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  change (Finset.univ.filter (fun x : (ZMod (p ^ b))ˣ => φ x = y)).card = p ^ (b - a)
  rw [hfiber_eq y]
  exact Nat.eq_of_mul_eq_mul_left hpos (htot.symm.trans hpow)

/-- Reduction of prime-power Kloosterman sums by a common prime-power divisor `p ^ r` (`r < k`). -/
theorem kloostermanSum_prime_pow_reduction {p k r : ℕ} (hp : p.Prime) (hrk : r < k)
    {a b : ℤ} (ha : ((p ^ r : ℕ) : ℤ) ∣ a) (hb : ((p ^ r : ℕ) : ℤ) ∣ b) :
    kloostermanSum (p ^ k) a b =
      ((p ^ r : ℕ) : ℂ) *
        kloostermanSum (p ^ (k - r)) (a / ((p ^ r : ℕ) : ℤ)) (b / ((p ^ r : ℕ) : ℤ)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k - r)) := ⟨pow_ne_zero (k - r) hp.ne_zero⟩
  let a' : ℤ := a / ((p ^ r : ℕ) : ℤ)
  let b' : ℤ := b / ((p ^ r : ℕ) : ℤ)
  have ha_eq : a = ((p ^ r : ℕ) : ℤ) * a' := (Int.mul_ediv_cancel' ha).symm
  have hb_eq : b = ((p ^ r : ℕ) : ℤ) * b' := (Int.mul_ediv_cancel' hb).symm
  have hkr_le : k - r ≤ k := Nat.sub_le k r
  let φ : (ZMod (p ^ k))ˣ →* (ZMod (p ^ (k - r)))ˣ := ZMod.unitsMap (pow_dvd_pow p hkr_le)
  rw [kloostermanSum_eq_sum_eZMod, kloostermanSum_eq_sum_eZMod]
  have hrewrite : ∀ x : (ZMod (p ^ k))ˣ,
      eZMod ((a : ZMod (p ^ k)) * (x : ZMod (p ^ k)) +
        (b : ZMod (p ^ k)) * ((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
      eZMod ((a' : ZMod (p ^ (k - r))) * (φ x : ZMod (p ^ (k - r))) +
        (b' : ZMod (p ^ (k - r))) * (((φ x)⁻¹ : (ZMod (p ^ (k - r)))ˣ) : ZMod (p ^ (k - r)))) := by
    intro x
    let m : ℤ := a' * ((x : ZMod (p ^ k)).val : ℤ) +
      b' * (((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ)
    have hlhs : eZMod ((a : ZMod (p ^ k)) * (x : ZMod (p ^ k)) +
        (b : ZMod (p ^ k)) * ((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
        eMod (p ^ k) (((p ^ r : ℕ) : ℤ) * m) := by
      rw [← eZMod_intCast]
      congr 1
      rw [ha_eq, hb_eq]
      dsimp only [m]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have hpk : p ^ k = p ^ r * p ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrk.le]
    rw [hlhs]
    conv_lhs => rw [hpk]
    rw [eMod_mul_left (pow_ne_zero r hp.ne_zero) m, ← eZMod_intCast]
    congr 1
    have hφx : (((x : ZMod (p ^ k)).val : ℤ) : ZMod (p ^ (k - r))) = (φ x : ZMod (p ^ (k - r))) := by
      rw [Int.cast_natCast, ZMod.unitsMap_val, ZMod.natCast_val]
    have hφx_inv : ((((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) : ZMod (p ^ (k - r))) =
        (((φ x)⁻¹ : (ZMod (p ^ (k - r)))ˣ) : ZMod (p ^ (k - r))) := by
      rw [← map_inv, Int.cast_natCast, ZMod.unitsMap_val, ZMod.natCast_val]
    simp only [m, Int.cast_add, Int.cast_mul, hφx, hφx_inv]
  simp_rw [hrewrite]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ZMod (p ^ k))ˣ))
    (t := (Finset.univ : Finset (ZMod (p ^ (k - r)))ˣ)) (g := φ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : (ZMod (p ^ k))ˣ => φ x = y),
      eZMod ((a' : ZMod (p ^ (k - r))) * (φ x : ZMod (p ^ (k - r))) +
        (b' : ZMod (p ^ (k - r))) * (((φ x)⁻¹ : (ZMod (p ^ (k - r)))ˣ) : ZMod (p ^ (k - r)))) =
      eZMod ((a' : ZMod (p ^ (k - r))) * (y : ZMod (p ^ (k - r))) +
        (b' : ZMod (p ^ (k - r))) * ((y⁻¹ : (ZMod (p ^ (k - r)))ˣ) : ZMod (p ^ (k - r)))) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_fiber_unitsMap_prime_pow hp (by omega) hkr_le y]
  have hsub : k - (k - r) = r := by omega
  rw [hsub]

lemma isCoprime_prime_pow_of_not_dvd {p n : ℕ} (hp : p.Prime) {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    IsCoprime ((p ^ n : ℕ) : ℤ) x := by
  have hcop_nat : Nat.Coprime (p ^ n) x.natAbs := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro h
    exact hx (Int.natCast_dvd.mpr h)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
  exact hcop_nat

/-- In `ZMod (p ^ n)` (`p` prime, `n ≥ 1`), the equation `t ^ 2 = 1` has at most `4` solutions. -/
lemma card_sq_eq_one_zmod_prime_pow_le_four {p n : ℕ} [NeZero (p ^ n)]
    (hp : p.Prime) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun t : ZMod (p ^ n) => t ^ 2 = 1)).card ≤ 4 := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hn1 : n = 1
    · subst hn1
      calc
        (Finset.univ.filter (fun t : ZMod (2 ^ 1) => t ^ 2 = 1)).card
          ≤ Fintype.card (ZMod (2 ^ 1)) := Finset.card_le_univ _
        _ = 2 := by rw [ZMod.card]; norm_num
        _ ≤ 4 := by norm_num
    · have hn2 : 2 ≤ n := by omega
      let half : ZMod (2 ^ n) := ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n))
      let T : Finset (ZMod (2 ^ n)) := {1, -1, 1 + half, -1 + half}
      have hsub : Finset.univ.filter (fun t : ZMod (2 ^ n) => t ^ 2 = 1) ⊆ T := by
        intro t ht
        have ht2 : t ^ 2 = 1 := (Finset.mem_filter.mp ht).2
        let m : ℤ := (t.val : ℤ)
        have hm : (m : ZMod (2 ^ n)) = t := by simp [m]
        have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (m - 1) * (m + 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hm]
          linear_combination ht2
        have h2dvd_prod : (2 : ℤ) ∣ (m - 1) * (m + 1) :=
          dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : n ≠ 0)) hdvd
        have h2dvd_sub : (2 : ℤ) ∣ m - 1 := by
          rcases (Int.prime_two.dvd_or_dvd h2dvd_prod) with h | h
          · exact h
          · obtain ⟨k, hk⟩ := h
            exact ⟨k - 1, by linarith⟩
        obtain ⟨s, hs⟩ := h2dvd_sub
        have hprod : (m - 1) * (m + 1) = 4 * (s * (s + 1)) := by
          have hs1 : m + 1 = 2 * (s + 1) := by linarith
          rw [hs, hs1]; ring
        have hpow_eq : ((2 ^ n : ℕ) : ℤ) = 4 * ((2 ^ (n - 2) : ℕ) : ℤ) := by
          have : 2 ^ n = 4 * 2 ^ (n - 2) := by
            calc
              2 ^ n = 2 ^ (2 + (n - 2)) := by congr 1; omega
              _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; norm_num
          exact_mod_cast this
        rw [hpow_eq, hprod] at hdvd
        have hdvd_s : ((2 ^ (n - 2) : ℕ) : ℤ) ∣ s * (s + 1) :=
          (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd
        have hpow_half : ((2 ^ (n - 1) : ℕ) : ℤ) = 2 * ((2 ^ (n - 2) : ℕ) : ℤ) := by
          have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
            calc
              2 ^ (n - 1) = 2 ^ (1 + (n - 2)) := by congr 1; omega
              _ = 2 * 2 ^ (n - 2) := by rw [pow_add, pow_one]
          exact_mod_cast this
        have hpow_full : ((2 ^ n : ℕ) : ℤ) = ((2 ^ (n - 1) : ℕ) : ℤ) * 2 := by
          have : 2 ^ n = 2 ^ (n - 1) * 2 := by
            calc
              2 ^ n = 2 ^ ((n - 1) + 1) := by congr 1; omega
              _ = 2 ^ (n - 1) * 2 := by rw [pow_add, pow_one]
          exact_mod_cast this
        by_cases h2s : (2 : ℤ) ∣ s
        · have hnot : ¬ (2 : ℤ) ∣ s + 1 := by
            intro h
            have h1 : (2 : ℤ) ∣ (s + 1) - s := dvd_sub h h2s
            norm_num at h1
          have hdvd_s0 : ((2 ^ (n - 2) : ℕ) : ℤ) ∣ s :=
            (isCoprime_prime_pow_of_not_dvd Nat.prime_two hnot).dvd_of_dvd_mul_right hdvd_s
          have hdvd_m1 : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ m - 1 := by
            rw [hpow_half, hs]
            exact mul_dvd_mul_left 2 hdvd_s0
          obtain ⟨k, hk⟩ := hdvd_m1
          let qk : ℤ := k / 2
          rcases Int.emod_two_eq_zero_or_one k with hke | hko
          · have hk2 : k = 2 * qk := by omega
            have ht1 : t = 1 := by
              rw [← hm]
              have h0 : ((m - 1 : ℤ) : ZMod (2 ^ n)) = 0 := by
                rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact ⟨qk, by rw [hk, hk2, hpow_full]; ring⟩
              push_cast at h0
              linear_combination h0
            rw [ht1]; simp [T]
          · have hk2 : k = 2 * qk + 1 := by omega
            have ht1 : t = 1 + half := by
              rw [← hm]
              have h0 : ((m - 1 - ((2 ^ (n - 1) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ n)) = 0 := by
                rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact ⟨qk, by rw [hk, hk2, hpow_full]; ring⟩
              simp only [Int.cast_sub, Int.cast_one, Int.cast_natCast] at h0
              dsimp only [half]
              linear_combination h0
            rw [ht1]; simp [T]
        · have hdvd_s1 : ((2 ^ (n - 2) : ℕ) : ℤ) ∣ s + 1 :=
            (isCoprime_prime_pow_of_not_dvd Nat.prime_two h2s).dvd_of_dvd_mul_left hdvd_s
          have hdvd_m1 : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ m + 1 := by
            rw [hpow_half]
            have hm1 : m + 1 = 2 * (s + 1) := by linarith
            rw [hm1]
            exact mul_dvd_mul_left 2 hdvd_s1
          obtain ⟨k, hk⟩ := hdvd_m1
          let qk : ℤ := k / 2
          rcases Int.emod_two_eq_zero_or_one k with hke | hko
          · have hk2 : k = 2 * qk := by omega
            have ht1 : t = -1 := by
              rw [← hm]
              have h0 : ((m + 1 : ℤ) : ZMod (2 ^ n)) = 0 := by
                rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact ⟨qk, by rw [hk, hk2, hpow_full]; ring⟩
              push_cast at h0
              linear_combination h0
            rw [ht1]; simp [T]
          · have hk2 : k = 2 * qk + 1 := by omega
            have ht1 : t = -1 + half := by
              rw [← hm]
              have h0 : ((m + 1 - ((2 ^ (n - 1) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ n)) = 0 := by
                rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
                exact ⟨qk, by rw [hk, hk2, hpow_full]; ring⟩
              simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_natCast] at h0
              dsimp only [half]
              linear_combination h0
            rw [ht1]; simp [T]
      calc
        (Finset.univ.filter (fun t : ZMod (2 ^ n) => t ^ 2 = 1)).card ≤ T.card :=
          Finset.card_le_card hsub
        _ ≤ 4 := by
          dsimp only [T]
          calc
            ({1, -1, 1 + half, -1 + half} : Finset (ZMod (2 ^ n))).card
              ≤ ({-1, 1 + half, -1 + half} : Finset (ZMod (2 ^ n))).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({1 + half, -1 + half} : Finset (ZMod (2 ^ n))).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({-1 + half} : Finset (ZMod (2 ^ n))).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by norm_num
  · -- Odd prime `p ≠ 2`: solutions lie in `{1, -1}`.
    let T : Finset (ZMod (p ^ n)) := {1, -1}
    have hsub : Finset.univ.filter (fun t : ZMod (p ^ n) => t ^ 2 = 1) ⊆ T := by
      intro t ht
      have ht2 : t ^ 2 = 1 := (Finset.mem_filter.mp ht).2
      let m : ℤ := (t.val : ℤ)
      have hm : (m : ZMod (p ^ n)) = t := by simp [m]
      have hdvd : ((p ^ n : ℕ) : ℤ) ∣ (m - 1) * (m + 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hm]
        linear_combination ht2
      by_cases hp_sub : (p : ℤ) ∣ m - 1
      · have hnot : ¬ (p : ℤ) ∣ m + 1 := by
          intro h
          have h2 : (p : ℤ) ∣ (m + 1) - (m - 1) := dvd_sub h hp_sub
          have h2' : (p : ℤ) ∣ (2 : ℤ) := by convert h2 using 1; ring
          have h2nat : p ∣ 2 := Int.ofNat_dvd.mp h2'
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2nat)
        have hdvd1 : ((p ^ n : ℕ) : ℤ) ∣ m - 1 :=
          (isCoprime_prime_pow_of_not_dvd hp hnot).dvd_of_dvd_mul_right hdvd
        have ht1 : t = 1 := by
          rw [← hm]
          have h0 : ((m - 1 : ℤ) : ZMod (p ^ n)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd1
          push_cast at h0
          linear_combination h0
        rw [ht1]; simp [T]
      · have hdvd2 : ((p ^ n : ℕ) : ℤ) ∣ m + 1 :=
          (isCoprime_prime_pow_of_not_dvd hp hp_sub).dvd_of_dvd_mul_left hdvd
        have ht1 : t = -1 := by
          rw [← hm]
          have h0 : ((m + 1 : ℤ) : ZMod (p ^ n)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd2
          push_cast at h0
          linear_combination h0
        rw [ht1]; simp [T]
    calc
      (Finset.univ.filter (fun t : ZMod (p ^ n) => t ^ 2 = 1)).card ≤ T.card :=
        Finset.card_le_card hsub
      _ ≤ 2 := by
        dsimp only [T]
        calc
          ({1, -1} : Finset (ZMod (p ^ n))).card
            ≤ ({-1} : Finset (ZMod (p ^ n))).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by norm_num
      _ ≤ 4 := by norm_num

/-- In `(ZMod (p ^ n))ˣ` (`p` prime, `n ≥ 1`), the equation `z ^ 2 = c` has at most `4` solutions. -/
lemma card_sq_eq_unit_zmod_prime_pow_le_four {p n : ℕ} [NeZero (p ^ n)]
    (hp : p.Prime) (hn : 1 ≤ n)
    (c : (ZMod (p ^ n))ˣ) :
    (Finset.univ.filter (fun z : (ZMod (p ^ n))ˣ => z ^ 2 = c)).card ≤ 4 := by
  let F := Finset.univ.filter (fun z : (ZMod (p ^ n))ˣ => z ^ 2 = c)
  change F.card ≤ 4
  by_cases hne : F.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hz₀_sq : z₀ ^ 2 = c := (Finset.mem_filter.mp hz₀).2
    have hle : F.card ≤ (Finset.univ.filter (fun t : ZMod (p ^ n) => t ^ 2 = 1)).card := by
      refine Finset.card_le_card_of_injOn (fun z : (ZMod (p ^ n))ˣ => ((z * z₀⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) ?_ ?_
      · intro z hz
        have hz_sq : z ^ 2 = c := (Finset.mem_filter.mp hz).2
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
        rw [← Units.val_pow_eq_pow_val, mul_pow, inv_pow, hz_sq, hz₀_sq, mul_inv_cancel, Units.val_one]
      · intro z₁ _ z₂ _ heq
        have hu : z₁ * z₀⁻¹ = z₂ * z₀⁻¹ := Units.ext heq
        exact mul_right_cancel hu
    exact hle.trans (card_sq_eq_one_zmod_prime_pow_le_four hp hn)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- Linearization identity for prime powers `p ^ k` (`k ≥ 2`) with `m = (k + 1) / 2`. -/
lemma kloostermanSum_prime_pow_linearize {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (a b : ℤ) :
    let m := (k + 1) / 2
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    have : NeZero (p ^ (k - m)) := ⟨pow_ne_zero (k - m) hp.ne_zero⟩
    let ψ : (ZMod (p ^ m))ˣ →* (ZMod (p ^ (k - m)))ˣ :=
      ZMod.unitsMap (pow_dvd_pow p (by omega : k - m ≤ m))
    ∃ phase : (ZMod (p ^ m))ˣ → ℂ, (∀ u, ‖phase u‖ = 1) ∧
      kloostermanSum (p ^ k) a b =
        ∑ u : (ZMod (p ^ m))ˣ,
          phase u *
            if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
            then ((p ^ (k - m) : ℕ) : ℂ) else 0 := by
  intro m
  have hm_ge1 : 1 ≤ m := by omega
  have hkm_ge1 : 1 ≤ k - m := by omega
  have hkm_le_m : k - m ≤ m := by omega
  have hm_le_k : m ≤ k := by omega
  have h2m_ge_k : k ≤ 2 * m := by omega
  have hpk_eq : p ^ k = p ^ m * p ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hm_le_k]
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (k - m)) := ⟨pow_ne_zero (k - m) hp.ne_zero⟩
  let ψ : (ZMod (p ^ m))ˣ →* (ZMod (p ^ (k - m)))ˣ := ZMod.unitsMap (pow_dvd_pow p hkm_le_m)
  -- Helper: coprimality of `u.val` and `u.val + p^m * v.val` to `p^k`.
  have hu_not_dvd : ∀ u : (ZMod (p ^ m))ˣ, ¬ p ∣ (u : ZMod (p ^ m)).val := by
    intro u h
    have hcop := ZMod.val_coe_unit_coprime u
    have hcop_p : Nat.Coprime (u : ZMod (p ^ m)).val p :=
      hcop.coprime_dvd_right (dvd_pow_self p (by omega : m ≠ 0))
    exact hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd h (dvd_refl p))
  have hu_cop_pk : ∀ u : (ZMod (p ^ m))ˣ, Nat.Coprime (u : ZMod (p ^ m)).val (p ^ k) := by
    intro u
    exact (hp.coprime_iff_not_dvd.mpr (hu_not_dvd u)).symm.pow_right k
  have huv_cop_pk : ∀ (u : (ZMod (p ^ m))ˣ) (v : ZMod (p ^ (k - m))),
      Nat.Coprime ((u : ZMod (p ^ m)).val + p ^ m * v.val) (p ^ k) := by
    intro u v
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have hp_pm : p ∣ p ^ m * v.val := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : m ≠ 0)) _
    have hpu : p ∣ (u : ZMod (p ^ m)).val := (Nat.dvd_add_left hp_pm).mp h
    exact hu_not_dvd u hpu
  let liftU : (ZMod (p ^ m))ˣ → (ZMod (p ^ k))ˣ := fun u =>
    ZMod.unitOfCoprime (u : ZMod (p ^ m)).val (hu_cop_pk u)
  let f : (ZMod (p ^ m))ˣ × ZMod (p ^ (k - m)) → (ZMod (p ^ k))ˣ := fun uv =>
    ZMod.unitOfCoprime ((uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val) (huv_cop_pk uv.1 uv.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have hval : (((u₁ : ZMod (p ^ m)).val + p ^ m * v₁.val : ℕ) : ZMod (p ^ k)) =
        (((u₂ : ZMod (p ^ m)).val + p ^ m * v₂.val : ℕ) : ZMod (p ^ k)) := by
      have := congrArg Units.val heq
      simpa [f] using this
    have hu_eq : u₁ = u₂ := by
      apply Units.ext
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hm_le_k) (ZMod (p ^ m))) hval
      simp only [Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_self,
        zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast
      exact hcast
    subst hu_eq
    have hv_eq : v₁ = v₂ := by
      have hsub : ((p ^ m * v₁.val : ℕ) : ZMod (p ^ k)) = ((p ^ m * v₂.val : ℕ) : ZMod (p ^ k)) := by
        push_cast at hval ⊢
        linear_combination hval
      rw [ZMod.natCast_eq_natCast_iff, hpk_eq] at hsub
      have hmod : v₁.val ≡ v₂.val [MOD p ^ (k - m)] :=
        Nat.ModEq.mul_left_cancel' (pow_ne_zero m hp.ne_zero) hsub
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
      exact hmod
    exact Prod.ext rfl hv_eq
  have hf_bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega : 0 < m), Nat.totient_prime_pow hp (by omega : 0 < k)]
    have hsub : (m - 1) + (k - m) = k - 1 := by omega
    calc
      p ^ (m - 1) * (p - 1) * p ^ (k - m) = p ^ (m - 1) * p ^ (k - m) * (p - 1) := by ring
      _ = p ^ ((m - 1) + (k - m)) * (p - 1) := by rw [pow_add]
      _ = p ^ (k - 1) * (p - 1) := by rw [hsub]
  -- Exact inverse formula for `f (u, v)` in `ZMod (p ^ k)`.
  have hf_val : ∀ (u : (ZMod (p ^ m))ˣ) (v : ZMod (p ^ (k - m))),
      (f (u, v) : ZMod (p ^ k)) =
      (liftU u : ZMod (p ^ k)) + ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)) := by
    intro u v
    simp [f, liftU]
  have hf_inv : ∀ (u : (ZMod (p ^ m))ˣ) (v : ZMod (p ^ (k - m))),
      (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) -
        (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 *
          ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)) := by
    intro u v
    set u₀ : (ZMod (p ^ k))ˣ := liftU u
    set y : ZMod (p ^ k) :=
      ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) -
        ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 *
          ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k))
    have hu₀_mul : (u₀ : ZMod (p ^ k)) * ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hpm_sq : ((p ^ m : ℕ) : ZMod (p ^ k)) * ((p ^ m : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [← Nat.cast_mul, ← pow_add, ← two_mul, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p h2m_ge_k
    have hprod_one : (f (u, v) : ZMod (p ^ k)) * y = 1 := by
      rw [hf_val]
      dsimp only [y]
      calc
        ((u₀ : ZMod (p ^ k)) + ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k))) *
          (((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) -
            ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 *
              ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)))
          = (u₀ : ZMod (p ^ k)) * ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) +
            ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
              (1 - (u₀ : ZMod (p ^ k)) * ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
              ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)) -
            ((u₀⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 *
              (((p ^ m : ℕ) : ZMod (p ^ k)) * ((p ^ m : ℕ) : ZMod (p ^ k))) *
              (v.val : ZMod (p ^ k)) ^ 2 := by ring
        _ = 1 := by rw [hu₀_mul, hpm_sq]; ring
    have hf_mul_inv : (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
        (f (u, v) : ZMod (p ^ k)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
        = (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * ((f (u, v) : ZMod (p ^ k)) * y) := by
          rw [hprod_one, mul_one]
      _ = ((((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (f (u, v) : ZMod (p ^ k))) * y := by
          ring
      _ = y := by rw [hf_mul_inv, one_mul]
  let phase : (ZMod (p ^ m))ˣ → ℂ := fun u =>
    eZMod ((a : ZMod (p ^ k)) * (liftU u : ZMod (p ^ k)) +
      (b : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)))
  refine ⟨phase, fun u => norm_eZMod _, ?_⟩
  rw [kloostermanSum_eq_sum_eZMod]
  rw [← Fintype.sum_equiv (Equiv.ofBijective f hf_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro u _
  -- Rewrite each summand as `phase u * eZMod(c_u * v)` in `ZMod (p ^ (k - m))`.
  let coeff_k : ZMod (p ^ k) :=
    (a : ZMod (p ^ k)) - (b : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2
  have hsplit : ∀ v : ZMod (p ^ (k - m)),
      eZMod ((a : ZMod (p ^ k)) * (f (u, v) : ZMod (p ^ k)) +
        (b : ZMod (p ^ k)) * (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
      phase u * eZMod ((coeff_k.val : ZMod (p ^ (k - m))) * v) := by
    intro v
    have hexp : (a : ZMod (p ^ k)) * (f (u, v) : ZMod (p ^ k)) +
        (b : ZMod (p ^ k)) * (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
        ((a : ZMod (p ^ k)) * (liftU u : ZMod (p ^ k)) +
          (b : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) +
        ((p ^ m : ℕ) : ZMod (p ^ k)) * (coeff_k * (v.val : ZMod (p ^ k))) := by
      rw [hf_val, hf_inv]
      dsimp only [coeff_k]
      ring
    rw [hexp, eZMod_add]
    congr 1
    have hmod_eq : eZMod (((p ^ m : ℕ) : ZMod (p ^ k)) * (coeff_k * (v.val : ZMod (p ^ k)))) =
        eMod (p ^ k) (((p ^ m : ℕ) : ℤ) * ((coeff_k.val : ℤ) * (v.val : ℤ))) := by
      rw [← eZMod_intCast]
      congr 1
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have he : eMod (p ^ k) (((p ^ m : ℕ) : ℤ) * ((coeff_k.val : ℤ) * (v.val : ℤ))) =
        eMod (p ^ (k - m)) ((coeff_k.val : ℤ) * (v.val : ℤ)) := by
      rw [← eMod_mul_left (pow_ne_zero m hp.ne_zero) ((coeff_k.val : ℤ) * (v.val : ℤ)), ← hpk_eq]
    rw [hmod_eq, he, ← eZMod_intCast]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
  change ∑ v : ZMod (p ^ (k - m)),
      eZMod ((a : ZMod (p ^ k)) * (f (u, v) : ZMod (p ^ k)) +
        (b : ZMod (p ^ k)) * (((f (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) = _
  simp_rw [hsplit, ← Finset.mul_sum, sum_eZMod_mul]
  congr 1
  -- Identify `(coeff_k.val : ZMod (p ^ (k - m))) = 0` with `a * (ψ u)^2 = b` in `ZMod (p ^ (k - m))`.
  have hkm_le_k : k - m ≤ k := Nat.sub_le k m
  let ρ : ZMod (p ^ k) →+* ZMod (p ^ (k - m)) :=
    ZMod.castHom (pow_dvd_pow p hkm_le_k) (ZMod (p ^ (k - m)))
  have hρ_liftU : ρ (liftU u : ZMod (p ^ k)) = (ψ u : ZMod (p ^ (k - m))) := by
    have h1 : (liftU u : ZMod (p ^ k)) = ((u : ZMod (p ^ m)).val : ZMod (p ^ k)) := by
      simp [liftU]
    rw [h1, map_natCast, ZMod.unitsMap_val, ZMod.natCast_val]
  have hρ_liftU_inv : ρ (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) := by
    have hmul : ρ (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (ψ u : ZMod (p ^ (k - m))) = 1 := by
      rw [← hρ_liftU, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hψ_mul : (ψ u : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      ρ (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
        = ρ (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
            ((ψ u : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m)))) := by
          rw [hψ_mul, mul_one]
      _ = (ρ (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (ψ u : ZMod (p ^ (k - m)))) *
            (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) := by ring
      _ = (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) := by rw [hmul, one_mul]
  have hcoeff_cast : (coeff_k.val : ZMod (p ^ (k - m))) =
      (a : ZMod (p ^ (k - m))) -
        (b : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) ^ 2 := by
    have h1 : (coeff_k.val : ZMod (p ^ (k - m))) = ρ coeff_k := by
      rw [← ZMod.natCast_zmod_val coeff_k, map_natCast, ZMod.natCast_zmod_val]
    rw [h1]
    dsimp only [coeff_k]
    rw [map_sub, map_mul, map_pow, map_intCast, map_intCast, hρ_liftU_inv]
  have hiff : (coeff_k.val : ZMod (p ^ (k - m))) = 0 ↔
      (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m))) := by
    rw [hcoeff_cast, sub_eq_zero]
    have hψ_mul : (ψ u : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    constructor
    · intro h
      rw [h]
      calc
        (b : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) ^ 2 *
            (ψ u : ZMod (p ^ (k - m))) ^ 2
          = (b : ZMod (p ^ (k - m))) *
              ((ψ u : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m)))) ^ 2 := by ring
        _ = (b : ZMod (p ^ (k - m))) := by rw [hψ_mul]; ring
    · intro h
      rw [← h]
      calc
        (a : ZMod (p ^ (k - m)))
          = (a : ZMod (p ^ (k - m))) *
              ((ψ u : ZMod (p ^ (k - m))) * (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m)))) ^ 2 := by
            rw [hψ_mul]; ring
        _ = (a : ZMod (p ^ (k - m))) * (ψ u : ZMod (p ^ (k - m))) ^ 2 *
              (((ψ u)⁻¹ : (ZMod (p ^ (k - m)))ˣ) : ZMod (p ^ (k - m))) ^ 2 := by ring
  exact if_congr hiff rfl rfl

/-- For a prime power `p ^ k` (`k ≥ 2`) and `p ∤ a`, the Ramanujan sum `K(a, 0; p^k)` vanishes. -/
lemma kloostermanSum_prime_pow_ramanujan_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    kloostermanSum (p ^ k) a 0 = 0 := by
  obtain ⟨phase, _, heq⟩ := kloostermanSum_prime_pow_linearize hp hk a 0
  rw [heq]
  set m := (k + 1) / 2
  have hkm_ge1 : 1 ≤ k - m := by omega
  have hkm_le_m : k - m ≤ m := by omega
  have : NeZero (p ^ (k - m)) := ⟨pow_ne_zero (k - m) hp.ne_zero⟩
  have hpk_gt1 : 1 < p ^ (k - m) := one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial (ZMod (p ^ (k - m))) := ZMod.nontrivial_iff.mpr hpk_gt1.ne'
  have ha_unit : IsUnit (a : ZMod (p ^ (k - m))) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    exact isCoprime_prime_pow_of_not_dvd hp ha
  refine Finset.sum_eq_zero ?_
  intro u _
  set ψ : (ZMod (p ^ m))ˣ →* (ZMod (p ^ (k - m)))ˣ := ZMod.unitsMap (pow_dvd_pow p hkm_le_m)
  have hne : (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) ≠ 0 := by
    have hunit : IsUnit ((a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2)) :=
      ha_unit.mul ((Units.isUnit (ψ u)).pow 2)
    exact hunit.ne_zero
  simp only [Int.cast_zero, hne, ↓reduceIte, mul_zero]

/-- Elementary `p^{3k/4}` bound for primitive prime powers `p ^ k` (`k ≥ 2`, `p ∤ gcd(a, b)`). -/
theorem kloostermanSum_prime_pow_coprime_bound {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {a b : ℤ} (hab : ¬ p ∣ Int.gcd a b) :
    ‖kloostermanSum (p ^ k) a b‖ ≤ 4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
  set m := (k + 1) / 2
  have hm_ge1 : 1 ≤ m := by omega
  have hkm_ge1 : 1 ≤ k - m := by omega
  have hkm_le_m : k - m ≤ m := by omega
  have h4m_le_3k : 4 * m ≤ 3 * k := by omega
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (k - m)) := ⟨pow_ne_zero (k - m) hp.ne_zero⟩
  have hpk_gt1 : 1 < p ^ (k - m) := one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial (ZMod (p ^ (k - m))) := ZMod.nontrivial_iff.mpr hpk_gt1.ne'
  obtain ⟨phase, hphase, heq⟩ := kloostermanSum_prime_pow_linearize hp hk a b
  rw [heq]
  set ψ : (ZMod (p ^ m))ˣ →* (ZMod (p ^ (k - m)))ˣ := ZMod.unitsMap (pow_dvd_pow p hkm_le_m)
  by_cases ha : (p : ℤ) ∣ a
  · -- Then `¬ (p : ℤ) ∣ b`, so `a * u^2 ≡ b (mod p^(k-m))` has NO solutions!
    have hb : ¬ (p : ℤ) ∣ b := fun hb => hab (Int.dvd_gcd ha hb)
    have hzero : (∑ u : (ZMod (p ^ m))ˣ,
        phase u *
          (if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
          then ((p ^ (k - m) : ℕ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hne : (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) ≠ (b : ZMod (p ^ (k - m))) := by
        intro h
        have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k - m ≠ 0)) (ZMod p)) h
        simp only [map_mul, map_pow, map_intCast] at hcast
        have ha0 : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr ha
        rw [ha0, zero_mul] at hcast
        exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hcast.symm)
      simp only [hne, ↓reduceIte, mul_zero]
    rw [hzero, norm_zero]
    positivity
  · by_cases hb : (p : ℤ) ∣ b
    · -- `¬ p ∣ a` and `p ∣ b`: again no solutions!
      have hzero : (∑ u : (ZMod (p ^ m))ˣ,
          phase u *
            (if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
            then ((p ^ (k - m) : ℕ) : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have hne : (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) ≠ (b : ZMod (p ^ (k - m))) := by
          intro h
          have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k - m ≠ 0)) (ZMod p)) h
          simp only [map_mul, map_pow, map_intCast] at hcast
          have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hb
          rw [hb0] at hcast
          have : Fact p.Prime := ⟨hp⟩
          have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
          have hu_unit : IsUnit (ZMod.castHom (dvd_pow_self p (by omega : k - m ≠ 0)) (ZMod p)
              (ψ u : ZMod (p ^ (k - m)))) :=
            (Units.isUnit (ψ u)).map _
          have hsq_ne : (ZMod.castHom (dvd_pow_self p (by omega : k - m ≠ 0)) (ZMod p)
              (ψ u : ZMod (p ^ (k - m)))) ^ 2 ≠ 0 := (hu_unit.pow 2).ne_zero
          exact mul_ne_zero ha0 hsq_ne hcast
        simp only [hne, ↓reduceIte, mul_zero]
      rw [hzero, norm_zero]
      positivity
    · -- Both `a` and `b` are units modulo `p ^ (k - m)`.
      let au : (ZMod (p ^ (k - m)))ˣ :=
        ZMod.unitOfIsCoprime a (isCoprime_prime_pow_of_not_dvd hp ha).symm
      let bu : (ZMod (p ^ (k - m)))ˣ :=
        ZMod.unitOfIsCoprime b (isCoprime_prime_pow_of_not_dvd hp hb).symm
      let c : (ZMod (p ^ (k - m)))ˣ := au⁻¹ * bu
      have hcond : ∀ u : (ZMod (p ^ m))ˣ,
          ((a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))) ↔
          (ψ u) ^ 2 = c := by
        intro u
        have hau : (au : ZMod (p ^ (k - m))) = (a : ZMod (p ^ (k - m))) := rfl
        have hbu : (bu : ZMod (p ^ (k - m))) = (b : ZMod (p ^ (k - m))) := rfl
        rw [← hau, ← hbu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, Units.val_inj]
        constructor
        · intro h
          calc
            ψ u ^ 2 = au⁻¹ * (au * ψ u ^ 2) := by simp
            _ = au⁻¹ * bu := by rw [h]
        · intro h
          calc
            au * ψ u ^ 2 = au * (au⁻¹ * bu) := by rw [h]
            _ = bu := by simp
      let S_lift : Finset (ZMod (p ^ m))ˣ := Finset.univ.filter (fun u => (ψ u) ^ 2 = c)
      let S_base : Finset (ZMod (p ^ (k - m)))ˣ := Finset.univ.filter (fun z => z ^ 2 = c)
      have hcard_lift : S_lift.card ≤ 4 * p ^ (m - (k - m)) := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := S_lift) (t := S_base) (f := ψ)
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        rw [hfib]
        have hfiber_le : ∀ z ∈ S_base,
            (S_lift.filter (fun u => ψ u = z)).card = p ^ (m - (k - m)) := by
          intro z hz
          have hz_sq : z ^ 2 = c := (Finset.mem_filter.mp hz).2
          have hfilt : S_lift.filter (fun u => ψ u = z) =
              Finset.univ.filter (fun u : (ZMod (p ^ m))ˣ => ψ u = z) := by
            ext u
            simp only [S_lift, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨by rw [h, hz_sq], h⟩
          rw [hfilt]
          exact card_fiber_unitsMap_prime_pow hp hkm_ge1 hkm_le_m z
        rw [Finset.sum_congr rfl hfiber_le, Finset.sum_const, smul_eq_mul]
        have hbase : S_base.card ≤ 4 := card_sq_eq_unit_zmod_prime_pow_le_four hp hkm_ge1 c
        exact Nat.mul_le_mul_right _ hbase
      have hnorm :
          ‖∑ u : (ZMod (p ^ m))ˣ,
              phase u *
                if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
                then ((p ^ (k - m) : ℕ) : ℂ) else 0‖ ≤
          (S_lift.card : ℝ) * ((p ^ (k - m) : ℕ) : ℝ) := by
        calc
          ‖∑ u : (ZMod (p ^ m))ˣ,
              phase u *
                if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
                then ((p ^ (k - m) : ℕ) : ℂ) else 0‖
            ≤ ∑ u : (ZMod (p ^ m))ˣ,
                ‖phase u *
                  if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
                  then ((p ^ (k - m) : ℕ) : ℂ) else 0‖ := norm_sum_le _ _
          _ = ∑ u : (ZMod (p ^ m))ˣ,
                if (ψ u) ^ 2 = c then ((p ^ (k - m) : ℕ) : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [norm_mul, hphase u, one_mul]
              by_cases hc : (ψ u) ^ 2 = c
              · have hc' : (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) =
                    (b : ZMod (p ^ (k - m))) := (hcond u).mpr hc
                simp [hc, hc']
              · have hc' : ¬ (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) =
                    (b : ZMod (p ^ (k - m))) := mt (hcond u).mp hc
                simp [hc, hc']
          _ = ∑ u ∈ S_lift, ((p ^ (k - m) : ℕ) : ℝ) := by
              rw [← Finset.sum_filter]
          _ = (S_lift.card : ℝ) * ((p ^ (k - m) : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_comb : (4 * p ^ (m - (k - m))) * p ^ (k - m) = 4 * p ^ m := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkm_le_m]
      have hpm_le : ((p ^ m : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
        have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := by positivity
        have hexp : (m : ℝ) ≤ (k : ℝ) * (3 / 4 : ℝ) := by
          have : (4 * m : ℝ) ≤ (3 * k : ℝ) := by exact_mod_cast h4m_le_3k
          linarith
        calc
          ((p ^ m : ℕ) : ℝ) = (p : ℝ) ^ (m : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
          _ ≤ (p : ℝ) ^ ((k : ℝ) * (3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
          _ = ((p : ℝ) ^ (k : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_mul hp_nonneg _ _
          _ = ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
      calc
        ‖∑ u : (ZMod (p ^ m))ˣ,
            phase u *
              if (a : ZMod (p ^ (k - m))) * ((ψ u : ZMod (p ^ (k - m))) ^ 2) = (b : ZMod (p ^ (k - m)))
              then ((p ^ (k - m) : ℕ) : ℂ) else 0‖
          ≤ (S_lift.card : ℝ) * ((p ^ (k - m) : ℕ) : ℝ) := hnorm
        _ ≤ ((4 * p ^ (m - (k - m)) : ℕ) : ℝ) * ((p ^ (k - m) : ℕ) : ℝ) := by
            have hcast : (S_lift.card : ℝ) ≤ ((4 * p ^ (m - (k - m)) : ℕ) : ℝ) := by
              exact_mod_cast hcard_lift
            gcongr
        _ = 4 * ((p ^ m : ℕ) : ℝ) := by
            have : (((4 * p ^ (m - (k - m))) * p ^ (k - m) : ℕ) : ℝ) = ((4 * p ^ m : ℕ) : ℝ) := by
              rw [hpow_comb]
            push_cast at this ⊢
            linarith
        _ ≤ 4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by gcongr

/-- Uniform elementary `p^{3k/4}` bound for all prime powers `p ^ k` (`k ≥ 1`) and all `a, b : ℤ`. -/
theorem kloostermanSum_prime_pow_bound {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (a b : ℤ) :
    ‖kloostermanSum (p ^ k) a b‖ ≤
      4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (Nat.gcd (Int.gcd a b) (p ^ k) : ℝ) ^ (1 / 4 : ℝ) := by
  have hg_dvd : Nat.gcd (Int.gcd a b) (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right _ _
  obtain ⟨r, hrk, hgeq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
  have hpr_dvd_gcd : p ^ r ∣ Int.gcd a b := by
    rw [← hgeq]
    exact Nat.gcd_dvd_left _ _
  have hpr_dvd_a : ((p ^ r : ℕ) : ℤ) ∣ a :=
    dvd_trans (Int.ofNat_dvd.mpr hpr_dvd_gcd) (Int.gcd_dvd_left a b)
  have hpr_dvd_b : ((p ^ r : ℕ) : ℤ) ∣ b :=
    dvd_trans (Int.ofNat_dvd.mpr hpr_dvd_gcd) (Int.gcd_dvd_right a b)
  rw [hgeq]
  by_cases hr_eq : r = k
  · subst hr_eq
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have ha0 : (a : ZMod (p ^ r)) = ((0 : ℤ) : ZMod (p ^ r)) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ r)).mpr hpr_dvd_a
    have hb0 : (b : ZMod (p ^ r)) = ((0 : ℤ) : ZMod (p ^ r)) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b (p ^ r)).mpr hpr_dvd_b
    rw [kloostermanSum_congr_mod ha0 hb0, kloostermanSum_zero_zero, Complex.norm_natCast]
    have hphi : (Nat.totient (p ^ r) : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (p ^ r)
    have hpos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos r)
    have hsplit : ((p ^ r : ℕ) : ℝ) =
        ((p ^ r : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((p ^ r : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    nlinarith
  · have hr_lt : r < k := lt_of_le_of_ne hrk hr_eq
    rw [kloostermanSum_prime_pow_reduction hp hr_lt hpr_dvd_a hpr_dvd_b, norm_mul,
      Complex.norm_natCast]
    set a' : ℤ := a / ((p ^ r : ℕ) : ℤ)
    set b' : ℤ := b / ((p ^ r : ℕ) : ℤ)
    have ha_eq : a = ((p ^ r : ℕ) : ℤ) * a' := (Int.mul_ediv_cancel' hpr_dvd_a).symm
    have hb_eq : b = ((p ^ r : ℕ) : ℤ) * b' := (Int.mul_ediv_cancel' hpr_dvd_b).symm
    have hnot_dvd : ¬ p ∣ Int.gcd a' b' := by
      intro hp_gcd
      have hpa' : (p : ℤ) ∣ a' := dvd_trans (Int.ofNat_dvd.mpr hp_gcd) (Int.gcd_dvd_left a' b')
      have hpb' : (p : ℤ) ∣ b' := dvd_trans (Int.ofNat_dvd.mpr hp_gcd) (Int.gcd_dvd_right a' b')
      have hpr1_a : ((p ^ (r + 1) : ℕ) : ℤ) ∣ a := by
        rw [ha_eq, pow_succ, Nat.cast_mul]
        exact mul_dvd_mul_left _ hpa'
      have hpr1_b : ((p ^ (r + 1) : ℕ) : ℤ) ∣ b := by
        rw [hb_eq, pow_succ, Nat.cast_mul]
        exact mul_dvd_mul_left _ hpb'
      have hpr1_gcd : p ^ (r + 1) ∣ Nat.gcd (Int.gcd a b) (p ^ k) :=
        Nat.dvd_gcd (Int.dvd_gcd hpr1_a hpr1_b) (pow_dvd_pow p hr_lt)
      rw [hgeq] at hpr1_gcd
      have hle : p ^ (r + 1) ≤ p ^ r := Nat.le_of_dvd (pow_pos hp.pos r) hpr1_gcd
      have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
      omega
    have hinner : ‖kloostermanSum (p ^ (k - r)) a' b'‖ ≤ 4 * ((p ^ (k - r) : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      by_cases hkr1 : k - r = 1
      · rw [hkr1, pow_one]
        have hg1 : Nat.gcd (Int.gcd a' b') p = 1 :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.gcd_eq_one
        have hpb := kloostermanSum_prime_bound hp a' b'
        rw [hg1] at hpb
        simpa using hpb
      · exact kloostermanSum_prime_pow_coprime_bound hp (by omega) hnot_dvd
    have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos r)
    have hpkr_nonneg : (0 : ℝ) ≤ ((p ^ (k - r) : ℕ) : ℝ) := by positivity
    have hpk_eq : ((p ^ k : ℕ) : ℝ) = ((p ^ r : ℕ) : ℝ) * ((p ^ (k - r) : ℕ) : ℝ) := by
      have : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_cancel' hr_lt.le]
      exact_mod_cast this
    calc
      ((p ^ r : ℕ) : ℝ) * ‖kloostermanSum (p ^ (k - r)) a' b'‖
        ≤ ((p ^ r : ℕ) : ℝ) * (4 * ((p ^ (k - r) : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
      _ = 4 * ((((p ^ r : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((p ^ (k - r) : ℕ) : ℝ) ^ (3 / 4 : ℝ)) *
            ((p ^ r : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
          have hsplit : ((p ^ r : ℕ) : ℝ) =
              ((p ^ r : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((p ^ r : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hpr_pos]; norm_num
          conv_lhs => rw [hsplit]
          ring
      _ = 4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((p ^ r : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.mul_rpow hpr_pos.le hpkr_nonneg, ← hpk_eq]
          ring

/-- Exact prime-power bound for Ramanujan sums: `‖K(m, 0; p^k)‖ ≤ gcd(|m|, p^k)`. -/
lemma ramanujanSum_prime_pow_bound {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (m : ℤ) :
    ‖kloostermanSum (p ^ k) m 0‖ ≤ (Nat.gcd m.natAbs (p ^ k) : ℝ) := by
  have hg_dvd : Nat.gcd m.natAbs (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right _ _
  obtain ⟨r, hrk, hgeq⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
  have hpr_dvd_m : ((p ^ r : ℕ) : ℤ) ∣ m := by
    apply Int.natCast_dvd.mpr
    rw [← hgeq]
    exact Nat.gcd_dvd_left _ _
  rw [hgeq]
  by_cases hr_eq : r = k
  · subst hr_eq
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have hm0 : (m : ZMod (p ^ r)) = ((0 : ℤ) : ZMod (p ^ r)) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd m (p ^ r)).mpr hpr_dvd_m
    rw [kloostermanSum_congr_mod hm0 rfl, kloostermanSum_zero_zero, Complex.norm_natCast]
    exact_mod_cast Nat.totient_le (p ^ r)
  · have hr_lt : r < k := lt_of_le_of_ne hrk hr_eq
    rw [kloostermanSum_prime_pow_reduction hp hr_lt hpr_dvd_m (dvd_zero _),
      Int.zero_ediv, norm_mul, Complex.norm_natCast]
    set m' : ℤ := m / ((p ^ r : ℕ) : ℤ)
    have hm_eq : m = ((p ^ r : ℕ) : ℤ) * m' := (Int.mul_ediv_cancel' hpr_dvd_m).symm
    have hnot_dvd : ¬ (p : ℤ) ∣ m' := by
      intro hpm'
      have hpr1_m : ((p ^ (r + 1) : ℕ) : ℤ) ∣ m := by
        rw [hm_eq, pow_succ, Nat.cast_mul]
        exact mul_dvd_mul_left _ hpm'
      have hpr1_gcd : p ^ (r + 1) ∣ Nat.gcd m.natAbs (p ^ k) :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hpr1_m) (pow_dvd_pow p hr_lt)
      rw [hgeq] at hpr1_gcd
      have hle : p ^ (r + 1) ≤ p ^ r := Nat.le_of_dvd (pow_pos hp.pos r) hpr1_gcd
      have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
      omega
    by_cases hkr1 : k - r = 1
    · rw [hkr1, pow_one, kloostermanSum_prime_dvd_right hp hnot_dvd (dvd_zero _),
        norm_neg, norm_one, mul_one]
    · rw [kloostermanSum_prime_pow_ramanujan_zero hp (by omega) hnot_dvd,
        norm_zero, mul_zero]
      positivity

/-! ## Section 5: General Modulus Bound and Ramanujan Sum Bound -/

/-- Helper: splitting a modulus `q > 1` into its `minFac`-primary part `p ^ k` and coprime cofactor `q₂`. -/
lemma split_prime_pow {q : ℕ} (hq : 1 < q) :
    ∃ p k q₂ : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ q₂ ∧ q₂ < q ∧
      q = p ^ k * q₂ ∧ Nat.Coprime (p ^ k) q₂ ∧
      q.primeFactors.card = 1 + q₂.primeFactors.card := by
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime hq.ne'
  have hp_dvd : p ∣ q := Nat.minFac_dvd q
  let k := q.factorization p
  have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
  have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
  let q₂ := q / p ^ k
  have hq_eq : q = p ^ k * q₂ := (Nat.mul_div_cancel' hpk_dvd).symm
  have hq₂_pos : 1 ≤ q₂ :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_eq; omega
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hq₂_lt : q₂ < q := by
    calc
      q₂ = 1 * q₂ := (one_mul _).symm
      _ < p ^ k * q₂ := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
      _ = q := hq_eq.symm
  have hnot_dvd_q₂ : ¬ p ∣ q₂ := by
    intro h
    have hpk1 : p ^ (k + 1) ∣ q := by
      rw [hq_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ k) h
    have hle := (hp.pow_dvd_iff_le_factorization (by omega : q ≠ 0)).mp hpk1
    omega
  have hcop : Nat.Coprime (p ^ k) q₂ :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd_q₂).pow_left k
  have hpf : q.primeFactors = insert p q₂.primeFactors := by
    rw [hq_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega : q₂ ≠ 0),
      Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp]
    simp
  have hp_not_mem : p ∉ q₂.primeFactors := by
    intro h
    exact hnot_dvd_q₂ (Nat.dvd_of_mem_primeFactors h)
  have hcard : q.primeFactors.card = 1 + q₂.primeFactors.card := by
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem, add_comm]
  exact ⟨p, k, q₂, hp, hk, hq₂_pos, hq₂_lt, hq_eq, hcop, hcard⟩

lemma gcd_int_mul_coprime {a b c : ℤ} {q : ℕ} (hcop : Nat.Coprime c.natAbs q) :
    Nat.gcd (Int.gcd (a * c) (b * c)) q = Nat.gcd (Int.gcd a b) q := by
  have h1 : Int.gcd (a * c) (b * c) = Int.gcd a b * c.natAbs := by
    simp only [Int.gcd, Int.natAbs_mul]
    exact Nat.gcd_mul_right a.natAbs c.natAbs b.natAbs
  rw [h1]
  exact Nat.Coprime.gcd_mul_right_cancel _ hcop

lemma coprime_zmod_inv_val {n m : ℕ} [NeZero n] (h : Nat.Coprime m n) :
    Nat.Coprime ((m : ZMod n)⁻¹.val) n := by
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  exact isUnit_iff_exists_inv.mpr ⟨(m : ZMod n), by rw [mul_comm, ZMod.coe_mul_inv_eq_one m h]⟩

/-- General Ramanujan sum bound: for all `q ≥ 1` and `m : ℤ`, `‖K(m, 0; q)‖ ≤ gcd(|m|, q)`. -/
theorem ramanujanSum_bound {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ‖kloostermanSum q m 0‖ ≤ (Nat.gcd m.natAbs q : ℝ) := by
  induction q using Nat.strong_induction_on generalizing m with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      rw [kloostermanSum_one, norm_one]
      simp
    · obtain ⟨p, k, q₂, hp, hk, hq₂_pos, hq₂_lt, hq_eq, hcop, _⟩ := split_prime_pow (by omega : 1 < q)
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
      have : NeZero q₂ := ⟨(by omega : q₂ ≠ 0)⟩
      rw [hq_eq, kloostermanSum_mul_coprime_inv hpk_pos (by omega : 0 < q₂) hcop m 0,
        zero_mul, zero_mul, norm_mul]
      set c₁ : ℤ := (((q₂ : ZMod (p ^ k))⁻¹.val : ℕ) : ℤ)
      set c₂ : ℤ := ((((p ^ k : ℕ) : ZMod q₂)⁻¹.val : ℕ) : ℤ)
      have hc₁_cop : Nat.Coprime c₁.natAbs (p ^ k) := by
        rw [show c₁.natAbs = (q₂ : ZMod (p ^ k))⁻¹.val from Int.natAbs_natCast _]
        exact coprime_zmod_inv_val hcop.symm
      have hc₂_cop : Nat.Coprime c₂.natAbs q₂ := by
        rw [show c₂.natAbs = ((p ^ k : ℕ) : ZMod q₂)⁻¹.val from Int.natAbs_natCast _]
        exact coprime_zmod_inv_val hcop
      have h1 := ramanujanSum_prime_pow_bound hp hk (m * c₁)
      have h2 := ih q₂ hq₂_lt hq₂_pos (m * c₂)
      have hg1 : Nat.gcd (m * c₁).natAbs (p ^ k) = Nat.gcd m.natAbs (p ^ k) := by
        rw [Int.natAbs_mul]
        exact Nat.Coprime.gcd_mul_right_cancel _ hc₁_cop
      have hg2 : Nat.gcd (m * c₂).natAbs q₂ = Nat.gcd m.natAbs q₂ := by
        rw [Int.natAbs_mul]
        exact Nat.Coprime.gcd_mul_right_cancel _ hc₂_cop
      rw [hg1] at h1
      rw [hg2] at h2
      have hgcd_mul : Nat.gcd m.natAbs (p ^ k * q₂) = Nat.gcd m.natAbs (p ^ k) * Nat.gcd m.natAbs q₂ :=
        hcop.gcd_mul m.natAbs
      calc
        ‖kloostermanSum (p ^ k) (m * c₁) 0‖ * ‖kloostermanSum q₂ (m * c₂) 0‖
          ≤ (Nat.gcd m.natAbs (p ^ k) : ℝ) * (Nat.gcd m.natAbs q₂ : ℝ) := by gcongr
        _ = (Nat.gcd m.natAbs (p ^ k * q₂) : ℝ) := by
            rw [hgcd_mul, Nat.cast_mul]

/-- `2 ^ ω(q) ≤ τ(q)` for all `q ≥ 1`. -/
lemma two_pow_card_primeFactors_le_card_divisors {q : ℕ} (hq : 1 ≤ q) :
    2 ^ q.primeFactors.card ≤ q.divisors.card := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      norm_num
    · obtain ⟨p, k, q₂, hp, hk, hq₂_pos, hq₂_lt, hq_eq, hcop, hcard⟩ := split_prime_pow (by omega : 1 < q)
      have hdiv_pk : 2 ≤ (p ^ k).divisors.card := by
        have hsub : ({1, p} : Finset ℕ) ⊆ (p ^ k).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx1 | hxp
          · rw [hx1]; exact Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero k hp.ne_zero⟩
          · rw [hxp]; exact Nat.mem_divisors.mpr ⟨dvd_pow_self p (by omega : k ≠ 0), pow_ne_zero k hp.ne_zero⟩
        have h2 : ({1, p} : Finset ℕ).card = 2 := by
          rw [Finset.card_pair hp.ne_one.symm]
        exact h2 ▸ Finset.card_le_card hsub
      have hdiv_mul : (p ^ k).divisors.card * q₂.divisors.card ≤ (p ^ k * q₂).divisors.card := by
        have hcard_prod : ((p ^ k).divisors ×ˢ q₂.divisors).card =
            (p ^ k).divisors.card * q₂.divisors.card := Finset.card_product _ _
        rw [← hcard_prod]
        refine Finset.card_le_card_of_injOn (fun d : ℕ × ℕ => d.1 * d.2) ?_ ?_
        · intro d hd
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at hd ⊢
          exact ⟨Nat.mul_dvd_mul hd.1.1 hd.2.1, mul_ne_zero hd.1.2 hd.2.2⟩
        · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at h₁ h₂
          have ha₁_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (pow_pos hp.pos k)
          have hcop_a₁_b₂ : Nat.Coprime a₁ b₂ := hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1
          have hcop_a₂_b₁ : Nat.Coprime a₂ b₁ := hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1
          have ha₁_dvd : a₁ ∣ a₂ := hcop_a₁_b₂.dvd_of_dvd_mul_right ⟨b₁, heq.symm⟩
          have ha₂_dvd : a₂ ∣ a₁ := hcop_a₂_b₁.dvd_of_dvd_mul_right ⟨b₂, heq⟩
          have ha_eq : a₁ = a₂ := Nat.dvd_antisymm ha₁_dvd ha₂_dvd
          subst ha_eq
          have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha₁_pos heq
          exact Prod.ext rfl hb_eq
      have hih := ih q₂ hq₂_lt hq₂_pos
      calc
        2 ^ q.primeFactors.card = 2 ^ (1 + q₂.primeFactors.card) := by rw [hcard]
        _ = 2 * 2 ^ q₂.primeFactors.card := by rw [pow_add, pow_one]
        _ ≤ (p ^ k).divisors.card * q₂.divisors.card := Nat.mul_le_mul hdiv_pk hih
        _ ≤ (p ^ k * q₂).divisors.card := hdiv_mul
        _ = q.divisors.card := by rw [← hq_eq]

/-- General modulus Kloosterman bound in terms of `4 ^ ω(q)`. -/
theorem kloostermanSum_bound_primeFactors {q : ℕ} (hq : 1 ≤ q) (a b : ℤ) :
    ‖kloostermanSum q a b‖ ≤
      (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Nat.gcd (Int.gcd a b) q : ℝ) ^ (1 / 4 : ℝ) := by
  induction q using Nat.strong_induction_on generalizing a b with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      rw [kloostermanSum_one, norm_one]
      simp
    · obtain ⟨p, k, q₂, hp, hk, hq₂_pos, hq₂_lt, hq_eq, hcop, hcard⟩ := split_prime_pow (by omega : 1 < q)
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
      have : NeZero q₂ := ⟨(by omega : q₂ ≠ 0)⟩
      rw [hq_eq, kloostermanSum_mul_coprime_inv hpk_pos (by omega : 0 < q₂) hcop a b, norm_mul]
      set c₁ : ℤ := (((q₂ : ZMod (p ^ k))⁻¹.val : ℕ) : ℤ)
      set c₂ : ℤ := ((((p ^ k : ℕ) : ZMod q₂)⁻¹.val : ℕ) : ℤ)
      have hc₁_cop : Nat.Coprime c₁.natAbs (p ^ k) := by
        rw [show c₁.natAbs = (q₂ : ZMod (p ^ k))⁻¹.val from Int.natAbs_natCast _]
        exact coprime_zmod_inv_val hcop.symm
      have hc₂_cop : Nat.Coprime c₂.natAbs q₂ := by
        rw [show c₂.natAbs = ((p ^ k : ℕ) : ZMod q₂)⁻¹.val from Int.natAbs_natCast _]
        exact coprime_zmod_inv_val hcop
      have h1 := kloostermanSum_prime_pow_bound hp hk (a * c₁) (b * c₁)
      have h2 := ih q₂ hq₂_lt hq₂_pos (a * c₂) (b * c₂)
      rw [gcd_int_mul_coprime hc₁_cop] at h1
      rw [gcd_int_mul_coprime hc₂_cop] at h2
      have hgcd_mul : Nat.gcd (Int.gcd a b) (p ^ k * q₂) =
          Nat.gcd (Int.gcd a b) (p ^ k) * Nat.gcd (Int.gcd a b) q₂ :=
        hcop.gcd_mul (Int.gcd a b)
      have hcard' : (p ^ k * q₂).primeFactors.card = 1 + q₂.primeFactors.card := by
        rw [← hq_eq, hcard]
      calc
        ‖kloostermanSum (p ^ k) (a * c₁) (b * c₁)‖ * ‖kloostermanSum q₂ (a * c₂) (b * c₂)‖
          ≤ (4 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd a b) (p ^ k) : ℝ) ^ (1 / 4 : ℝ)) *
            ((4 : ℝ) ^ q₂.primeFactors.card * (q₂ : ℝ) ^ (3 / 4 : ℝ) *
              (Nat.gcd (Int.gcd a b) q₂ : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = (4 * (4 : ℝ) ^ q₂.primeFactors.card) *
            (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (q₂ : ℝ) ^ (3 / 4 : ℝ)) *
            ((Nat.gcd (Int.gcd a b) (p ^ k) : ℝ) ^ (1 / 4 : ℝ) *
              (Nat.gcd (Int.gcd a b) q₂ : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (4 : ℝ) ^ (p ^ k * q₂).primeFactors.card * ((p ^ k * q₂ : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
            (Nat.gcd (Int.gcd a b) (p ^ k * q₂) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [hcard', pow_add, pow_one,
            ← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul,
            ← Real.mul_rpow (by positivity) (by positivity), ← Nat.cast_mul, ← hgcd_mul]

/-- General elementary `q^{3/4}` Kloosterman bound for all `q ≥ 1` and all `a, b : ℤ`. -/
theorem kloostermanSum_bound {q : ℕ} (hq : 1 ≤ q) (a b : ℤ) :
    ‖kloostermanSum q a b‖ ≤
      ((q.divisors.card : ℝ) ^ 2) * (q : ℝ) ^ (3 / 4 : ℝ) *
        (Nat.gcd (Int.gcd a b) q : ℝ) ^ (1 / 4 : ℝ) := by
  have h4 : (4 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) ^ 2 := by
    have h2 : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast two_pow_card_primeFactors_le_card_divisors hq
    have h4eq : (4 : ℝ) ^ q.primeFactors.card = ((2 ^ q.primeFactors.card : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4eq]
    nlinarith
  calc
    ‖kloostermanSum q a b‖
      ≤ (4 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (3 / 4 : ℝ) *
          (Nat.gcd (Int.gcd a b) q : ℝ) ^ (1 / 4 : ℝ) :=
        kloostermanSum_bound_primeFactors hq a b
    _ ≤ ((q.divisors.card : ℝ) ^ 2) * (q : ℝ) ^ (3 / 4 : ℝ) *
          (Nat.gcd (Int.gcd a b) q : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr

/-! ## Section 6: Lemma K (Modular Hyperbola Counting) -/

/-- Lower bound `‖1 - e(j / q)‖ ≥ 4 * |j|_mod / q` for `j ∈ ZMod q`. -/
lemma norm_one_sub_eZMod_ge {q : ℕ} [NeZero q] (j : ZMod q) :
    4 * (j.valMinAbs.natAbs : ℝ) / (q : ℝ) ≤ ‖(1 : ℂ) - eZMod j‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  set m : ℤ := j.valMinAbs
  have hm_cast : (m : ZMod q) = j := ZMod.coe_valMinAbs j
  have he_eq : eZMod j = eMod q m := by rw [← hm_cast, eZMod_intCast]
  rw [he_eq]
  set α : ℝ := Real.pi * (m : ℝ) / (q : ℝ)
  have hexp_eq : eMod q m = Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) := by
    unfold eMod
    congr 1
    dsimp only [α]
    push_cast
    ring
  rw [hexp_eq]
  have hfactor : (1 : ℂ) - Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) *
        (Complex.exp ((-(α : ℝ) : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : (α : ℂ) * Complex.I + (-(α : ℝ) : ℂ) * Complex.I = 0 := by ring
    have h2 : (α : ℂ) * Complex.I + (α : ℂ) * Complex.I = ((2 * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h0, h2, Complex.exp_zero]
  have hdiff : Complex.exp ((-(α : ℝ) : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      -(2 * (Real.sin α : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfactor, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, norm_mul,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  -- Now bound `2 * |sin α| ≥ 4 * |m| / q`.
  have hm_le_half : 2 * m.natAbs ≤ q := by
    have h1 := ZMod.natAbs_valMinAbs_le j
    change m.natAbs ≤ q / 2 at h1
    omega
  have hm_abs_real : |(m : ℝ)| = (m.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hα_abs : |α| = Real.pi * (m.natAbs : ℝ) / (q : ℝ) := by
    dsimp only [α]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq_pos, hm_abs_real]
  have hα_le : |α| ≤ Real.pi / 2 := by
    rw [hα_abs, div_le_div_iff₀ hq_pos two_pos]
    have h2m : 2 * (m.natAbs : ℝ) ≤ (q : ℝ) := by exact_mod_cast hm_le_half
    nlinarith [Real.pi_pos]
  have hsin_eq : |Real.sin α| = Real.sin |α| := by
    rcases le_total 0 α with hα | hα
    · rw [abs_of_nonneg hα, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith [abs_of_nonneg hα ▸ hα_le, Real.pi_pos])
    · have hneg_ge : 0 ≤ -α := by linarith
      have hneg_le : -α ≤ Real.pi := by linarith [abs_of_nonpos hα ▸ hα_le, Real.pi_pos]
      have hsin_nn : 0 ≤ Real.sin (-α) := Real.sin_nonneg_of_nonneg_of_le_pi hneg_ge hneg_le
      have hsin_np : Real.sin α ≤ 0 := by rw [Real.sin_neg] at hsin_nn; linarith
      rw [abs_of_nonpos hα, abs_of_nonpos hsin_np, Real.sin_neg]
  have hsin_lb : 2 / Real.pi * |α| ≤ Real.sin |α| := Real.mul_le_sin (abs_nonneg α) hα_le
  rw [hsin_eq]
  have hval : 2 * (2 / Real.pi * |α|) = 4 * (m.natAbs : ℝ) / (q : ℝ) := by
    rw [hα_abs]
    field_simp [Real.pi_ne_zero, hq_pos.ne']
    ring
  linarith

lemma eZMod_mul_natCast {q : ℕ} [NeZero q] (j : ZMod q) (k : ℕ) :
    eZMod (j * (k : ZMod q)) = (eZMod j) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, eZMod_add, ih, pow_succ]

/-- Geometric series bound for exponential sums over an integer interval `Icc A B`. -/
lemma norm_sum_Icc_eZMod_le {q : ℕ} [NeZero q] (A B : ℤ) (hAB : A ≤ B)
    {j : ZMod q} (hj : j ≠ 0) :
    ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ ≤
      (q : ℝ) / (2 * (j.valMinAbs.natAbs : ℝ)) := by
  set N : ℕ := (B - A + 1).toNat
  have hN_cast : (N : ℤ) = B - A + 1 := Int.toNat_of_nonneg (by omega)
  have hreindex : ∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q)) =
      eZMod (j * (A : ZMod q)) * ∑ k ∈ Finset.range N, (eZMod j) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => (n - A).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hAn, hnB⟩
      exact Finset.mem_range.mpr (by omega)
    · intro n₁ h₁ n₂ h₂ heq
      rcases Finset.mem_Icc.mp h₁ with ⟨hA1, _⟩
      rcases Finset.mem_Icc.mp h₂ with ⟨hA2, _⟩
      omega
    · intro k hk
      have hklt : k < N := Finset.mem_range.mp hk
      refine ⟨A + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hAn, _⟩
      have hneq : (n : ZMod q) = (A : ZMod q) + (((n - A).toNat : ℕ) : ZMod q) := by
        have hZ : n = A + ((n - A).toNat : ℤ) := by omega
        conv_lhs => rw [hZ]
        push_cast
        rfl
      rw [hneq, mul_add, eZMod_add, eZMod_mul_natCast]
  have hgeom : ((1 : ℂ) - eZMod j) * ∑ k ∈ Finset.range N, (eZMod j) ^ k = 1 - (eZMod j) ^ N := by
    clear hreindex hN_cast hAB
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hprod_bound : ‖(1 : ℂ) - eZMod j‖ * ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ ≤ 2 := by
    rw [hreindex, norm_mul, norm_eZMod, one_mul, ← norm_mul, hgeom]
    calc
      ‖(1 : ℂ) - (eZMod j) ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖(eZMod j) ^ N‖ := norm_sub_le _ _
      _ = 1 + ‖eZMod j‖ ^ N := by rw [norm_one, norm_pow]
      _ = 2 := by rw [norm_eZMod, one_pow]; norm_num
  have hlb := norm_one_sub_eZMod_ge j
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hm_ne : j.valMinAbs ≠ 0 := by
    intro h0
    apply hj
    rw [← ZMod.coe_valMinAbs j, h0, Int.cast_zero]
  have hm_pos : (0 : ℝ) < (j.valMinAbs.natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm_ne)
  have hmul : (4 * (j.valMinAbs.natAbs : ℝ) / (q : ℝ)) *
      ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ ≤ 2 := by
    calc
      (4 * (j.valMinAbs.natAbs : ℝ) / (q : ℝ)) * ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖
        ≤ ‖(1 : ℂ) - eZMod j‖ * ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ := by gcongr
      _ ≤ 2 := hprod_bound
  rw [le_div_iff₀ (by positivity)]
  have hmul' := mul_le_mul_of_nonneg_right hmul hq_pos.le
  have hsimp : 4 * (j.valMinAbs.natAbs : ℝ) / (q : ℝ) *
      ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ * (q : ℝ) =
      4 * (j.valMinAbs.natAbs : ℝ) * ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ := by
    field_simp [hq_pos.ne']
  linarith

/-- Combined min bound for exponential sums over `Icc A B`. -/
lemma norm_sum_Icc_eZMod_le_min {q : ℕ} [NeZero q] (A B : ℤ) (hAB : A ≤ B)
    {j : ZMod q} (hj : j ≠ 0) :
    ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖ ≤
      min ((B : ℝ) - (A : ℝ) + 1) ((q : ℝ) / (2 * (j.valMinAbs.natAbs : ℝ))) := by
  refine le_min ?_ (norm_sum_Icc_eZMod_le A B hAB hj)
  calc
    ‖∑ n ∈ Finset.Icc A B, eZMod (j * (n : ZMod q))‖
      ≤ ∑ n ∈ Finset.Icc A B, ‖eZMod (j * (n : ZMod q))‖ := norm_sum_le _ _
    _ = ((Finset.Icc A B).card : ℝ) := by simp [norm_eZMod]
    _ = (B : ℝ) - (A : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ B + 1 - A := by omega
        have hcast : (((B + 1 - A).toNat : ℕ) : ℤ) = B + 1 - A := Int.toNat_of_nonneg hnn
        have hR : (((B + 1 - A).toNat : ℕ) : ℝ) = ((B + 1 - A : ℤ) : ℝ) := by exact_mod_cast hcast
        rw [hR]
        push_cast
        ring

/-- Elementary harmonic sum bound `∑_{t = 1}^N 1 / t ≤ 1 + log N` for `N ≥ 1`. -/
lemma sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
  linarith

lemma one_add_log_le_two_mul_log_two_mul {q : ℕ} (hq : 1 ≤ q) :
    1 + Real.log (q : ℝ) ≤ 2 * Real.log (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [Real.log_mul two_ne_zero hq_pos.ne']
  have hlog2 := one_le_two_mul_log_two
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
  linarith

/-- Telescoping bound `∑_{d = 1}^N 1 / (d * √d) ≤ 3 - 2 / √N` for `N ≥ 1`. -/
lemma sum_inv_mul_sqrt_le_three_sub {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ 3 - 2 / Real.sqrt (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have hdiff_sq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
        have hsub : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        nlinarith
      have hsum_le : Real.sqrt (k : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) ≤
          2 * ((k + 1 : ℕ) : ℝ) := by
        have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
        nlinarith
      have hnum : Real.sqrt (k : ℝ) ≤
          2 * ((k + 1 : ℕ) : ℝ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
        nlinarith
      rw [div_sub_div _ _ hsk_pos.ne' hsk1_pos.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_mul_sqrt_le_three (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ 3 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have h := sum_inv_mul_sqrt_le_three_sub (by omega : 1 ≤ N)
    have hnn : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
    linarith

/-- At most 2 elements `j : ZMod q` have a given `j.valMinAbs.natAbs = m`. -/
lemma card_filter_valMinAbs_natAbs_le_two {q : ℕ} [NeZero q] (m : ℕ) :
    (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m)).card ≤ 2 := by
  let T : Finset (ZMod q) := {(m : ZMod q), -((m : ZMod q))}
  have hsub : Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m) ⊆ T := by
    intro j hj
    have hm : j.valMinAbs.natAbs = m := (Finset.mem_filter.mp hj).2
    rcases Int.natAbs_eq j.valMinAbs with hpos | hneg
    · have h1 : j = (m : ZMod q) := by
        rw [← ZMod.coe_valMinAbs j, hpos, hm, Int.cast_natCast]
      rw [h1]; simp [T]
    · have h1 : j = -((m : ZMod q)) := by
        rw [← ZMod.coe_valMinAbs j, hneg, hm, Int.cast_neg, Int.cast_natCast]
      rw [h1]; simp [T]
  calc
    (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m)).card ≤ T.card :=
      Finset.card_le_card hsub
    _ ≤ 2 := by
      dsimp only [T]
      calc
        ({(m : ZMod q), -((m : ZMod q))} : Finset (ZMod q)).card
          ≤ ({-((m : ZMod q))} : Finset (ZMod q)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by norm_num

/-- Bound for the 1D error sum in Lemma K: `∑_{j ≠ 0} gcd(|j|, q) / (2 |j|) ≤ τ(q) (1 + log q)`. -/
lemma sum_zmod_ne_zero_gcd_div_le {q : ℕ} [NeZero q] :
    ∑ j ∈ (Finset.univ : Finset (ZMod q)).filter (· ≠ 0),
      (Nat.gcd j.valMinAbs.natAbs q : ℝ) / (2 * (j.valMinAbs.natAbs : ℝ)) ≤
    (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hq_pos : 1 ≤ q := NeZero.pos q
  let S := (Finset.univ : Finset (ZMod q)).filter (· ≠ 0)
  have hmaps : ∀ j ∈ S, j.valMinAbs.natAbs ∈ Finset.Icc 1 q := by
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hm0 : j.valMinAbs ≠ 0 := fun h => hj0 (by rw [← ZMod.coe_valMinAbs j, h, Int.cast_zero])
    exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hm0, (ZMod.natAbs_valMinAbs_le j).trans (Nat.div_le_self q 2)⟩
  -- Group `j ∈ S` by `m = j.valMinAbs.natAbs ∈ Icc 1 q`.
  have hstep1 :
      ∑ j ∈ S, (Nat.gcd j.valMinAbs.natAbs q : ℝ) / (2 * (j.valMinAbs.natAbs : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 q, (Nat.gcd m q : ℝ) / (m : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 q)
      (g := fun j : ZMod q => j.valMinAbs.natAbs) hmaps]
    refine Finset.sum_le_sum fun m hm => ?_
    have hconst : ∀ j ∈ S.filter (fun j => j.valMinAbs.natAbs = m),
        (Nat.gcd j.valMinAbs.natAbs q : ℝ) / (2 * (j.valMinAbs.natAbs : ℝ)) =
        (Nat.gcd m q : ℝ) / (2 * (m : ℝ)) := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.filter (fun j => j.valMinAbs.natAbs = m)).card ≤ 2 := by
      calc
        (S.filter (fun j => j.valMinAbs.natAbs = m)).card
          ≤ (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m)).card := by
            refine Finset.card_le_card ?_
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
        _ ≤ 2 := card_filter_valMinAbs_natAbs_le_two m
    have hcardR : ((S.filter (fun j => j.valMinAbs.natAbs = m)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard
    have hnn : 0 ≤ (Nat.gcd m q : ℝ) / (2 * (m : ℝ)) := by positivity
    calc
      ((S.filter (fun j => j.valMinAbs.natAbs = m)).card : ℝ) * ((Nat.gcd m q : ℝ) / (2 * (m : ℝ)))
        ≤ 2 * ((Nat.gcd m q : ℝ) / (2 * (m : ℝ))) := by gcongr
      _ = (Nat.gcd m q : ℝ) / (m : ℝ) := by ring
  -- Group `m ∈ Icc 1 q` by `d = Nat.gcd m q ∈ q.divisors`.
  have hstep2 :
      ∑ m ∈ Finset.Icc 1 q, (Nat.gcd m q : ℝ) / (m : ℝ) ≤
      (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hmaps_d : ∀ m ∈ Finset.Icc 1 q, Nat.gcd m q ∈ q.divisors := by
      intro m _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m q, NeZero.ne q⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 q) (t := q.divisors)
      (g := fun m => Nat.gcd m q) hmaps_d]
    calc
      ∑ d ∈ q.divisors, ∑ m ∈ (Finset.Icc 1 q).filter (fun m => Nat.gcd m q = d),
          (Nat.gcd m q : ℝ) / (m : ℝ)
        ≤ ∑ d ∈ q.divisors, (1 + Real.log (q : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          have hinj : ∑ m ∈ (Finset.Icc 1 q).filter (fun m => Nat.gcd m q = d),
                (Nat.gcd m q : ℝ) / (m : ℝ) ≤
              ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) := by
            let F := (Finset.Icc 1 q).filter (fun m => Nat.gcd m q = d)
            have hterm : ∀ m ∈ F,
                (Nat.gcd m q : ℝ) / (m : ℝ) = (1 : ℝ) / ((m / d : ℕ) : ℝ) := by
              intro m hm
              have hgcd : Nat.gcd m q = d := (Finset.mem_filter.mp hm).2
              have hdvd : d ∣ m := hgcd ▸ Nat.gcd_dvd_left m q
              have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
              rw [hgcd, hm_eq]
              field_simp [hd_posR.ne']
            have hinjOn : Set.InjOn (fun m => m / d) (F : Set ℕ) := by
              intro m₁ h₁ m₂ h₂ heq
              dsimp only at heq
              have hdvd₁ : d ∣ m₁ := (Finset.mem_filter.mp h₁).2 ▸ Nat.gcd_dvd_left m₁ q
              have hdvd₂ : d ∣ m₂ := (Finset.mem_filter.mp h₂).2 ▸ Nat.gcd_dvd_left m₂ q
              calc
                m₁ = d * (m₁ / d) := (Nat.mul_div_cancel' hdvd₁).symm
                _ = d * (m₂ / d) := by rw [heq]
                _ = m₂ := Nat.mul_div_cancel' hdvd₂
            have hsub : F.image (fun m => m / d) ⊆ Finset.Icc 1 q := by
              intro t ht
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
              have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
              have hdvd : d ∣ m := (Finset.mem_filter.mp hm).2 ▸ Nat.gcd_dvd_left m q
              have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdvd
              exact Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, (Nat.div_le_self m d).trans hm_icc.2⟩
            calc
              ∑ m ∈ F, (Nat.gcd m q : ℝ) / (m : ℝ)
                = ∑ m ∈ F, (1 : ℝ) / ((m / d : ℕ) : ℝ) := Finset.sum_congr rfl hterm
              _ = ∑ t ∈ F.image (fun m => m / d), (1 : ℝ) / (t : ℝ) :=
                  (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ))
                    (fun x hx y hy h => hinjOn hx hy h)).symm
              _ ≤ ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          exact hinj.trans (sum_inv_Icc_le_one_add_log hq_pos)
      _ = (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact hstep1.trans hstep2

/-- Bound for the 2D error sum in Lemma K:
`∑_{j₁ ≠ 0} ∑_{j₂ ≠ 0} gcd(|j₁|, |j₂|, q)^{1/4} / (4 |j₁| |j₂|) ≤ 3 (1 + log q)^2`. -/
lemma sum_zmod_ne_zero_pair_gcd_rpow_div_le {q : ℕ} [NeZero q] :
    ∑ j₁ ∈ (Finset.univ : Finset (ZMod q)).filter (· ≠ 0),
      ∑ j₂ ∈ (Finset.univ : Finset (ZMod q)).filter (· ≠ 0),
        (Nat.gcd (Nat.gcd j₁.valMinAbs.natAbs j₂.valMinAbs.natAbs) q : ℝ) ^ (1 / 4 : ℝ) /
          (4 * (j₁.valMinAbs.natAbs : ℝ) * (j₂.valMinAbs.natAbs : ℝ)) ≤
    3 * (1 + Real.log (q : ℝ)) ^ 2 := by
  have hq_pos : 1 ≤ q := NeZero.pos q
  let S := (Finset.univ : Finset (ZMod q)).filter (· ≠ 0)
  have hmaps : ∀ j ∈ S, j.valMinAbs.natAbs ∈ Finset.Icc 1 q := by
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hm0 : j.valMinAbs ≠ 0 := fun h => hj0 (by rw [← ZMod.coe_valMinAbs j, h, Int.cast_zero])
    exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hm0, (ZMod.natAbs_valMinAbs_le j).trans (Nat.div_le_self q 2)⟩
  -- Step 1: Pass from `(j₁, j₂) ∈ S ×ˢ S` to `(m₁, m₂) ∈ Icc 1 q ×ˢ Icc 1 q`, cancelling `4 = 2 * 2`.
  have hstep1 :
      ∑ j₁ ∈ S, ∑ j₂ ∈ S,
        (Nat.gcd (Nat.gcd j₁.valMinAbs.natAbs j₂.valMinAbs.natAbs) q : ℝ) ^ (1 / 4 : ℝ) /
          (4 * (j₁.valMinAbs.natAbs : ℝ) * (j₂.valMinAbs.natAbs : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 q ×ˢ Finset.Icc 1 q,
        (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ)) := by
    rw [← Finset.sum_product']
    have hmaps2 : ∀ jj ∈ S ×ˢ S, (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) ∈
        Finset.Icc 1 q ×ˢ Finset.Icc 1 q := by
      intro jj hjj
      rcases Finset.mem_product.mp hjj with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨hmaps jj.1 h1, hmaps jj.2 h2⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := Finset.Icc 1 q ×ˢ Finset.Icc 1 q)
      (g := fun jj : ZMod q × ZMod q => (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs)) hmaps2]
    refine Finset.sum_le_sum fun m hm => ?_
    have hconst : ∀ jj ∈ (S ×ˢ S).filter (fun jj => (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) = m),
        (Nat.gcd (Nat.gcd jj.1.valMinAbs.natAbs jj.2.valMinAbs.natAbs) q : ℝ) ^ (1 / 4 : ℝ) /
          (4 * (jj.1.valMinAbs.natAbs : ℝ) * (jj.2.valMinAbs.natAbs : ℝ)) =
        (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / (4 * (m.1 : ℝ) * (m.2 : ℝ)) := by
      intro jj hjj
      have heq := (Finset.mem_filter.mp hjj).2
      have h1 : jj.1.valMinAbs.natAbs = m.1 := congrArg Prod.fst heq
      have h2 : jj.2.valMinAbs.natAbs = m.2 := congrArg Prod.snd heq
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((S ×ˢ S).filter (fun jj => (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) = m)).card ≤ 4 := by
      have hsub : (S ×ˢ S).filter (fun jj => (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) = m) ⊆
          (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m.1)) ×ˢ
          (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m.2)) := by
        intro jj hjj
        have heq := (Finset.mem_filter.mp hjj).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst heq⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd heq⟩⟩
      calc
        ((S ×ˢ S).filter (fun jj => (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) = m)).card
          ≤ ((Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m.1)) ×ˢ
              (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m.2))).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m.1)).card *
            (Finset.univ.filter (fun j : ZMod q => j.valMinAbs.natAbs = m.2)).card :=
            Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul (card_filter_valMinAbs_natAbs_le_two m.1)
            (card_filter_valMinAbs_natAbs_le_two m.2)
        _ = 4 := by norm_num
    have hcardR : (((S ×ˢ S).filter (fun jj =>
        (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) = m)).card : ℝ) ≤ 4 := by
      exact_mod_cast hcard
    have hnn : 0 ≤ (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / (4 * (m.1 : ℝ) * (m.2 : ℝ)) := by
      positivity
    calc
      (((S ×ˢ S).filter (fun jj =>
          (jj.1.valMinAbs.natAbs, jj.2.valMinAbs.natAbs) = m)).card : ℝ) *
        ((Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / (4 * (m.1 : ℝ) * (m.2 : ℝ)))
        ≤ 4 * ((Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / (4 * (m.1 : ℝ) * (m.2 : ℝ))) := by
          gcongr
      _ = (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ)) := by ring
  -- Step 2: Group `(m₁, m₂)` by `d = Nat.gcd (Nat.gcd m₁ m₂) q ∈ q.divisors`.
  have hstep2 :
      ∑ m ∈ Finset.Icc 1 q ×ˢ Finset.Icc 1 q,
        (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ)) ≤
      3 * (1 + Real.log (q : ℝ)) ^ 2 := by
    have hmaps_d : ∀ m ∈ Finset.Icc 1 q ×ˢ Finset.Icc 1 q, Nat.gcd (Nat.gcd m.1 m.2) q ∈ q.divisors := by
      intro m _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ q, NeZero.ne q⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 q ×ˢ Finset.Icc 1 q) (t := q.divisors)
      (g := fun m : ℕ × ℕ => Nat.gcd (Nat.gcd m.1 m.2) q) hmaps_d]
    have hper_d : ∀ d ∈ q.divisors,
        ∑ m ∈ (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter (fun m => Nat.gcd (Nat.gcd m.1 m.2) q = d),
          (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ)) ≤
        ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * (1 + Real.log (q : ℝ)) ^ 2 := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      let F := (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter (fun m => Nat.gcd (Nat.gcd m.1 m.2) q = d)
      have hterm : ∀ m ∈ F,
          (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ)) =
          ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ 2) *
            ((1 : ℝ) / ((m.1 / d : ℕ) : ℝ) * ((1 : ℝ) / ((m.2 / d : ℕ) : ℝ))) := by
        intro m hm
        have hgcd : Nat.gcd (Nat.gcd m.1 m.2) q = d := (Finset.mem_filter.mp hm).2
        have hdvd1 : d ∣ m.1 := dvd_trans (hgcd ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_left m.1 m.2)
        have hdvd2 : d ∣ m.2 := dvd_trans (hgcd ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_right m.1 m.2)
        have hm1_eq : (m.1 : ℝ) = (d : ℝ) * ((m.1 / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd1).symm
        have hm2_eq : (m.2 : ℝ) = (d : ℝ) * ((m.2 / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd2).symm
        rw [hgcd, hm1_eq, hm2_eq]
        ring
      have hinjOn : Set.InjOn (fun m : ℕ × ℕ => (m.1 / d, m.2 / d)) (F : Set (ℕ × ℕ)) := by
        intro m₁ h₁ m₂ h₂ heq
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        have hdvd11 : d ∣ m₁.1 := dvd_trans (h1 ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_left _ _)
        have hdvd12 : d ∣ m₁.2 := dvd_trans (h1 ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_right _ _)
        have hdvd21 : d ∣ m₂.1 := dvd_trans (h2 ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_left _ _)
        have hdvd22 : d ∣ m₂.2 := dvd_trans (h2 ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_right _ _)
        have heq1 : m₁.1 / d = m₂.1 / d := congrArg Prod.fst heq
        have heq2 : m₁.2 / d = m₂.2 / d := congrArg Prod.snd heq
        apply Prod.ext
        · calc m₁.1 = d * (m₁.1 / d) := (Nat.mul_div_cancel' hdvd11).symm
            _ = d * (m₂.1 / d) := by rw [heq1]
            _ = m₂.1 := Nat.mul_div_cancel' hdvd21
        · calc m₁.2 = d * (m₁.2 / d) := (Nat.mul_div_cancel' hdvd12).symm
            _ = d * (m₂.2 / d) := by rw [heq2]
            _ = m₂.2 := Nat.mul_div_cancel' hdvd22
      have hsub : F.image (fun m : ℕ × ℕ => (m.1 / d, m.2 / d)) ⊆ Finset.Icc 1 q ×ˢ Finset.Icc 1 q := by
        intro t ht
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hm2⟩
        have hm1_icc := Finset.mem_Icc.mp hm1
        have hm2_icc := Finset.mem_Icc.mp hm2
        have hgcd := (Finset.mem_filter.mp hm).2
        have hdvd1 : d ∣ m.1 := dvd_trans (hgcd ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_left _ _)
        have hdvd2 : d ∣ m.2 := dvd_trans (hgcd ▸ Nat.gcd_dvd_left _ q) (Nat.gcd_dvd_right _ _)
        exact Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd1) hd_pos,
              (Nat.div_le_self m.1 d).trans hm1_icc.2⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd2) hd_pos,
              (Nat.div_le_self m.2 d).trans hm2_icc.2⟩⟩
      have hd_rpow : (d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ 2 ≤ (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
        have hsqrt : (d : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (d : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
        have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_posR.le
        have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          (d : ℝ) ^ (1 / 4 : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ))
            ≤ Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt (d : ℝ)) := by gcongr
          _ = (d : ℝ) * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by ring
          _ = 1 * (d : ℝ) ^ 2 := by rw [hsq]; ring
      have hharm := sum_inv_Icc_le_one_add_log hq_pos
      have hharm_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      calc
        ∑ m ∈ F, (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ))
          = ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ 2) *
              ∑ m ∈ F, ((1 : ℝ) / ((m.1 / d : ℕ) : ℝ) * ((1 : ℝ) / ((m.2 / d : ℕ) : ℝ))) := by
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        _ = ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ 2) *
              ∑ t ∈ F.image (fun m : ℕ × ℕ => (m.1 / d, m.2 / d)),
                ((1 : ℝ) / (t.1 : ℝ) * ((1 : ℝ) / (t.2 : ℝ))) := by
            congr 1
            exact (Finset.sum_image
              (f := fun t : ℕ × ℕ => (1 : ℝ) / (t.1 : ℝ) * ((1 : ℝ) / (t.2 : ℝ)))
              (fun x hx y hy h => hinjOn hx hy h)).symm
        _ ≤ ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ 2) *
              ∑ t ∈ Finset.Icc 1 q ×ˢ Finset.Icc 1 q,
                ((1 : ℝ) / (t.1 : ℝ) * ((1 : ℝ) / (t.2 : ℝ))) := by
            gcongr
        _ = ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ) ^ 2) * (∑ t ∈ Finset.Icc 1 q, (1 : ℝ) / (t : ℝ)) ^ 2 := by
            rw [Finset.sum_product]
            dsimp only
            rw [← Finset.sum_mul_sum]
            ring
        _ ≤ ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * (1 + Real.log (q : ℝ)) ^ 2 := by
            gcongr
    have hdiv_sub : q.divisors ⊆ Finset.Icc 1 q := by
      intro d hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_divisors hd)⟩
    calc
      ∑ d ∈ q.divisors,
          ∑ m ∈ (Finset.Icc 1 q ×ˢ Finset.Icc 1 q).filter (fun m => Nat.gcd (Nat.gcd m.1 m.2) q = d),
            (Nat.gcd (Nat.gcd m.1 m.2) q : ℝ) ^ (1 / 4 : ℝ) / ((m.1 : ℝ) * (m.2 : ℝ))
        ≤ ∑ d ∈ q.divisors, ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * (1 + Real.log (q : ℝ)) ^ 2 :=
          Finset.sum_le_sum hper_d
      _ = (∑ d ∈ q.divisors, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * (1 + Real.log (q : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ d ∈ Finset.Icc 1 q, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) * (1 + Real.log (q : ℝ)) ^ 2 := by
          gcongr
      _ ≤ 3 * (1 + Real.log (q : ℝ)) ^ 2 := by
          gcongr
          exact sum_inv_mul_sqrt_le_three q
  exact hstep1.trans hstep2

/-- Discrete Fourier identity for counting solutions to `k * l ≡ a (mod q)` in `Icc A₁ B₁ ×ˢ Icc A₂ B₂`. -/
lemma modularHyperbola_fourier_identity {q : ℕ} [NeZero q] {a : ℤ} (ha : Int.gcd a q = 1)
    (A₁ B₁ A₂ B₂ : ℤ) :
    ((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℂ) =
    (1 / ((q : ℂ) ^ 2)) *
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        (∑ k ∈ Finset.Icc A₁ B₁, eZMod (j₁ * (k : ZMod q))) *
        (∑ l ∈ Finset.Icc A₂ B₂, eZMod (j₂ * (l : ZMod q))) *
        kloostermanSum q j₁.valMinAbs (j₂.valMinAbs * a) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have ha_cop : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
  let au : (ZMod q)ˣ := ZMod.unitOfIsCoprime a ha_cop
  have hau : (au : ZMod q) = (a : ZMod q) := rfl
  -- Indicator identity for `(k : ZMod q) * (l : ZMod q) = (a : ZMod q)`.
  have hind : ∀ k l : ℤ,
      (if (k : ZMod q) * (l : ZMod q) = (a : ZMod q) then (1 : ℂ) else 0) =
      ∑ x : (ZMod q)ˣ,
        (if (k : ZMod q) - (x : ZMod q) = 0 then (1 : ℂ) else 0) *
        (if (l : ZMod q) - (a : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = 0 then (1 : ℂ) else 0) := by
    intro k l
    by_cases hkl : (k : ZMod q) * (l : ZMod q) = (a : ZMod q)
    · simp only [hkl, ↓reduceIte]
      -- Construct the unique unit `xk` with `(xk : ZMod q) = (k : ZMod q)`.
      have hk_unit : IsUnit (k : ZMod q) := by
        refine isUnit_iff_exists_inv.mpr ⟨(l : ZMod q) * ((au⁻¹ : (ZMod q)ˣ) : ZMod q), ?_⟩
        rw [← mul_assoc, hkl, ← hau, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      let xk : (ZMod q)ˣ := hk_unit.unit
      have hxk : (xk : ZMod q) = (k : ZMod q) := hk_unit.unit_spec
      have hl_eq : (l : ZMod q) = (a : ZMod q) * ((xk⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        have hxk_inv : ((xk⁻¹ : (ZMod q)ˣ) : ZMod q) * (k : ZMod q) = 1 := by
          rw [← hxk, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc
          (l : ZMod q) = (((xk⁻¹ : (ZMod q)ˣ) : ZMod q) * (k : ZMod q)) * (l : ZMod q) := by
            rw [hxk_inv, one_mul]
          _ = ((xk⁻¹ : (ZMod q)ˣ) : ZMod q) * ((k : ZMod q) * (l : ZMod q)) := by ring
          _ = (a : ZMod q) * ((xk⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [hkl, mul_comm]
      rw [Finset.sum_eq_single xk]
      · simp [hxk, hl_eq]
      · intro x _ hne
        have hkx : (k : ZMod q) - (x : ZMod q) ≠ 0 := by
          rw [sub_ne_zero, ← hxk]
          exact fun h => hne (Units.ext h).symm
        simp [hkx]
      · intro h; exact absurd (Finset.mem_univ xk) h
    · simp only [hkl, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : (k : ZMod q) - (x : ZMod q) = 0
      · have hk_eq : (k : ZMod q) = (x : ZMod q) := sub_eq_zero.mp hx
        have hl_ne : (l : ZMod q) - (a : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) ≠ 0 := by
          rw [sub_ne_zero]
          intro hl_eq
          apply hkl
          rw [hk_eq, hl_eq]
          have hxx : (x : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc
            (x : ZMod q) * ((a : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))
              = (a : ZMod q) * ((x : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by ring
            _ = (a : ZMod q) := by rw [hxx, mul_one]
        simp [hl_ne]
      · simp [hx]
  -- Fourier expansion of the indicator `1_{y = 0}` on `ZMod q`.
  have hfour : ∀ y : ZMod q,
      (if y = 0 then (1 : ℂ) else 0) = (1 / (q : ℂ)) * ∑ j : ZMod q, eZMod (j * y) := by
    intro y
    have hcomm : ∀ j : ZMod q, eZMod (j * y) = eZMod (y * j) := fun j => by rw [mul_comm]
    simp_rw [hcomm, sum_eZMod_mul]
    by_cases hy : y = 0
    · simp [hy, hqC]
    · simp [hy]
  -- Rewrite cardinality as a sum of indicators over `Icc A₁ B₁ ×ˢ Icc A₂ B₂`.
  have hcard_sum :
      ((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
          (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℂ) =
      ∑ k ∈ Finset.Icc A₁ B₁, ∑ l ∈ Finset.Icc A₂ B₂,
        if (k : ZMod q) * (l : ZMod q) = (a : ZMod q) then (1 : ℂ) else 0 := by
    rw [← Finset.sum_product', Finset.sum_boole]
  rw [hcard_sum]
  simp_rw [hind, hfour]
  -- Expand each `(k, l, x)` term into a double sum over `(j₁, j₂)`.
  have hexpand_term : ∀ (k l : ℤ) (x : (ZMod q)ˣ),
      ((1 / (q : ℂ)) * ∑ j₁ : ZMod q, eZMod (j₁ * ((k : ZMod q) - (x : ZMod q)))) *
      ((1 / (q : ℂ)) * ∑ j₂ : ZMod q, eZMod (j₂ * ((l : ZMod q) - (a : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
      (1 / ((q : ℂ) ^ 2)) * ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        eZMod (j₁ * (k : ZMod q)) * eZMod (j₂ * (l : ZMod q)) *
        eZMod ((-j₁) * (x : ZMod q) + (-(j₂ * (a : ZMod q))) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
    intro k l x
    have hcoeff : (1 / (q : ℂ)) * (1 / (q : ℂ)) = 1 / ((q : ℂ) ^ 2) := by ring
    calc
      ((1 / (q : ℂ)) * ∑ j₁ : ZMod q, eZMod (j₁ * ((k : ZMod q) - (x : ZMod q)))) *
      ((1 / (q : ℂ)) * ∑ j₂ : ZMod q, eZMod (j₂ * ((l : ZMod q) - (a : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))))
        = (1 / ((q : ℂ) ^ 2)) *
          ((∑ j₁ : ZMod q, eZMod (j₁ * ((k : ZMod q) - (x : ZMod q)))) *
           (∑ j₂ : ZMod q, eZMod (j₂ * ((l : ZMod q) - (a : ZMod q) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))))) := by
            rw [← hcoeff]; ring
      _ = (1 / ((q : ℂ) ^ 2)) * ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
            eZMod (j₁ * (k : ZMod q)) * eZMod (j₂ * (l : ZMod q)) *
            eZMod ((-j₁) * (x : ZMod q) + (-(j₂ * (a : ZMod q))) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
            congr 1
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            rw [← eZMod_add, ← eZMod_add, ← eZMod_add]
            congr 1
            ring
  simp_rw [hexpand_term, ← Finset.mul_sum]
  congr 1
  -- Interchange sums: `(k, l, x, j₁, j₂) → (j₁, j₂, k, l, x)`.
  have hswap1 : ∀ k l : ℤ,
      ∑ x : (ZMod q)ˣ, ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        eZMod (j₁ * (k : ZMod q)) * eZMod (j₂ * (l : ZMod q)) *
        eZMod ((-j₁) * (x : ZMod q) + (-(j₂ * (a : ZMod q))) * ((x⁻¹ : (ZMod q)ˣ) : ZMod q)) =
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        eZMod (j₁ * (k : ZMod q)) * eZMod (j₂ * (l : ZMod q)) *
        kloostermanSum q j₁.valMinAbs (j₂.valMinAbs * a) := by
    intro k l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← kloostermanSum_neg, kloostermanSum_eq_sum_eZMod]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Int.cast_neg, Int.cast_mul, ZMod.coe_valMinAbs]
  simp_rw [hswap1]
  -- Now move `∑ k` and `∑ l` inside `∑ j₁, ∑ j₂`.
  have hswap2 : ∀ k : ℤ,
      ∑ l ∈ Finset.Icc A₂ B₂, ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        eZMod (j₁ * (k : ZMod q)) * eZMod (j₂ * (l : ZMod q)) *
        kloostermanSum q j₁.valMinAbs (j₂.valMinAbs * a) =
      ∑ j₁ : ZMod q, ∑ j₂ : ZMod q,
        eZMod (j₁ * (k : ZMod q)) *
        (∑ l ∈ Finset.Icc A₂ B₂, eZMod (j₂ * (l : ZMod q))) *
        kloostermanSum q j₁.valMinAbs (j₂.valMinAbs * a) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hswap2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Explicit constant `C_K = 20` for Lemma K. -/
def C_K : ℝ := 20

lemma C_K_pos : 0 < C_K := by norm_num [C_K]

/-- Pure real-algebra helper combining the three error bounds in Lemma K. -/
lemma lemmaK_combine_errors {τ q34 l1 l2 r1 r2 : ℝ}
    (hτ : 1 ≤ τ) (hq34 : 1 ≤ q34) (hl1 : 0 ≤ l1) (hl1_le : l1 ≤ 2 * l2) (hl2 : 1 ≤ 2 * l2)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) :
    r2 * τ * l1 + r1 * τ * l1 + 3 * τ ^ 2 * q34 * l1 ^ 2 ≤
      C_K * τ ^ 2 * q34 * l2 ^ 2 * (1 + r1) * (1 + r2) := by
  have hlog_sq1 : l1 ≤ 4 * l2 ^ 2 := by nlinarith only [hl1_le, hl2]
  have hlog_sq2 : l1 ^ 2 ≤ 4 * l2 ^ 2 := by nlinarith only [hl1, hl1_le]
  have htau_q : τ ≤ τ ^ 2 * q34 := by nlinarith only [hτ, hq34]
  have hp1 : 1 ≤ (1 + r1) * (1 + r2) := by nlinarith only [hr1, hr2]
  have hpr1 : r1 ≤ (1 + r1) * (1 + r2) := by nlinarith only [hr1, hr2]
  have hpr2 : r2 ≤ (1 + r1) * (1 + r2) := by nlinarith only [hr1, hr2]
  have hτ_nn : 0 ≤ τ := by linarith
  have hq34_nn : 0 ≤ q34 := by linarith
  have hA : τ * l1 ≤ τ ^ 2 * q34 * (4 * l2 ^ 2) :=
    mul_le_mul htau_q hlog_sq1 hl1 (by positivity)
  have h1 : r2 * (τ * l1) ≤ ((1 + r1) * (1 + r2)) * (τ ^ 2 * q34 * (4 * l2 ^ 2)) :=
    mul_le_mul hpr2 hA (by positivity) (by positivity)
  have h2 : r1 * (τ * l1) ≤ ((1 + r1) * (1 + r2)) * (τ ^ 2 * q34 * (4 * l2 ^ 2)) :=
    mul_le_mul hpr1 hA (by positivity) (by positivity)
  have h3a : 3 * τ ^ 2 * q34 * l1 ^ 2 ≤ 3 * τ ^ 2 * q34 * (4 * l2 ^ 2) := by
    have hnn : 0 ≤ 3 * τ ^ 2 * q34 := by positivity
    nlinarith only [hnn, hlog_sq2]
  have h3b : 3 * τ ^ 2 * q34 * (4 * l2 ^ 2) ≤
      3 * τ ^ 2 * q34 * (4 * l2 ^ 2) * ((1 + r1) * (1 + r2)) := by
    have hnn : 0 ≤ 3 * τ ^ 2 * q34 * (4 * l2 ^ 2) := by positivity
    nlinarith only [hnn, hp1]
  rw [C_K]
  linarith

/-- **Lemma K (Modular Hyperbola Counting)**:
For `q ≥ 1`, `gcd(a, q) = 1`, and integer intervals `Icc A₁ B₁`, `Icc A₂ B₂` (`A₁ ≤ B₁`, `A₂ ≤ B₂`),
the number of `(k, l) ∈ Icc A₁ B₁ ×ˢ Icc A₂ B₂` with `k * l ≡ a (mod q)` is approximated by
`(φ(q) / q²) * L₁ * L₂` with error at most
`C_K * τ(q)² * q^{3/4} * (log (2q))² * (1 + L₁/q) * (1 + L₂/q)`. -/
theorem lemmaK_modular_hyperbola {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : Int.gcd a q = 1)
    (A₁ B₁ A₂ B₂ : ℤ) (h₁ : A₁ ≤ B₁) (h₂ : A₂ ≤ B₂) :
    let L₁ : ℝ := (B₁ : ℝ) - (A₁ : ℝ) + 1
    let L₂ : ℝ := (B₂ : ℝ) - (A₂ : ℝ) + 1
    |((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
      (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂| ≤
    C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
      (Real.log (2 * (q : ℝ))) ^ 2 * (1 + L₁ / (q : ℝ)) * (1 + L₂ / (q : ℝ)) := by
  intro L₁ L₂
  have : NeZero q := ⟨by omega⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL₁_nonneg : 0 ≤ L₁ := by
    have : (A₁ : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast h₁
    dsimp only [L₁]; linarith
  have hL₂_nonneg : 0 ≤ L₂ := by
    have : (A₂ : ℝ) ≤ (B₂ : ℝ) := by exact_mod_cast h₂
    dsimp only [L₂]; linarith
  have hcard₁ : ((Finset.Icc A₁ B₁).card : ℝ) = L₁ := by
    rw [Int.card_Icc]
    have hcast : (((B₁ + 1 - A₁).toNat : ℕ) : ℤ) = B₁ + 1 - A₁ := Int.toNat_of_nonneg (by omega)
    have hR : (((B₁ + 1 - A₁).toNat : ℕ) : ℝ) = ((B₁ + 1 - A₁ : ℤ) : ℝ) := by exact_mod_cast hcast
    rw [hR]; dsimp only [L₁]; push_cast; ring
  have hcard₂ : ((Finset.Icc A₂ B₂).card : ℝ) = L₂ := by
    rw [Int.card_Icc]
    have hcast : (((B₂ + 1 - A₂).toNat : ℕ) : ℤ) = B₂ + 1 - A₂ := Int.toNat_of_nonneg (by omega)
    have hR : (((B₂ + 1 - A₂).toNat : ℕ) : ℝ) = ((B₂ + 1 - A₂ : ℤ) : ℝ) := by exact_mod_cast hcast
    rw [hR]; dsimp only [L₂]; push_cast; ring
  let F₁ : ZMod q → ℂ := fun j => ∑ k ∈ Finset.Icc A₁ B₁, eZMod (j * (k : ZMod q))
  let F₂ : ZMod q → ℂ := fun j => ∑ l ∈ Finset.Icc A₂ B₂, eZMod (j * (l : ZMod q))
  have hF₁_zero : F₁ 0 = (L₁ : ℂ) := by
    dsimp only [F₁]
    simp only [zero_mul, eZMod_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard₁
  have hF₂_zero : F₂ 0 = (L₂ : ℂ) := by
    dsimp only [F₂]
    simp only [zero_mul, eZMod_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard₂
  let S := (Finset.univ : Finset (ZMod q)).filter (· ≠ 0)
  have hS_eq : (Finset.univ : Finset (ZMod q)).erase 0 = S := by
    ext j; simp [S]
  let T : ZMod q → ZMod q → ℂ := fun j₁ j₂ =>
    F₁ j₁ * F₂ j₂ * kloostermanSum q j₁.valMinAbs (j₂.valMinAbs * a)
  have hval0 : (0 : ZMod q).valMinAbs = 0 := by
    rw [ZMod.valMinAbs_def_pos]
    simp
  have hT00 : T 0 0 = (L₁ : ℂ) * (L₂ : ℂ) * (Nat.totient q : ℂ) := by
    dsimp only [T]
    rw [hF₁_zero, hF₂_zero, hval0, zero_mul, kloostermanSum_zero_zero]
  -- Split the double sum over `(j₁, j₂)` into `(0, 0)`, `E₁`, `E₂`, `E₃`.
  have hsplit_sum :
      (∑ j₁ : ZMod q, ∑ j₂ : ZMod q, T j₁ j₂) =
      T 0 0 + (∑ j₁ ∈ S, T j₁ 0) + (∑ j₂ ∈ S, T 0 j₂) + (∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂) := by
    have houter : ∀ g : ZMod q → ℂ, (∑ j : ZMod q, g j) = g 0 + ∑ j ∈ S, g j := by
      intro g
      rw [← hS_eq, Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : ZMod q))]
    rw [houter (fun j₁ => ∑ j₂ : ZMod q, T j₁ j₂), houter (fun j₂ => T 0 j₂)]
    have hinner : ∑ j₁ ∈ S, ∑ j₂ : ZMod q, T j₁ j₂ =
        (∑ j₁ ∈ S, T j₁ 0) + ∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂ := by
      simp_rw [houter (fun j₂ => T _ j₂)]
      rw [Finset.sum_add_distrib]
    rw [hinner]
    ring
  -- Express the error in ℂ and take norms.
  let err : ℝ :=
    ((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
      (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂
  have herr_C : (err : ℂ) =
      (1 / ((q : ℂ) ^ 2)) *
        ((∑ j₁ ∈ S, T j₁ 0) + (∑ j₂ ∈ S, T 0 j₂) + (∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂)) := by
    have hfour := modularHyperbola_fourier_identity (q := q) ha A₁ B₁ A₂ B₂
    change ((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
        (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℂ) =
      (1 / ((q : ℂ) ^ 2)) * ∑ j₁ : ZMod q, ∑ j₂ : ZMod q, T j₁ j₂ at hfour
    dsimp only [err]
    push_cast
    rw [hfour, hsplit_sum, hT00]
    ring
  have herr_abs : |err| ≤
      (1 / (q : ℝ) ^ 2) * (‖∑ j₁ ∈ S, T j₁ 0‖ + ‖∑ j₂ ∈ S, T 0 j₂‖ +
        ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖) := by
    have hnorm_eq : |err| = ‖(err : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, herr_C, norm_mul]
    have hqnorm : ‖(1 : ℂ) / ((q : ℂ) ^ 2)‖ = 1 / (q : ℝ) ^ 2 := by
      rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
    rw [hqnorm]
    gcongr
    calc
      ‖(∑ j₁ ∈ S, T j₁ 0) + (∑ j₂ ∈ S, T 0 j₂) + (∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂)‖
        ≤ ‖(∑ j₁ ∈ S, T j₁ 0) + (∑ j₂ ∈ S, T 0 j₂)‖ + ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖ := norm_add_le _ _
      _ ≤ ‖∑ j₁ ∈ S, T j₁ 0‖ + ‖∑ j₂ ∈ S, T 0 j₂‖ + ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖ := by
          gcongr; exact norm_add_le _ _
  -- Bound E₁: `(1 / q^2) * ‖∑_{j₁ ≠ 0} T j₁ 0‖ ≤ (L₂ / q) * τ(q) * (1 + log q)`.
  have hE1 : (1 / (q : ℝ) ^ 2) * ‖∑ j₁ ∈ S, T j₁ 0‖ ≤
      (L₂ / (q : ℝ)) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hsum1 : ‖∑ j₁ ∈ S, T j₁ 0‖ ≤
        L₂ * (q : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
      calc
        ‖∑ j₁ ∈ S, T j₁ 0‖ ≤ ∑ j₁ ∈ S, ‖T j₁ 0‖ := norm_sum_le _ _
        _ ≤ ∑ j₁ ∈ S, ((q : ℝ) / (2 * (j₁.valMinAbs.natAbs : ℝ))) * L₂ *
              (Nat.gcd j₁.valMinAbs.natAbs q : ℝ) := by
            refine Finset.sum_le_sum fun j₁ hj₁ => ?_
            have hj₁_ne : j₁ ≠ 0 := (Finset.mem_filter.mp hj₁).2
            dsimp only [T]
            rw [hF₂_zero, hval0, zero_mul, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hL₂_nonneg]
            have h1 := norm_sum_Icc_eZMod_le A₁ B₁ h₁ hj₁_ne
            have h2 := ramanujanSum_bound hq j₁.valMinAbs
            gcongr
        _ = L₂ * (q : ℝ) * ∑ j₁ ∈ S,
              (Nat.gcd j₁.valMinAbs.natAbs q : ℝ) / (2 * (j₁.valMinAbs.natAbs : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => by ring
        _ ≤ L₂ * (q : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
            gcongr
            exact sum_zmod_ne_zero_gcd_div_le
    calc
      (1 / (q : ℝ) ^ 2) * ‖∑ j₁ ∈ S, T j₁ 0‖
        ≤ (1 / (q : ℝ) ^ 2) * (L₂ * (q : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)))) := by
          gcongr
      _ = (L₂ / (q : ℝ)) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
          field_simp [hq_pos.ne']
  -- Bound E₂: `(1 / q^2) * ‖∑_{j₂ ≠ 0} T 0 j₂‖ ≤ (L₁ / q) * τ(q) * (1 + log q)`.
  have hcop_a : Nat.Coprime a.natAbs q := ha
  have hE2 : (1 / (q : ℝ) ^ 2) * ‖∑ j₂ ∈ S, T 0 j₂‖ ≤
      (L₁ / (q : ℝ)) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hsum2 : ‖∑ j₂ ∈ S, T 0 j₂‖ ≤
        L₁ * (q : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
      calc
        ‖∑ j₂ ∈ S, T 0 j₂‖ ≤ ∑ j₂ ∈ S, ‖T 0 j₂‖ := norm_sum_le _ _
        _ ≤ ∑ j₂ ∈ S, L₁ * ((q : ℝ) / (2 * (j₂.valMinAbs.natAbs : ℝ))) *
              (Nat.gcd j₂.valMinAbs.natAbs q : ℝ) := by
            refine Finset.sum_le_sum fun j₂ hj₂ => ?_
            have hj₂_ne : j₂ ≠ 0 := (Finset.mem_filter.mp hj₂).2
            dsimp only [T]
            rw [hF₁_zero, hval0, kloostermanSum_comm, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hL₁_nonneg]
            have h1 := norm_sum_Icc_eZMod_le A₂ B₂ h₂ hj₂_ne
            have h2 := ramanujanSum_bound hq (j₂.valMinAbs * a)
            have hgcd_a : Nat.gcd (j₂.valMinAbs * a).natAbs q = Nat.gcd j₂.valMinAbs.natAbs q := by
              rw [Int.natAbs_mul]
              exact Nat.Coprime.gcd_mul_right_cancel _ hcop_a
            rw [hgcd_a] at h2
            gcongr
        _ = L₁ * (q : ℝ) * ∑ j₂ ∈ S,
              (Nat.gcd j₂.valMinAbs.natAbs q : ℝ) / (2 * (j₂.valMinAbs.natAbs : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
        _ ≤ L₁ * (q : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ))) := by
            gcongr
            exact sum_zmod_ne_zero_gcd_div_le
    calc
      (1 / (q : ℝ) ^ 2) * ‖∑ j₂ ∈ S, T 0 j₂‖
        ≤ (1 / (q : ℝ) ^ 2) * (L₁ * (q : ℝ) * ((q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)))) := by
          gcongr
      _ = (L₁ / (q : ℝ)) * (q.divisors.card : ℝ) * (1 + Real.log (q : ℝ)) := by
          field_simp [hq_pos.ne']
  -- Bound E₃: `(1 / q^2) * ‖∑_{j₁ ≠ 0} ∑_{j₂ ≠ 0} T j₁ j₂‖ ≤ 3 * τ(q)^2 * q^(3/4) * (1 + log q)^2`.
  have hE3 : (1 / (q : ℝ) ^ 2) * ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖ ≤
      3 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (q : ℝ)) ^ 2 := by
    have hsum3 : ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖ ≤
        (q : ℝ) ^ 2 * ((q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ)) *
          (3 * (1 + Real.log (q : ℝ)) ^ 2) := by
      calc
        ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖
          ≤ ∑ j₁ ∈ S, ‖∑ j₂ ∈ S, T j₁ j₂‖ := norm_sum_le _ _
        _ ≤ ∑ j₁ ∈ S, ∑ j₂ ∈ S, ‖T j₁ j₂‖ := Finset.sum_le_sum fun j₁ _ => norm_sum_le _ _
        _ ≤ ∑ j₁ ∈ S, ∑ j₂ ∈ S,
              ((q : ℝ) / (2 * (j₁.valMinAbs.natAbs : ℝ))) *
              ((q : ℝ) / (2 * (j₂.valMinAbs.natAbs : ℝ))) *
              (((q.divisors.card : ℝ) ^ 2) * (q : ℝ) ^ (3 / 4 : ℝ) *
                (Nat.gcd (Nat.gcd j₁.valMinAbs.natAbs j₂.valMinAbs.natAbs) q : ℝ) ^ (1 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => ?_
            have hj₁_ne : j₁ ≠ 0 := (Finset.mem_filter.mp hj₁).2
            have hj₂_ne : j₂ ≠ 0 := (Finset.mem_filter.mp hj₂).2
            dsimp only [T]
            rw [norm_mul, norm_mul]
            have h1 := norm_sum_Icc_eZMod_le A₁ B₁ h₁ hj₁_ne
            have h2 := norm_sum_Icc_eZMod_le A₂ B₂ h₂ hj₂_ne
            have h3 := kloostermanSum_bound hq j₁.valMinAbs (j₂.valMinAbs * a)
            have hgcd_eq : Nat.gcd (Int.gcd j₁.valMinAbs (j₂.valMinAbs * a)) q =
                Nat.gcd (Nat.gcd j₁.valMinAbs.natAbs j₂.valMinAbs.natAbs) q := by
              change Nat.gcd (Nat.gcd j₁.valMinAbs.natAbs (j₂.valMinAbs * a).natAbs) q = _
              rw [Int.natAbs_mul, Nat.gcd_assoc, Nat.Coprime.gcd_mul_right_cancel _ hcop_a,
                ← Nat.gcd_assoc]
            rw [hgcd_eq] at h3
            gcongr
        _ = (q : ℝ) ^ 2 * ((q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ)) *
              ∑ j₁ ∈ S, ∑ j₂ ∈ S,
                (Nat.gcd (Nat.gcd j₁.valMinAbs.natAbs j₂.valMinAbs.natAbs) q : ℝ) ^ (1 / 4 : ℝ) /
                  (4 * (j₁.valMinAbs.natAbs : ℝ) * (j₂.valMinAbs.natAbs : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
        _ ≤ (q : ℝ) ^ 2 * ((q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ)) *
              (3 * (1 + Real.log (q : ℝ)) ^ 2) := by
            gcongr
            exact sum_zmod_ne_zero_pair_gcd_rpow_div_le
    calc
      (1 / (q : ℝ) ^ 2) * ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖
        ≤ (1 / (q : ℝ) ^ 2) * ((q : ℝ) ^ 2 * ((q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ)) *
            (3 * (1 + Real.log (q : ℝ)) ^ 2)) := by gcongr
      _ = 3 * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (q : ℝ)) ^ 2 := by
          field_simp [hq_pos.ne']
  -- Combine E₁, E₂, E₃ into the final `C_K = 20` bound.
  have hlog_ge : 1 ≤ 2 * Real.log (2 * (q : ℝ)) := by
    have hlog2q : Real.log 2 ≤ Real.log (2 * (q : ℝ)) :=
      Real.log_le_log two_pos (by linarith)
    linarith [one_le_two_mul_log_two]
  have hlog_ub : 1 + Real.log (q : ℝ) ≤ 2 * Real.log (2 * (q : ℝ)) :=
    one_add_log_le_two_mul_log_two_mul hq
  have hlog_nn : 0 ≤ 1 + Real.log (q : ℝ) := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge1
    linarith
  have htau_ge1 : (1 : ℝ) ≤ (q.divisors.card : ℝ) := by
    have : 1 ≤ q.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩⟩
    exact_mod_cast this
  have hq34_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hq_ge1 (by norm_num)
  have hL1_div_nn : 0 ≤ L₁ / (q : ℝ) := by positivity
  have hL2_div_nn : 0 ≤ L₂ / (q : ℝ) := by positivity
  have hcomb := lemmaK_combine_errors htau_ge1 hq34_ge1 hlog_nn hlog_ub hlog_ge hL1_div_nn hL2_div_nn
  change |err| ≤ _
  have hdistrib : (1 / (q : ℝ) ^ 2) * (‖∑ j₁ ∈ S, T j₁ 0‖ + ‖∑ j₂ ∈ S, T 0 j₂‖ +
      ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖) =
      (1 / (q : ℝ) ^ 2) * ‖∑ j₁ ∈ S, T j₁ 0‖ +
      (1 / (q : ℝ) ^ 2) * ‖∑ j₂ ∈ S, T 0 j₂‖ +
      (1 / (q : ℝ) ^ 2) * ‖∑ j₁ ∈ S, ∑ j₂ ∈ S, T j₁ j₂‖ := by ring
  linarith

/-- Existential form of Lemma K with explicit constant `C_K = 20`. -/
theorem lemmaK_modular_hyperbola_exists :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (a : ℤ), Int.gcd a q = 1 →
        ∀ (A₁ B₁ A₂ B₂ : ℤ), A₁ ≤ B₁ → A₂ ≤ B₂ →
          let L₁ : ℝ := (B₁ : ℝ) - (A₁ : ℝ) + 1
          let L₂ : ℝ := (B₂ : ℝ) - (A₂ : ℝ) + 1
          |((((Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂).filter
              (fun kl : ℤ × ℤ => (kl.1 : ZMod q) * (kl.2 : ZMod q) = (a : ZMod q))).card : ℕ) : ℝ) -
            (Nat.totient q : ℝ) / (q : ℝ) ^ 2 * L₁ * L₂| ≤
          C_K * (q.divisors.card : ℝ) ^ 2 * (q : ℝ) ^ (3 / 4 : ℝ) *
            (Real.log (2 * (q : ℝ))) ^ 2 * (1 + L₁ / (q : ℝ)) * (1 + L₂ / (q : ℝ)) :=
  ⟨C_K, C_K_pos, fun _ hq _ ha A₁ B₁ A₂ B₂ h₁ h₂ =>
    lemmaK_modular_hyperbola hq ha A₁ B₁ A₂ B₂ h₁ h₂⟩

end GoldbachE9

