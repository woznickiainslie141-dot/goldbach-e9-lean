import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card

/-!
# Spectral Hölder Interpolation, Polarization, Endpoint Bound, and Dyadic `D`-Collapse

This module formalizes Section 3.1 of the `1 + E_9` manuscript (`rev1` Lemma H, Lemma 4.3,
Gap G3 polarization, and Lemma 3.2(3) dyadic `D`-mass collapse & upper-envelope energy interface):

1. **Finite-Dimensional Self-Adjoint Spectral Hölder Inequality**:
   - `spectral_holder_selfAdjoint`: for self-adjoint `A : E →ₗ[ℂ] E` on a finite-dimensional
     complex inner product space `E`, `F : E`, and `1 ≤ R`,
     `‖inner ℂ F (A F)‖ ≤ ‖F‖ ^ (2 - 1 / (R : ℝ)) * ‖(A ^ R) F‖ ^ (1 / (R : ℝ))`.
   - `spectral_holder_selfAdjoint_weighted`: scalar-weighted version with `κ > 0`, matching
     the `κ_J`-weighted inner product `⟨f, g⟩_κ = κ * ⟨f, g⟩`.
2. **Hermitian Polarization Identity (Gap G3)**:
   - `polarization_hermitian`: exact 4-term polarization identity for any linear `A : E →ₗ[ℂ] E`,
     accounting for Mathlib's conjugate-linearity in the first argument.
   - `spectral_holder_bilinear_selfAdjoint` and `spectral_holder_bilinear_selfAdjoint_weighted`:
     bilinear off-diagonal bounds deduced by combining polarization with spectral Hölder.
3. **Endpoint Interpolation (Lemma 4.3)**:
   - `endpoint_norm_AR_le`: for `F = ∑ v ∈ V_fin, f v • u v` with `‖f v‖ ≤ M_sup` and symmetric
     support relation `R_pair` of maximum degree `≤ Deg`,
     `‖(A ^ R) F‖ ^ 2 ≤ M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, ‖(A ^ R) (u v)‖ ^ 2`.
4. **Unique Active Divisor from `z`-Roughness**:
   - `unique_active_divisor_of_rough`: if `c * m = c' * m'` with `c, c'` `z`-smooth and
     `m, m'` `z`-rough, then `c = c'` and `m = m'`.
5. **Dyadic `D`-Mass Collapse & Upper-Envelope Energy Interface (Lemma 3.2(3))**:
   - `dyadic_interval_hit_le_six` (and `Set.ncard` version `dyadic_interval_hit_ncard_le_six`):
     each `c` falls in at most `6` dyadic intervals `[(1/2) 2^j Y, 16 * 2^j Y]`.
   - `kappaJ_sum_unordered_le_one`: unordered `(J+1)`-per-window reciprocal sum normalized by
     `((J+1)!)^k / V^(J+1)` is `≤ 1`.
   - `sum_tilde_varpi_le_six`: summing `tildeVarpi` (`ϖ̃_D`) over all dyadic scales `D = 2^j`
     gives `≤ 6`.
   - `dyadic_holder_collapse` and `dyadic_holder_collapse_of_energy_le`: discrete Hölder collapse
     across dyadic scales using ONLY an energy upper envelope `0 ≤ E_αβ ≤ E_sharp` (allowing
     `E_αβ = 0`, with NO lower bound on `E_αβ`).
-/

open scoped Classical
open Finset

namespace GoldbachE9

/-! ### 1. Finite-Dimensional Self-Adjoint Spectral Hölder Inequality (Lemma H) -/

section SpectralHolder

/-- Iterated action of a self-adjoint operator `A` in its orthonormal eigenbasis. -/
lemma eigenvectorBasis_repr_pow_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (F : E) (i : Fin n) (m : ℕ) :
    (hA.eigenvectorBasis hn).repr ((A ^ m) F) i =
      ((hA.eigenvalues hn i : ℂ) ^ m) * (hA.eigenvectorBasis hn).repr F i := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, hA.eigenvectorBasis_apply_self_apply hn, ih,
      pow_succ', mul_assoc]
    rfl

/-- Finite-dimensional self-adjoint spectral Hölder inequality (`rev1` Lemma H):
for any self-adjoint `A : E →ₗ[ℂ] E`, vector `F : E`, and `1 ≤ R`,
`‖inner ℂ F (A F)‖ ≤ ‖F‖ ^ (2 - 1 / R) * ‖(A ^ R) F‖ ^ (1 / R)`. -/
theorem spectral_holder_selfAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (F : E) {R : ℕ} (hR : 1 ≤ R) :
    ‖inner ℂ F (A F)‖ ≤ ‖F‖ ^ (2 - 1 / (R : ℝ)) * ‖(A ^ R) F‖ ^ (1 / (R : ℝ)) := by
  let n : ℕ := Module.finrank ℂ E
  have hn : Module.finrank ℂ E = n := rfl
  let b := hA.eigenvectorBasis hn
  let lam := hA.eigenvalues hn
  let w : Fin n → ℝ := fun i => ‖b.repr F i‖ ^ 2
  let f : Fin n → ℝ := fun i => |lam i|
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i => sq_nonneg _
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i => abs_nonneg _
  -- Step 1: Bound `‖⟨F, A F⟩‖` by `∑ i, w i * f i`.
  have hinner_le : ‖inner ℂ F (A F)‖ ≤ ∑ i : Fin n, w i * f i := by
    rw [← b.sum_inner_mul_inner F (A F)]
    calc ‖∑ i : Fin n, inner ℂ F (b i) * inner ℂ (b i) (A F)‖
        ≤ ∑ i : Fin n, ‖inner ℂ F (b i) * inner ℂ (b i) (A F)‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, w i * f i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_inner_symm, ← b.repr_apply_apply F i, ← b.repr_apply_apply (A F) i,
            hA.eigenvectorBasis_apply_self_apply hn, norm_mul, RCLike.norm_ofReal]
          dsimp only [w, f]
          ring
  -- Step 2: Parseval identity `∑ i, w i = ‖F‖ ^ 2`.
  have hnorm_F_sq : ∑ i : Fin n, w i = ‖F‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right F
    simpa only [w, b.repr_apply_apply] using h
  -- Step 3: Spectral power norm identity `∑ i, w i * f i ^ (2 * R) = ‖(A ^ R) F‖ ^ 2`.
  have hnorm_AR_sq : ∑ i : Fin n, w i * f i ^ (2 * (R : ℝ)) = ‖(A ^ R) F‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right ((A ^ R) F)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← b.repr_apply_apply ((A ^ R) F) i, eigenvectorBasis_repr_pow_apply hA hn F i R,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul]
    have hexp : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    dsimp only [w, f]
    rw [mul_comm R 2]
    ring
  -- Step 4: Apply weighted discrete Hölder inequality with `p = 2 * R ≥ 1`.
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hp : (1 : ℝ) ≤ 2 * (R : ℝ) := by linarith
  have hholder := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.univ : Finset (Fin n)) hp w f
    hw_nonneg hf_nonneg
  rw [hnorm_F_sq, hnorm_AR_sq] at hholder
  -- Step 5: Simplify `(‖·‖ ^ 2) ^ exponent = ‖·‖ ^ (2 * exponent)`.
  have hpow1 : (‖F‖ ^ 2) ^ (1 - (2 * (R : ℝ))⁻¹) = ‖F‖ ^ (2 - 1 / (R : ℝ)) := by
    rw [← Real.rpow_natCast ‖F‖ 2, ← Real.rpow_mul (norm_nonneg F)]
    congr 1
    push_cast
    field_simp [hR_pos.ne']
  have hpow2 : (‖(A ^ R) F‖ ^ 2) ^ (2 * (R : ℝ))⁻¹ = ‖(A ^ R) F‖ ^ (1 / (R : ℝ)) := by
    rw [← Real.rpow_natCast ‖(A ^ R) F‖ 2, ← Real.rpow_mul (norm_nonneg ((A ^ R) F))]
    congr 1
    push_cast
    field_simp [hR_pos.ne']
  rw [hpow1, hpow2] at hholder
  exact le_trans hinner_le hholder

/-- Scalar-weighted self-adjoint spectral Hölder inequality for `⟨f, g⟩_κ = κ * ⟨f, g⟩` (`κ > 0`). -/
theorem spectral_holder_selfAdjoint_weighted
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (F : E) {R : ℕ} (hR : 1 ≤ R)
    {κ : ℝ} (hκ : 0 < κ) :
    ‖(κ : ℂ) * inner ℂ F (A F)‖ ≤
      (Real.sqrt κ * ‖F‖) ^ (2 - 1 / (R : ℝ)) *
        (Real.sqrt κ * ‖(A ^ R) F‖) ^ (1 / (R : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsqrt_nonneg : 0 ≤ Real.sqrt κ := le_of_lt hsqrt_pos
  have hκ_split :
      κ = (Real.sqrt κ) ^ (2 - 1 / (R : ℝ)) * (Real.sqrt κ) ^ (1 / (R : ℝ)) := by
    rw [← Real.rpow_add hsqrt_pos]
    have hexp : (2 - 1 / (R : ℝ)) + 1 / (R : ℝ) = ((2 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, Real.sq_sqrt (le_of_lt hκ)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
  calc κ * ‖inner ℂ F (A F)‖
      ≤ κ * (‖F‖ ^ (2 - 1 / (R : ℝ)) * ‖(A ^ R) F‖ ^ (1 / (R : ℝ))) :=
        mul_le_mul_of_nonneg_left (spectral_holder_selfAdjoint hA F hR) (le_of_lt hκ)
    _ = ((Real.sqrt κ) ^ (2 - 1 / (R : ℝ)) * ‖F‖ ^ (2 - 1 / (R : ℝ))) *
        ((Real.sqrt κ) ^ (1 / (R : ℝ)) * ‖(A ^ R) F‖ ^ (1 / (R : ℝ))) := by
        conv_lhs => rw [hκ_split]
        ring
    _ = (Real.sqrt κ * ‖F‖) ^ (2 - 1 / (R : ℝ)) *
        (Real.sqrt κ * ‖(A ^ R) F‖) ^ (1 / (R : ℝ)) := by
        rw [Real.mul_rpow hsqrt_nonneg (norm_nonneg F),
            Real.mul_rpow hsqrt_nonneg (norm_nonneg ((A ^ R) F))]

/-- Explicit specialization of `spectral_holder_selfAdjoint_weighted` to `EuclideanSpace ℂ S`
over any finite state space `S`. -/
theorem spectral_holder_euclideanSpace_weighted
    {S : Type*} [Fintype S] [DecidableEq S]
    {A : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S} (hA : A.IsSymmetric)
    (F : EuclideanSpace ℂ S) {R : ℕ} (hR : 1 ≤ R)
    {κ : ℝ} (hκ : 0 < κ) :
    ‖(κ : ℂ) * inner ℂ F (A F)‖ ≤
      (Real.sqrt κ * ‖F‖) ^ (2 - 1 / (R : ℝ)) *
        (Real.sqrt κ * ‖(A ^ R) F‖) ^ (1 / (R : ℝ)) :=
  spectral_holder_selfAdjoint_weighted hA F hR hκ

end SpectralHolder

/-! ### 2. Polarization Identity (Gap G3) -/

section Polarization

/-- Complex sesquilinear polarization identity for any linear map `A : E →ₗ[ℂ] E`.
Because Mathlib's `inner ℂ x y` is conjugate-linear in `x` and linear in `y`,
the coefficient of `inner ℂ (F₁ + I^j • F₂) (A (F₁ + I^j • F₂))` is `(-I)^j`. -/
theorem polarization_hermitian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ[ℂ] E) (F₁ F₂ : E) :
    inner ℂ F₁ (A F₂) =
      (1 / 4 : ℂ) * ∑ j : Fin 4,
        (-Complex.I) ^ (j : ℕ) *
          inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂) (A (F₁ + Complex.I ^ (j : ℕ) • F₂)) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hmI2 : (-Complex.I) ^ 2 = -1 := by
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := hI2
  have hmI3 : (-Complex.I) ^ 3 = Complex.I := by
    calc (-Complex.I) ^ 3 = (-Complex.I) ^ 2 * (-Complex.I) := by ring
      _ = Complex.I := by rw [hmI2]; ring
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, hv3,
    pow_zero, pow_one, hI2, hI3, hmI2, hmI3, map_add, map_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    one_mul, neg_one_mul, map_neg, map_one, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Off-diagonal spectral Hölder bound via polarization (Gap G3). -/
theorem spectral_holder_bilinear_selfAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (F₁ F₂ : E) {R : ℕ} (hR : 1 ≤ R) :
    ‖inner ℂ F₁ (A F₂)‖ ≤
      (1 / 4 : ℝ) * ∑ j : Fin 4,
        ‖F₁ + Complex.I ^ (j : ℕ) • F₂‖ ^ (2 - 1 / (R : ℝ)) *
          ‖(A ^ R) (F₁ + Complex.I ^ (j : ℕ) • F₂)‖ ^ (1 / (R : ℝ)) := by
  rw [polarization_hermitian A F₁ F₂, norm_mul]
  have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  rw [hq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ‖∑ j : Fin 4, (-Complex.I) ^ (j : ℕ) *
          inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂) (A (F₁ + Complex.I ^ (j : ℕ) • F₂))‖
      ≤ ∑ j : Fin 4, ‖(-Complex.I) ^ (j : ℕ) *
          inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂) (A (F₁ + Complex.I ^ (j : ℕ) • F₂))‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin 4,
          ‖inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂) (A (F₁ + Complex.I ^ (j : ℕ) • F₂))‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    _ ≤ ∑ j : Fin 4,
          ‖F₁ + Complex.I ^ (j : ℕ) • F₂‖ ^ (2 - 1 / (R : ℝ)) *
            ‖(A ^ R) (F₁ + Complex.I ^ (j : ℕ) • F₂)‖ ^ (1 / (R : ℝ)) :=
        Finset.sum_le_sum fun j _ => spectral_holder_selfAdjoint hA _ hR

/-- Weighted off-diagonal spectral Hölder bound via polarization for `κ > 0`. -/
theorem spectral_holder_bilinear_selfAdjoint_weighted
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) (F₁ F₂ : E) {R : ℕ} (hR : 1 ≤ R)
    {κ : ℝ} (hκ : 0 < κ) :
    ‖(κ : ℂ) * inner ℂ F₁ (A F₂)‖ ≤
      (1 / 4 : ℝ) * ∑ j : Fin 4,
        (Real.sqrt κ * ‖F₁ + Complex.I ^ (j : ℕ) • F₂‖) ^ (2 - 1 / (R : ℝ)) *
          (Real.sqrt κ * ‖(A ^ R) (F₁ + Complex.I ^ (j : ℕ) • F₂)‖) ^ (1 / (R : ℝ)) := by
  rw [polarization_hermitian A F₁ F₂]
  have hrew : (κ : ℂ) * ((1 / 4 : ℂ) * ∑ j : Fin 4,
      (-Complex.I) ^ (j : ℕ) *
        inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂) (A (F₁ + Complex.I ^ (j : ℕ) • F₂))) =
      (1 / 4 : ℂ) * ∑ j : Fin 4,
        (-Complex.I) ^ (j : ℕ) *
          ((κ : ℂ) * inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂)
            (A (F₁ + Complex.I ^ (j : ℕ) • F₂))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrew, norm_mul]
  have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  rw [hq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ‖∑ j : Fin 4, (-Complex.I) ^ (j : ℕ) *
          ((κ : ℂ) * inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂)
            (A (F₁ + Complex.I ^ (j : ℕ) • F₂)))‖
      ≤ ∑ j : Fin 4, ‖(-Complex.I) ^ (j : ℕ) *
          ((κ : ℂ) * inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂)
            (A (F₁ + Complex.I ^ (j : ℕ) • F₂)))‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin 4,
          ‖(κ : ℂ) * inner ℂ (F₁ + Complex.I ^ (j : ℕ) • F₂)
            (A (F₁ + Complex.I ^ (j : ℕ) • F₂))‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
    _ ≤ ∑ j : Fin 4,
          (Real.sqrt κ * ‖F₁ + Complex.I ^ (j : ℕ) • F₂‖) ^ (2 - 1 / (R : ℝ)) *
            (Real.sqrt κ * ‖(A ^ R) (F₁ + Complex.I ^ (j : ℕ) • F₂)‖) ^ (1 / (R : ℝ)) :=
        Finset.sum_le_sum fun j _ => spectral_holder_selfAdjoint_weighted hA _ hR hκ

end Polarization

/-! ### 3. Endpoint Interpolation (Lemma 4.3) -/

section EndpointInterpolation

/-- General Hilbert-space Schur/Cauchy-Schwarz bound for a linear combination whose Gram matrix
is supported on a symmetric relation of maximum degree `≤ Deg`. -/
lemma norm_sum_smul_sq_le_of_support
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V_fin : Finset ι) (f : ι → ℂ) (g : ι → E)
    (M_sup : ℝ) (hf : ∀ v ∈ V_fin, ‖f v‖ ≤ M_sup)
    (R_pair : ι → ι → Prop) [DecidableRel R_pair]
    (hR_symm : ∀ v ∈ V_fin, ∀ v' ∈ V_fin, R_pair v v' → R_pair v' v)
    (hR_supp : ∀ v ∈ V_fin, ∀ v' ∈ V_fin, inner ℂ (g v) (g v') ≠ 0 → R_pair v v')
    (Deg : ℕ) (hDeg : ∀ v ∈ V_fin, (V_fin.filter (R_pair v)).card ≤ Deg) :
    ‖∑ v ∈ V_fin, f v • g v‖ ^ 2 ≤ M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2 := by
  let x : E := ∑ v ∈ V_fin, f v • g v
  have hx_sq : ‖x‖ ^ 2 = ‖inner ℂ x x‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hexpand :
      inner ℂ x x = ∑ v ∈ V_fin, ∑ v' ∈ V_fin, inner ℂ (f v • g v) (f v' • g v') := by
    dsimp only [x]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun v _ => inner_sum _ _ _
  have hstep1 :
      ‖x‖ ^ 2 ≤ ∑ v ∈ V_fin, ∑ v' ∈ V_fin, ‖inner ℂ (f v • g v) (f v' • g v')‖ := by
    rw [hx_sq, hexpand]
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun v _ => norm_sum_le _ _)
  have hterm : ∀ v ∈ V_fin, ∀ v' ∈ V_fin,
      ‖inner ℂ (f v • g v) (f v' • g v')‖ ≤
        if R_pair v v' then M_sup ^ 2 * ((‖g v‖ ^ 2 + ‖g v'‖ ^ 2) / 2) else 0 := by
    intro v hv v' hv'
    split_ifs with hrel
    · rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
      have hfv : 0 ≤ ‖f v‖ := norm_nonneg _
      have hfv' : 0 ≤ ‖f v'‖ := norm_nonneg _
      have hM : 0 ≤ M_sup := le_trans hfv (hf v hv)
      have hprod_f : ‖f v‖ * ‖f v'‖ ≤ M_sup ^ 2 := by
        rw [sq]
        exact mul_le_mul (hf v hv) (hf v' hv') hfv' hM
      have hcs : ‖inner ℂ (g v) (g v')‖ ≤ (‖g v‖ ^ 2 + ‖g v'‖ ^ 2) / 2 := by
        have h1 : ‖inner ℂ (g v) (g v')‖ ≤ ‖g v‖ * ‖g v'‖ := norm_inner_le_norm (g v) (g v')
        have h2 : ‖g v‖ * ‖g v'‖ ≤ (‖g v‖ ^ 2 + ‖g v'‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖g v‖ - ‖g v'‖)]
        exact le_trans h1 h2
      calc ‖f v‖ * (‖f v'‖ * ‖inner ℂ (g v) (g v')‖)
          = (‖f v‖ * ‖f v'‖) * ‖inner ℂ (g v) (g v')‖ := by ring
        _ ≤ M_sup ^ 2 * ((‖g v‖ ^ 2 + ‖g v'‖ ^ 2) / 2) :=
            mul_le_mul hprod_f hcs (norm_nonneg _) (sq_nonneg M_sup)
    · have hzero : inner ℂ (g v) (g v') = 0 := by
        by_contra hne
        exact hrel (hR_supp v hv v' hv' hne)
      simp [inner_smul_left, inner_smul_right, hzero]
  have hstep2 :
      ∑ v ∈ V_fin, ∑ v' ∈ V_fin, ‖inner ℂ (f v • g v) (f v' • g v')‖ ≤
        (M_sup ^ 2 / 2) *
          ((∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v‖ ^ 2 else 0) +
           (∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v'‖ ^ 2 else 0)) := by
    calc ∑ v ∈ V_fin, ∑ v' ∈ V_fin, ‖inner ℂ (f v • g v) (f v' • g v')‖
        ≤ ∑ v ∈ V_fin, ∑ v' ∈ V_fin,
            if R_pair v v' then M_sup ^ 2 * ((‖g v‖ ^ 2 + ‖g v'‖ ^ 2) / 2) else 0 :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun v' hv' => hterm v hv v' hv'
      _ = (M_sup ^ 2 / 2) *
            ((∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v‖ ^ 2 else 0) +
             (∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v'‖ ^ 2 else 0)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v' _ => ?_
          split_ifs <;> ring
  have hrow :
      (∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v‖ ^ 2 else 0) ≤
        (Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((V_fin.filter (R_pair v)).card : ℝ) ≤ (Deg : ℝ) := by
      exact_mod_cast hDeg v hv
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hcol :
      (∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v'‖ ^ 2 else 0) ≤
        (Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hsym :
        (∑ v' ∈ V_fin, ∑ v ∈ V_fin, if R_pair v v' then ‖g v'‖ ^ 2 else 0) =
          ∑ v' ∈ V_fin, ∑ v ∈ V_fin, if R_pair v' v then ‖g v'‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun v' hv' => Finset.sum_congr rfl fun v hv => ?_
      have hiff : R_pair v v' ↔ R_pair v' v :=
        ⟨hR_symm v hv v' hv', hR_symm v' hv' v hv⟩
      simp only [hiff]
    rw [hsym]
    exact hrow
  have hcomb :
      (M_sup ^ 2 / 2) *
        ((∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v‖ ^ 2 else 0) +
         (∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v'‖ ^ 2 else 0)) ≤
        M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2 := by
    have hM2 : 0 ≤ M_sup ^ 2 / 2 := by positivity
    calc (M_sup ^ 2 / 2) *
          ((∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v‖ ^ 2 else 0) +
           (∑ v ∈ V_fin, ∑ v' ∈ V_fin, if R_pair v v' then ‖g v'‖ ^ 2 else 0))
        ≤ (M_sup ^ 2 / 2) *
          ((Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2 + (Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hrow hcol) hM2
      _ = M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, ‖g v‖ ^ 2 := by ring
  exact le_trans hstep1 (le_trans hstep2 hcomb)

/-- Endpoint interpolation bound (`rev1` Lemma 4.3):
if `F = ∑ v ∈ V_fin, f v • u v` with `‖f v‖ ≤ M_sup` and the support of
`⟨A^R (u v), A^R (u v')⟩` is contained in a symmetric relation `R_pair` of degree `≤ Deg`, then
`‖(A ^ R) F‖ ^ 2 ≤ M_sup ^ 2 * Deg * ∑ v ∈ V_fin, ‖(A ^ R) (u v)‖ ^ 2`. -/
theorem endpoint_norm_AR_le
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (V_fin : Finset ι) (f : ι → ℂ) (u : ι → E) (A : E →ₗ[ℂ] E) (R : ℕ)
    (F : E) (hF : F = ∑ v ∈ V_fin, f v • u v)
    (M_sup : ℝ) (hf : ∀ v ∈ V_fin, ‖f v‖ ≤ M_sup)
    (R_pair : ι → ι → Prop) [DecidableRel R_pair]
    (hR_symm : ∀ v ∈ V_fin, ∀ v' ∈ V_fin, R_pair v v' → R_pair v' v)
    (hR_supp : ∀ v ∈ V_fin, ∀ v' ∈ V_fin,
      inner ℂ ((A ^ R) (u v)) ((A ^ R) (u v')) ≠ 0 → R_pair v v')
    (Deg : ℕ) (hDeg : ∀ v ∈ V_fin, (V_fin.filter (R_pair v)).card ≤ Deg) :
    ‖(A ^ R) F‖ ^ 2 ≤ M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, ‖(A ^ R) (u v)‖ ^ 2 := by
  rw [hF, map_sum]
  simp_rw [map_smul]
  exact norm_sum_smul_sq_le_of_support V_fin f (fun v => (A ^ R) (u v)) M_sup hf
    R_pair hR_symm hR_supp Deg hDeg

end EndpointInterpolation

/-! ### 4. Unique Active Divisor from `z`-Roughness -/

section UniqueActiveDivisor

/-- Any `z`-smooth positive integer is coprime to any `z`-rough positive integer. -/
private lemma smooth_coprime_rough {z s r : ℕ}
    (hs : 0 < s ∧ ∀ p : ℕ, p.Prime → p ∣ s → p ≤ z)
    (hr : 0 < r ∧ ∀ p : ℕ, p.Prime → p ∣ r → z < p) :
    Nat.Coprime s r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd s r).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd : p ∣ Nat.gcd s r := Nat.minFac_dvd _
  have h1 := hs.2 p hp (dvd_trans hdvd (Nat.gcd_dvd_left s r))
  have h2 := hr.2 p hp (dvd_trans hdvd (Nat.gcd_dvd_right s r))
  omega

/-- Uniqueness of the active divisor `c(v)` from `z`-roughness:
if `c * m = c' * m'` where `c, c'` are `z`-smooth (`0 < c`, every prime factor `≤ z`) and
`m, m'` are `z`-rough (`0 < m`, every prime factor `> z`), then `c = c'` and `m = m'`.
Note: the smooth/rough hypotheses are definitionally equal to `isSmooth z c` and `isRough z m`
in `GoldbachE9.Reduction.Vaughan`. -/
theorem unique_active_divisor_of_rough {z c c' m m' : ℕ}
    (hc : 0 < c ∧ ∀ p : ℕ, p.Prime → p ∣ c → p ≤ z)
    (hc' : 0 < c' ∧ ∀ p : ℕ, p.Prime → p ∣ c' → p ≤ z)
    (hm : 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)
    (hm' : 0 < m' ∧ ∀ p : ℕ, p.Prime → p ∣ m' → z < p)
    (heq : c * m = c' * m') :
    c = c' ∧ m = m' := by
  have hcop1 : Nat.Coprime c m' := smooth_coprime_rough hc hm'
  have hcop2 : Nat.Coprime c' m := smooth_coprime_rough hc' hm
  have hc_dvd : c ∣ c' := hcop1.dvd_of_dvd_mul_right ⟨m, heq.symm⟩
  have hc'_dvd : c' ∣ c := hcop2.dvd_of_dvd_mul_right ⟨m', heq⟩
  have hcc' : c = c' := Nat.dvd_antisymm hc_dvd hc'_dvd
  subst hcc'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hc.1 heq⟩

end UniqueActiveDivisor

/-! ### 5. Dyadic `D`-Mass Collapse & Upper-Envelope Energy Interface (Lemma 3.2(3)) -/

section DyadicCollapse

/-- If `j₁` and `j₂` both satisfy `(1/2) 2^j Y ≤ c ≤ 16 * 2^j Y` with `Y > 0`,
then `j₂ ≤ j₁ + 5` (since the ratio of endpoints is `32 = 2^5`). -/
lemma dyadic_interval_diff_le_five {c Y : ℝ} (hY : 0 < Y) {j₁ j₂ : ℤ}
    (h₁ : (1 / 2 : ℝ) * (2 : ℝ) ^ j₁ * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j₁ * Y)
    (h₂ : (1 / 2 : ℝ) * (2 : ℝ) ^ j₂ * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j₂ * Y) :
    j₂ ≤ j₁ + 5 := by
  have hle : (1 / 2 : ℝ) * (2 : ℝ) ^ j₂ * Y ≤ 16 * (2 : ℝ) ^ j₁ * Y :=
    le_trans h₂.1 h₁.2
  have hpow : (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ (j₁ + 5) := by
    have hmul : (2 : ℝ) ^ j₂ ≤ 32 * (2 : ℝ) ^ j₁ := by nlinarith
    have h32 : (32 : ℝ) * (2 : ℝ) ^ j₁ = (2 : ℝ) ^ (j₁ + 5) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    linarith
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow

/-- For any finite set of integer exponents `J_scales` and `Y > 0`, at most `6` dyadic scales
`D = 2^j` (`j ∈ J_scales`) satisfy `(1/2) D Y ≤ c ≤ 16 D Y`. -/
theorem dyadic_interval_hit_le_six (J_scales : Finset ℤ) {c Y : ℝ} (hY : 0 < Y) :
    (J_scales.filter (fun j : ℤ =>
      (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y)).card ≤ 6 := by
  let T := J_scales.filter (fun j : ℤ =>
    (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y)
  change T.card ≤ 6
  by_cases hne : T.Nonempty
  · let j₀ := T.min' hne
    have hj₀ : j₀ ∈ T := Finset.min'_mem T hne
    have hsub : T ⊆ Finset.Icc j₀ (j₀ + 5) := by
      intro j hj
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le T j hj, ?_⟩
      exact dyadic_interval_diff_le_five hY (Finset.mem_filter.mp hj₀).2 (Finset.mem_filter.mp hj).2
    calc T.card ≤ (Finset.Icc j₀ (j₀ + 5)).card := Finset.card_le_card hsub
      _ = 6 := by rw [Int.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- The set of all integers `j : ℤ` with `(1/2) 2^j Y ≤ c ≤ 16 * 2^j Y` is finite. -/
theorem dyadic_interval_hit_finite {c Y : ℝ} (hY : 0 < Y) :
    {j : ℤ | (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y}.Finite := by
  let S : Set ℤ := {j : ℤ | (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y}
  change S.Finite
  by_cases hne : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    refine (Finset.Icc (j₀ - 5) (j₀ + 5)).finite_toSet.subset fun j hj => ?_
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have h1 : j ≤ j₀ + 5 := dyadic_interval_diff_le_five hY hj₀ hj
    have h2 : j₀ ≤ j + 5 := dyadic_interval_diff_le_five hY hj hj₀
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Unbounded `Set.ncard` form: the number of integers `j : ℤ` satisfying
`(1/2) 2^j Y ≤ c ≤ 16 * 2^j Y` is at most `6`. -/
theorem dyadic_interval_hit_ncard_le_six {c Y : ℝ} (hY : 0 < Y) :
    {j : ℤ | (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y}.ncard ≤ 6 := by
  have hfin := dyadic_interval_hit_finite (c := c) hY
  have hcoe : (hfin.toFinset : Set ℤ) =
      {j : ℤ | (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y} :=
    hfin.coe_toFinset
  have hfilt : hfin.toFinset.filter (fun j : ℤ =>
      (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ c ∧ c ≤ 16 * (2 : ℝ) ^ j * Y) = hfin.toFinset := by
    ext j
    simp [Set.Finite.mem_toFinset]
  rw [← hcoe, Set.ncard_coe_finset, ← hfilt]
  exact dyadic_interval_hit_le_six hfin.toFinset hY

/-- One-coordinate elementary symmetric polynomial bound:
for any finite set `Q`, nonnegative weight `f` on `Q`, and `m : ℕ`,
`m! * ∑_{s ⊆ Q, |s| = m} ∏_{a ∈ s} f a ≤ (∑_{a ∈ Q} f a) ^ m`. -/
lemma factorial_mul_sum_powersetCard_le_pow {α : Type*} [DecidableEq α]
    (Q : Finset α) (f : α → ℝ) (hf : ∀ a ∈ Q, 0 ≤ f a) (m : ℕ) :
    (m.factorial : ℝ) * ∑ s ∈ Q.powersetCard m, (∏ a ∈ s, f a) ≤ (∑ a ∈ Q, f a) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsum_nonneg : 0 ≤ ∑ a ∈ Q, f a := Finset.sum_nonneg hf
    -- Double-count pairs `(s, a)` with `s ∈ Q.powersetCard (m+1), a ∈ s`
    -- against `(a, t)` with `a ∈ Q, t ∈ (Q.erase a).powersetCard m`.
    have hstep :
        ((m + 1 : ℕ) : ℝ) * ∑ s ∈ Q.powersetCard (m + 1), (∏ a ∈ s, f a) =
          ∑ a ∈ Q, f a * ∑ t ∈ (Q.erase a).powersetCard m, (∏ b ∈ t, f b) := by
      have hLHS :
          ((m + 1 : ℕ) : ℝ) * ∑ s ∈ Q.powersetCard (m + 1), (∏ a ∈ s, f a) =
            ∑ s ∈ Q.powersetCard (m + 1), ∑ a ∈ s, f a * ∏ b ∈ s.erase a, f b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hcard : s.card = m + 1 := (Finset.mem_powersetCard.mp hs).2
        calc ((m + 1 : ℕ) : ℝ) * ∏ a ∈ s, f a
            = (s.card : ℝ) * ∏ a ∈ s, f a := by rw [hcard]
          _ = ∑ _a ∈ s, ∏ b ∈ s, f b := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ a ∈ s, f a * ∏ b ∈ s.erase a, f b :=
              Finset.sum_congr rfl fun a ha => (Finset.mul_prod_erase s f ha).symm
      rw [hLHS]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun x => ⟨x.2, x.1.erase x.2⟩)
        (fun y => ⟨insert y.1 y.2, y.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨s, a⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
        rcases hx with ⟨⟨hsQ, hscard⟩, has⟩
        refine ⟨hsQ has, ?_, ?_⟩
        · intro b hb
          rw [Finset.mem_erase] at hb ⊢
          exact ⟨hb.1, hsQ hb.2⟩
        · rw [Finset.card_erase_of_mem has, hscard]
          omega
      · rintro ⟨a, t⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy ⊢
        rcases hy with ⟨haQ, htQ, htcard⟩
        have hat : a ∉ t := fun h => (Finset.mem_erase.mp (htQ h)).1 rfl
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self a t⟩
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hbt
          · exact haQ
          · exact (Finset.mem_erase.mp (htQ hbt)).2
        · rw [Finset.card_insert_of_notMem hat, htcard]
      · rintro ⟨s, a⟩ hx
        simp only [Finset.mem_sigma] at hx
        exact Sigma.ext (Finset.insert_erase hx.2) (by simp)
      · rintro ⟨a, t⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
        have hat : a ∉ t := fun h => (Finset.mem_erase.mp (hy.2.1 h)).1 rfl
        exact Sigma.ext rfl (by simp [Finset.erase_insert hat])
      · rintro ⟨s, a⟩ _
        rfl
    have hle_step :
        ((m + 1 : ℕ) : ℝ) * ∑ s ∈ Q.powersetCard (m + 1), (∏ a ∈ s, f a) ≤
          (∑ a ∈ Q, f a) * ∑ t ∈ Q.powersetCard m, (∏ b ∈ t, f b) := by
      rw [hstep, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf a ha)
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.erase_subset a Q)) ?_
      intro t ht _
      exact Finset.prod_nonneg fun b hb => hf b ((Finset.mem_powersetCard.mp ht).1 hb)
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    calc (((m + 1).factorial : ℕ) : ℝ) * ∑ s ∈ Q.powersetCard (m + 1), (∏ a ∈ s, f a)
        = (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) *
            ∑ s ∈ Q.powersetCard (m + 1), (∏ a ∈ s, f a)) := by rw [hfac, mul_assoc]
      _ ≤ (m.factorial : ℝ) *
            ((∑ a ∈ Q, f a) * ∑ t ∈ Q.powersetCard m, (∏ b ∈ t, f b)) :=
          mul_le_mul_of_nonneg_left hle_step (Nat.cast_nonneg _)
      _ = (∑ a ∈ Q, f a) *
            ((m.factorial : ℝ) * ∑ t ∈ Q.powersetCard m, (∏ b ∈ t, f b)) := by ring
      _ ≤ (∑ a ∈ Q, f a) * (∑ a ∈ Q, f a) ^ m :=
          mul_le_mul_of_nonneg_left ih hsum_nonneg
      _ = (∑ a ∈ Q, f a) ^ (m + 1) := by rw [pow_succ']

/-- Unordered `(J+1)`-per-window reciprocal sum bound:
for `V = ∏ i, ∑ p ∈ P i, 1 / p > 0`,
`(((J + 1)!)^k / V^(J + 1)) * ∑_{c ∈ ∏_i P_i^{(J+1)}} 1 / (∏_i ∏_{p ∈ c_i} p) ≤ 1`. -/
theorem kappaJ_sum_unordered_le_one (k J : ℕ) (P : Fin k → Finset ℕ)
    (hV : 0 < ∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) :
    (((J + 1).factorial : ℝ) ^ k /
      (∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (J + 1)) *
      ∑ c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J + 1)),
        (1 / (∏ i : Fin k, ∏ p ∈ c i, (p : ℝ))) ≤ 1 := by
  let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  have hVi_nonneg : ∀ i : Fin k, 0 ≤ V_i i := fun i =>
    Finset.sum_nonneg fun p _ => by positivity
  have hVi_pos : ∀ i : Fin k, 0 < V_i i := by
    intro i
    by_contra hle
    have hzero : V_i i = 0 := le_antisymm (not_lt.mp hle) (hVi_nonneg i)
    have hprod_zero : ∏ j : Fin k, V_i j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    exact hV.ne' hprod_zero
  -- Factor the sum over `Fintype.piFinset` across `i : Fin k`.
  have hsum_factor :
      ∑ c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J + 1)),
          (1 / (∏ i : Fin k, ∏ p ∈ c i, (p : ℝ))) =
        ∏ i : Fin k, ∑ s ∈ (P i).powersetCard (J + 1), (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [one_div, Finset.prod_inv_distrib]
  -- Factor the prefactor `((J+1)!)^k / V^(J+1)` across `i : Fin k`.
  have hpref_factor :
      (((J + 1).factorial : ℝ) ^ k / (∏ i : Fin k, V_i i) ^ (J + 1)) =
        ∏ i : Fin k, (((J + 1).factorial : ℝ) / (V_i i) ^ (J + 1)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
  rw [hsum_factor]
  change ((((J + 1).factorial : ℝ) ^ k / (∏ i : Fin k, V_i i) ^ (J + 1)) *
      ∏ i : Fin k, ∑ s ∈ (P i).powersetCard (J + 1), (∏ p ∈ s, (1 : ℝ) / (p : ℝ))) ≤ 1
  rw [hpref_factor, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
  · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hVi_nonneg i) _)) ?_
    exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun p _ => by positivity
  · have h1 := factorial_mul_sum_powersetCard_le_pow (P i) (fun p => (1 : ℝ) / (p : ℝ))
      (fun p _ => by positivity) (J + 1)
    have hden : 0 < (V_i i) ^ (J + 1) := pow_pos (hVi_pos i) (J + 1)
    rw [div_mul_eq_mul_div, div_le_one hden]
    exact h1

/-- Integer product `∏_i ∏_{p ∈ c i} p` attached to an unordered `(J+1)`-per-window selection `c`. -/
def tupleProd {k : ℕ} (c : Fin k → Finset ℕ) : ℕ :=
  ∏ i : Fin k, ∏ p ∈ c i, p

lemma tupleProd_cast_eq {k : ℕ} (c : Fin k → Finset ℕ) :
    (tupleProd c : ℝ) = ∏ i : Fin k, ∏ p ∈ c i, (p : ℝ) := by
  unfold tupleProd
  push_cast
  rfl

/-- Dyadic scale active mass `ϖ̃_D = (((J+1)!)^k / V^(J+1)) * ∑_{c ∈ [(1/2) D Y, 16 D Y]} 1 / c`
from Lemma 3.2(3), Equation (3.2). -/
noncomputable def tildeVarpi {k : ℕ} (P : Fin k → Finset ℕ) (J : ℕ) (V Y D : ℝ) : ℝ :=
  (((J + 1).factorial : ℝ) ^ k / V ^ (J + 1)) *
    ∑ c ∈ (Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J + 1))).filter
        (fun c => (1 / 2 : ℝ) * D * Y ≤ (tupleProd c : ℝ) ∧
          (tupleProd c : ℝ) ≤ 16 * D * Y),
      (1 : ℝ) / (tupleProd c : ℝ)

lemma tildeVarpi_nonneg {k : ℕ} (P : Fin k → Finset ℕ) (J : ℕ) {V : ℝ} (hV : 0 ≤ V) (Y D : ℝ) :
    0 ≤ tildeVarpi P J V Y D := by
  unfold tildeVarpi
  refine mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hV _)) ?_
  exact Finset.sum_nonneg fun c _ => by positivity

/-- Lemma 3.2(3), Equation (3.2): summing `ϖ̃_D` over any finite family of dyadic scales
`D = 2^j` (`j ∈ J_scales`) is bounded by `6`. -/
theorem sum_tilde_varpi_le_six (k J : ℕ) (P : Fin k → Finset ℕ)
    (J_scales : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (hV : 0 < ∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) :
    ∑ j ∈ J_scales,
      tildeVarpi P J (∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) Y ((2 : ℝ) ^ j) ≤ 6 := by
  let V : ℝ := ∏ i : Fin k, ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  let κ : ℝ := ((J + 1).factorial : ℝ) ^ k / V ^ (J + 1)
  let AllC := Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J + 1))
  have hκ_nonneg : 0 ≤ κ := by
    dsimp only [κ]
    exact div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (le_of_lt hV) _)
  change ∑ j ∈ J_scales, tildeVarpi P J V Y ((2 : ℝ) ^ j) ≤ 6
  unfold tildeVarpi
  change ∑ j ∈ J_scales, κ *
      ∑ c ∈ AllC.filter (fun c => (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
        (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y), (1 : ℝ) / (tupleProd c : ℝ) ≤ 6
  rw [← Finset.mul_sum]
  -- Swap sums over `j ∈ J_scales` and `c ∈ AllC`.
  have hswap :
      (∑ j ∈ J_scales, ∑ c ∈ AllC.filter
          (fun c => (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
            (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y),
          (1 : ℝ) / (tupleProd c : ℝ)) =
        ∑ c ∈ AllC,
          ((J_scales.filter (fun j : ℤ =>
              (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
                (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) *
            ((1 : ℝ) / (tupleProd c : ℝ)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hbound :
      (∑ c ∈ AllC,
        ((J_scales.filter (fun j : ℤ =>
            (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
              (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) *
          ((1 : ℝ) / (tupleProd c : ℝ))) ≤
        6 * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hcard : ((J_scales.filter (fun j : ℤ =>
        (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
          (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) ≤ 6 := by
      exact_mod_cast dyadic_interval_hit_le_six J_scales (c := (tupleProd c : ℝ)) hY
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hone : κ * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ) ≤ 1 := by
    have hcongr : ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ) =
        ∑ c ∈ AllC, (1 / (∏ i : Fin k, ∏ p ∈ c i, (p : ℝ))) :=
      Finset.sum_congr rfl fun c _ => by rw [tupleProd_cast_eq]
    rw [hcongr]
    exact kappaJ_sum_unordered_le_one k J P hV
  calc κ *
        (∑ c ∈ AllC,
          ((J_scales.filter (fun j : ℤ =>
              (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
                (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) *
            ((1 : ℝ) / (tupleProd c : ℝ)))
      ≤ κ * (6 * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound hκ_nonneg
    _ = 6 * (κ * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ)) := by ring
    _ ≤ 6 * 1 := mul_le_mul_of_nonneg_left hone (by norm_num)
    _ = 6 := mul_one 6

/-- Core discrete Hölder inequality across dyadic scales:
if `0 ≤ ϖ D` and `∑ D ∈ D_scales, ϖ D ≤ 6`, then for every `1 ≤ R`,
`∑ D ∈ D_scales, (ϖ D) ^ (1 - 1 / (2 R)) ≤ 6 * (D_scales.card) ^ (1 / (2 R))`. -/
lemma sum_rpow_le_six_mul_card_rpow {ι : Type*} (D_scales : Finset ι)
    (ϖ : ι → ℝ) {R : ℕ} (hR : 1 ≤ R)
    (hϖ_nonneg : ∀ D ∈ D_scales, 0 ≤ ϖ D)
    (hϖ_sum : ∑ D ∈ D_scales, ϖ D ≤ 6) :
    ∑ D ∈ D_scales, (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) ≤
      6 * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) := by
  have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by linarith
  have hα_pos : (0 : ℝ) < 1 - 1 / (2 * (R : ℝ)) := by
    have hle : 1 / (2 * (R : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hα_le_one : 1 - 1 / (2 * (R : ℝ)) ≤ 1 := by
    have hpos : 0 < 1 / (2 * (R : ℝ)) := by positivity
    linarith
  let α : ℝ := 1 - 1 / (2 * (R : ℝ))
  let p : ℝ := α⁻¹
  have hp : 1 ≤ p := by
    dsimp only [p]
    rw [one_le_inv₀ hα_pos]
    exact hα_le_one
  let f : ι → ℝ := fun D => (max (ϖ D) 0) ^ α
  have hf_nonneg : ∀ D, 0 ≤ f D := fun D => Real.rpow_nonneg (le_max_right _ _) α
  have hholder := Real.inner_le_weight_mul_Lp_of_nonneg D_scales hp (fun _ => (1 : ℝ)) f
    (fun _ => zero_le_one) hf_nonneg
  have hLHS : ∑ D ∈ D_scales, (1 : ℝ) * f D = ∑ D ∈ D_scales, (ϖ D) ^ α := by
    refine Finset.sum_congr rfl fun D hD => ?_
    simp only [one_mul, f, max_eq_left (hϖ_nonneg D hD)]
  have hRHS1 : ∑ _D ∈ D_scales, (1 : ℝ) = (D_scales.card : ℝ) := by simp
  have hRHS2 : ∑ D ∈ D_scales, (1 : ℝ) * f D ^ p = ∑ D ∈ D_scales, ϖ D := by
    refine Finset.sum_congr rfl fun D hD => ?_
    simp only [one_mul, f, max_eq_left (hϖ_nonneg D hD)]
    rw [← Real.rpow_mul (hϖ_nonneg D hD)]
    have hmul : α * p = 1 := mul_inv_cancel₀ hα_pos.ne'
    rw [hmul, Real.rpow_one]
  have hp_inv : p⁻¹ = α := inv_inv α
  have h1_sub_pinv : 1 - p⁻¹ = 1 / (2 * (R : ℝ)) := by
    rw [hp_inv]
    dsimp only [α]
    ring
  rw [hLHS, hRHS1, hRHS2, h1_sub_pinv, hp_inv] at hholder
  have hsum_nonneg : 0 ≤ ∑ D ∈ D_scales, ϖ D := Finset.sum_nonneg hϖ_nonneg
  have h6_rpow : (∑ D ∈ D_scales, ϖ D) ^ α ≤ 6 := by
    calc (∑ D ∈ D_scales, ϖ D) ^ α
        ≤ (6 : ℝ) ^ α := Real.rpow_le_rpow hsum_nonneg hϖ_sum (le_of_lt hα_pos)
      _ ≤ (6 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le_one
      _ = 6 := Real.rpow_one 6
  calc ∑ D ∈ D_scales, (ϖ D) ^ α
      ≤ (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) * (∑ D ∈ D_scales, ϖ D) ^ α := hholder
    _ ≤ (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) * 6 :=
        mul_le_mul_of_nonneg_left h6_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = 6 * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) := mul_comm _ _

/-- Dyadic Hölder collapse (Lemma 3.2(3), upper-envelope form):
sums per-scale bounds across `D_scales` using `∑ D ∈ D_scales, ϖ D ≤ 6`. -/
theorem dyadic_holder_collapse {ι : Type*} (D_scales : Finset ι)
    (B ϖ : ι → ℝ) {C_main X Y E_sharp F_fac : ℝ} {R : ℕ}
    (hR : 1 ≤ R)
    (hC : 0 ≤ C_main) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F_fac)
    (hE_sharp : 0 < E_sharp)
    (hϖ_nonneg : ∀ D ∈ D_scales, 0 ≤ ϖ D)
    (hϖ_sum : ∑ D ∈ D_scales, ϖ D ≤ 6)
    (hB : ∀ D ∈ D_scales,
      B D ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) *
        E_sharp ^ (1 - 1 / (2 * (R : ℝ))) * F_fac) :
    ∑ D ∈ D_scales, B D ≤
      6 * C_main * X * Y * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
        E_sharp ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := by
  let K : ℝ := C_main * X * Y * E_sharp ^ (1 - 1 / (2 * (R : ℝ))) * F_fac
  have hK_nonneg : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hX) hY)
      (Real.rpow_nonneg (le_of_lt hE_sharp) _)) hF
  have hsum_le :
      ∑ D ∈ D_scales, B D ≤ K * ∑ D ∈ D_scales, (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    have := hB D hD
    dsimp only [K]
    linarith
  have hcollapse := sum_rpow_le_six_mul_card_rpow D_scales ϖ hR hϖ_nonneg hϖ_sum
  calc ∑ D ∈ D_scales, B D
      ≤ K * ∑ D ∈ D_scales, (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) := hsum_le
    _ ≤ K * (6 * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcollapse hK_nonneg
    _ = 6 * C_main * X * Y * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
          E_sharp ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := by
        dsimp only [K]
        ring

/-- Upper-envelope dyadic Hölder collapse requiring NO lower bound on `E_αβ` (allowing `E_αβ = 0`):
given `0 ≤ E_αβ ≤ E_sharp` (`0 < E_sharp`), monotonicity of `x ↦ x ^ (1 - 1 / (2 R))` replaces
`E_αβ` by `E_sharp` before collapsing the dyadic sum via `dyadic_holder_collapse`. -/
theorem dyadic_holder_collapse_of_energy_le {ι : Type*} (D_scales : Finset ι)
    (B ϖ : ι → ℝ) {C_main X Y E_αβ E_sharp F_fac : ℝ} {R : ℕ}
    (hR : 1 ≤ R)
    (hC : 0 ≤ C_main) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F_fac)
    (hE_nonneg : 0 ≤ E_αβ) (hE_le : E_αβ ≤ E_sharp) (hE_sharp : 0 < E_sharp)
    (hϖ_nonneg : ∀ D ∈ D_scales, 0 ≤ ϖ D)
    (hϖ_sum : ∑ D ∈ D_scales, ϖ D ≤ 6)
    (hB : ∀ D ∈ D_scales,
      B D ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) *
        E_αβ ^ (1 - 1 / (2 * (R : ℝ))) * F_fac) :
    ∑ D ∈ D_scales, B D ≤
      6 * C_main * X * Y * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
        E_sharp ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := by
  have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hexp_nonneg : (0 : ℝ) ≤ 1 - 1 / (2 * (R : ℝ)) := by
    have hle : 1 / (2 * (R : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hE_rpow :
      E_αβ ^ (1 - 1 / (2 * (R : ℝ))) ≤ E_sharp ^ (1 - 1 / (2 * (R : ℝ))) :=
    Real.rpow_le_rpow hE_nonneg hE_le hexp_nonneg
  refine dyadic_holder_collapse D_scales B ϖ hR hC hX hY hF hE_sharp hϖ_nonneg hϖ_sum
    fun D hD => ?_
  have hfac_nonneg : 0 ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hX) hY) (Real.rpow_nonneg (hϖ_nonneg D hD) _)
  calc B D
      ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) *
          E_αβ ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := hB D hD
    _ ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) *
          E_sharp ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := by
        refine mul_le_mul_of_nonneg_right ?_ hF
        exact mul_le_mul_of_nonneg_left hE_rpow hfac_nonneg

/-! ### 6. Round 58 Lightweight Extensions: Heterogeneous Shims `J : Fin k → ℕ` and Abstract `θ₀ : ℝ` -/

/-- Heterogeneous unordered `(J i + 1)`-per-window reciprocal sum bound (`J : Fin k → ℕ`):
specializing `J = fun _ => J₀` recovers `kappaJ_sum_unordered_le_one`, while general `J` supports
Round 58 heterogeneous shims (`α_8 < 1/12`, short intervals, and exact `E_7`). -/
theorem kappaJ_hetero_sum_unordered_le_one (k : ℕ) (J : Fin k → ℕ) (P : Fin k → Finset ℕ)
    (hV : ∀ i : Fin k, 0 < ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) :
    (∏ i : Fin k, (((J i + 1).factorial : ℝ) /
        (∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) ^ (J i + 1))) *
      ∑ c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J i + 1)),
        (1 / (∏ i : Fin k, ∏ p ∈ c i, (p : ℝ))) ≤ 1 := by
  let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  have hsum_factor :
      ∑ c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J i + 1)),
          (1 / (∏ i : Fin k, ∏ p ∈ c i, (p : ℝ))) =
        ∏ i : Fin k, ∑ s ∈ (P i).powersetCard (J i + 1), (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [one_div, Finset.prod_inv_distrib]
  rw [hsum_factor]
  change (∏ i : Fin k, (((J i + 1).factorial : ℝ) / (V_i i) ^ (J i + 1))) *
      (∏ i : Fin k, ∑ s ∈ (P i).powersetCard (J i + 1), (∏ p ∈ s, (1 : ℝ) / (p : ℝ))) ≤ 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
  · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt (hV i)) _)) ?_
    exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun p _ => by positivity
  · have h1 := factorial_mul_sum_powersetCard_le_pow (P i) (fun p => (1 : ℝ) / (p : ℝ))
      (fun p _ => by positivity) (J i + 1)
    have hden : 0 < (V_i i) ^ (J i + 1) := pow_pos (hV i) (J i + 1)
    rw [div_mul_eq_mul_div, div_le_one hden]
    exact h1

/-- Heterogeneous dyadic scale active mass `ϖ̃_D` for per-window multiplicities `J : Fin k → ℕ`. -/
noncomputable def tildeVarpiHetero {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (V_i : Fin k → ℝ) (Y D : ℝ) : ℝ :=
  (∏ i : Fin k, (((J i + 1).factorial : ℝ) / (V_i i) ^ (J i + 1))) *
    ∑ c ∈ (Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J i + 1))).filter
        (fun c => (1 / 2 : ℝ) * D * Y ≤ (tupleProd c : ℝ) ∧
          (tupleProd c : ℝ) ≤ 16 * D * Y),
      (1 : ℝ) / (tupleProd c : ℝ)

lemma tildeVarpiHetero_nonneg {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    {V_i : Fin k → ℝ} (hV : ∀ i, 0 ≤ V_i i) (Y D : ℝ) :
    0 ≤ tildeVarpiHetero P J V_i Y D := by
  unfold tildeVarpiHetero
  refine mul_nonneg (Finset.prod_nonneg fun i _ =>
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hV i) _)) ?_
  exact Finset.sum_nonneg fun c _ => by positivity

/-- Heterogeneous dyadic mass sum bound: `∑_{j ∈ J_scales} ϖ̃_{2^j} ≤ 6` for any `J : Fin k → ℕ`. -/
theorem sum_tildeVarpiHetero_le_six (k : ℕ) (J : Fin k → ℕ) (P : Fin k → Finset ℕ)
    (J_scales : Finset ℤ) {Y : ℝ} (hY : 0 < Y)
    (hV : ∀ i : Fin k, 0 < ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) :
    ∑ j ∈ J_scales,
      tildeVarpiHetero P J (fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) Y ((2 : ℝ) ^ j) ≤ 6 := by
  let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  let κ : ℝ := ∏ i : Fin k, (((J i + 1).factorial : ℝ) / (V_i i) ^ (J i + 1))
  let AllC := Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J i + 1))
  have hκ_nonneg : 0 ≤ κ :=
    Finset.prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt (hV i)) _)
  change ∑ j ∈ J_scales, tildeVarpiHetero P J V_i Y ((2 : ℝ) ^ j) ≤ 6
  unfold tildeVarpiHetero
  change ∑ j ∈ J_scales, κ *
      ∑ c ∈ AllC.filter (fun c => (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
        (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y), (1 : ℝ) / (tupleProd c : ℝ) ≤ 6
  rw [← Finset.mul_sum]
  have hswap :
      (∑ j ∈ J_scales, ∑ c ∈ AllC.filter
          (fun c => (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
            (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y),
          (1 : ℝ) / (tupleProd c : ℝ)) =
        ∑ c ∈ AllC,
          ((J_scales.filter (fun j : ℤ =>
              (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
                (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) *
            ((1 : ℝ) / (tupleProd c : ℝ)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hbound :
      (∑ c ∈ AllC,
        ((J_scales.filter (fun j : ℤ =>
            (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
              (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) *
          ((1 : ℝ) / (tupleProd c : ℝ))) ≤
        6 * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hcard : ((J_scales.filter (fun j : ℤ =>
        (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
          (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) ≤ 6 := by
      exact_mod_cast dyadic_interval_hit_le_six J_scales (c := (tupleProd c : ℝ)) hY
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hone : κ * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ) ≤ 1 := by
    have hcongr : ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ) =
        ∑ c ∈ AllC, (1 / (∏ i : Fin k, ∏ p ∈ c i, (p : ℝ))) :=
      Finset.sum_congr rfl fun c _ => by rw [tupleProd_cast_eq]
    rw [hcongr]
    exact kappaJ_hetero_sum_unordered_le_one k J P hV
  calc κ *
        (∑ c ∈ AllC,
          ((J_scales.filter (fun j : ℤ =>
              (1 / 2 : ℝ) * (2 : ℝ) ^ j * Y ≤ (tupleProd c : ℝ) ∧
                (tupleProd c : ℝ) ≤ 16 * (2 : ℝ) ^ j * Y)).card : ℝ) *
            ((1 : ℝ) / (tupleProd c : ℝ)))
      ≤ κ * (6 * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound hκ_nonneg
    _ = 6 * (κ * ∑ c ∈ AllC, (1 : ℝ) / (tupleProd c : ℝ)) := by ring
    _ ≤ 6 * 1 := mul_le_mul_of_nonneg_left hone (by norm_num)
    _ = 6 := mul_one 6

/-- Parameterized upper-envelope dyadic Hölder collapse for any abstract real energy exponent `θ₀ : ℝ`
(specializing to `θ₀ = 2 - 2ζ` for prime Vaughan `1 + E_9` and `θ₀ = 3 - 4ζ` for smooth-rough
Vaughan `E_7` without any lower bound on `E_αβ`). -/
theorem dyadic_holder_collapse_of_theta0 {ι : Type*} (D_scales : Finset ι)
    (B ϖ : ι → ℝ) {C_main X Y E_αβ C₀ L θ₀ F_fac : ℝ} {R : ℕ}
    (hR : 1 ≤ R)
    (hC : 0 ≤ C_main) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hF : 0 ≤ F_fac)
    (hC₀ : 0 < C₀) (hL : 0 < L)
    (hE_nonneg : 0 ≤ E_αβ) (hE_le : E_αβ ≤ C₀ * L ^ θ₀)
    (hϖ_nonneg : ∀ D ∈ D_scales, 0 ≤ ϖ D)
    (hϖ_sum : ∑ D ∈ D_scales, ϖ D ≤ 6)
    (hB : ∀ D ∈ D_scales,
      B D ≤ C_main * X * Y * (ϖ D) ^ (1 - 1 / (2 * (R : ℝ))) *
        E_αβ ^ (1 - 1 / (2 * (R : ℝ))) * F_fac) :
    ∑ D ∈ D_scales, B D ≤
      6 * C_main * X * Y * (D_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
        (C₀ * L ^ θ₀) ^ (1 - 1 / (2 * (R : ℝ))) * F_fac :=
  dyadic_holder_collapse_of_energy_le D_scales B ϖ hR hC hX hY hF hE_nonneg hE_le
    (mul_pos hC₀ (Real.rpow_pos_of_pos hL θ₀)) hϖ_nonneg hϖ_sum hB

end DyadicCollapse

end GoldbachE9
