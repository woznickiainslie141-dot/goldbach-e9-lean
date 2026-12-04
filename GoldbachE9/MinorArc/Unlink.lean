import GoldbachE9.MinorArc.Lattice
import GoldbachE9.MinorArc.Lifetimes
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Minor-Arc `unlink-min` Operator Norm Bound

This module formalizes the `unlink-min` operator norm bound (`rev1` Appendix C.4 /
`final-paper.md` §3.2 item 1):
`‖E_j^{unlink,min}‖ ≪ L^{β - A₀} + Y^{-1/10} log Y`.

## Contents
1. **Primitives**: Additive character `eReal θ = exp(2πi θ)`, circular distance
   `circDist x = |x - round x|`, and 2D Euclidean inner product / determinant / norm.
2. **2D Gauss/Minkowski Lattice Reduction (`gauss_2d_reduction`)**:
   Every 2D basis `v₁, v₂ ∈ ℝ²` with `D_lat = |det(v₁, v₂)| > 0` admits an `SL₂(ℤ)`-reduced basis
   `b₁, b₂` with `‖b₁‖ ≤ ‖b₂‖`, `2 |⟨b₁, b₂⟩| ≤ ‖b₁‖²`, `(3/4) ‖b₁‖² ‖b₂‖² ≤ D_lat²`,
   `‖b₁‖ ‖b₂‖ ≤ (2 / √3) D_lat`, and `b₁` a shortest nonzero lattice vector.
3. **Test 1 Lattice & Reduced Box Bounds (`unlink_lattice_box_bounds`)**:
   Under Good-State Test 1 (`∀ 1 ≤ l ≤ Y^{1/5}, Y^{-7/10} < circDist (l d r_+)`),
   every nonzero vector in `Λ = {(l/Y, h₀ + l d r_+)}` has norm `≥ Y^{-4/5}`, giving
   reduced basis bounds `Y^{-4/5} ≤ ‖b₁‖ ≤ 2 Y^{-1/2}`, `Y^{-1/2} ≤ ‖b₂‖ ≤ 2 Y^{-1/5}`,
   and reduced box bounds `A' B' ≤ C'' Y`, `A', B' ≤ C'' Y^{9/10}`.
4. **1D Dirichlet Kernel & Toeplitz-Schur Exponential Sum Operator Bound (`toeplitz_schur_1d`)**:
   - Geometric series bound `‖∑_{|k| ≤ M} e(θ k)‖ ≤ min(2M + 1, 1 / (2 circDist θ))`.
   - Dirichlet-approximation sum bound (`sum_min_inv_circDist_le`).
   - 1D Fourier operator norm bound via Schur's test (`toeplitz_schur_1d`).
5. **2D Tensor Product Norm & `unlink-min` Operator Bound**:
   - Lossless finite-dimensional tensor operator norm (`tensor_operator_norm_le`).
   - Application to `e(ξ det2 k l) = e(ξ k₁ l₂) e(-ξ k₂ l₁)` (`unlink_min_kernel_bound`).
   - Dirichlet approximation on minor arcs (`dirichlet_minor_arc_approx`, `unlink_min_operator_bound`).
   - Cauchy-Schwarz averaging reduction over `d ∣ c` (`cauchy_schwarz_avg_operator_norm_le`,
     `cauchy_schwarz_divisor_operator_norm_le`).
-/

namespace GoldbachE9

open scoped BigOperators
open Complex Real Finset

/-! ## Section 0: Additive Character, Circular Distance, and 2D Euclidean Primitives -/

/-- The standard additive character `e(θ) = exp(2πi θ)` on `ℝ`. -/
noncomputable def eReal (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

lemma eReal_zero : eReal 0 = 1 := by
  simp [eReal]

lemma eReal_add (x y : ℝ) : eReal (x + y) = eReal x * eReal y := by
  unfold eReal
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eReal_neg (x : ℝ) : eReal (-x) = (eReal x)⁻¹ := by
  unfold eReal
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eReal_sub (x y : ℝ) : eReal (x - y) = eReal x * (eReal y)⁻¹ := by
  rw [sub_eq_add_neg, eReal_add, eReal_neg]

lemma norm_eReal (x : ℝ) : ‖eReal x‖ = 1 := by
  unfold eReal
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_eReal (x : ℝ) : starRingEnd ℂ (eReal x) = eReal (-x) := by
  unfold eReal
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eReal_int (n : ℤ) : eReal (n : ℝ) = 1 := by
  unfold eReal
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eReal_add_int (x : ℝ) (n : ℤ) : eReal (x + (n : ℝ)) = eReal x := by
  rw [eReal_add, eReal_int, mul_one]

lemma eReal_sub_int (x : ℝ) (n : ℤ) : eReal (x - (n : ℝ)) = eReal x := by
  have h : x - (n : ℝ) = x + ((-n : ℤ) : ℝ) := by push_cast; ring
  rw [h, eReal_add_int]

/-! ### Additional `circDist` helper lemmas (extending `GoldbachE9.MinorArc.Lifetimes`) -/

lemma circDist_le_abs_add_int (x : ℝ) (n : ℤ) : circDist x ≤ |x + (n : ℝ)| := by
  have h : x + (n : ℝ) = x - ((-n : ℤ) : ℝ) := by push_cast; ring
  rw [h]
  exact circDist_le_abs_sub_int x (-n)

lemma circDist_le_abs (x : ℝ) : circDist x ≤ |x| := by
  simpa using circDist_le_abs_sub_int x 0

@[simp]
lemma circDist_zero : circDist 0 = 0 := by
  simp [circDist]

lemma circDist_int (n : ℤ) : circDist (n : ℝ) = 0 := by
  simp [circDist]

lemma circDist_sub_le_abs (x y : ℝ) : circDist x - |y| ≤ circDist (x + y) := by
  have h := circDist_add_le (x + y) (-y)
  rw [add_neg_cancel_right, circDist_neg] at h
  have hy := circDist_le_abs y
  linarith

lemma circDist_eq_zero_iff (x : ℝ) : circDist x = 0 ↔ ∃ n : ℤ, x = (n : ℝ) := by
  constructor
  · intro h
    unfold circDist at h
    exact ⟨round x, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨n, rfl⟩
    exact circDist_int n

/-- Squared Euclidean norm on `ℝ × ℝ`. -/
def vecNormSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- Euclidean norm on `ℝ × ℝ`. -/
noncomputable def vecNorm (x : ℝ × ℝ) : ℝ := Real.sqrt (vecNormSq x)

/-- Euclidean inner product on `ℝ × ℝ`. -/
def vecDot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- 2×2 real determinant `x₁ y₂ - x₂ y₁`. -/
def vecDet (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- Integer linear combination `m • v₁ + n • v₂` in `ℝ × ℝ`. -/
def linComb (v₁ v₂ : ℝ × ℝ) (m n : ℤ) : ℝ × ℝ :=
  ((m : ℝ) * v₁.1 + (n : ℝ) * v₂.1, (m : ℝ) * v₁.2 + (n : ℝ) * v₂.2)

lemma vecNormSq_nonneg (x : ℝ × ℝ) : 0 ≤ vecNormSq x := by
  unfold vecNormSq; positivity

lemma vecNorm_nonneg (x : ℝ × ℝ) : 0 ≤ vecNorm x := Real.sqrt_nonneg _

lemma vecNorm_sq (x : ℝ × ℝ) : (vecNorm x) ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

lemma abs_fst_le_vecNorm (x : ℝ × ℝ) : |x.1| ≤ vecNorm x := by
  unfold vecNorm vecNormSq
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.2])

lemma abs_snd_le_vecNorm (x : ℝ × ℝ) : |x.2| ≤ vecNorm x := by
  unfold vecNorm vecNormSq
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x.1])

lemma vecNorm_le_abs_add_abs (x : ℝ × ℝ) : vecNorm x ≤ |x.1| + |x.2| := by
  unfold vecNorm vecNormSq
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : x.1 ^ 2 = |x.1| ^ 2 := (sq_abs x.1).symm
  have h2 : x.2 ^ 2 = |x.2| ^ 2 := (sq_abs x.2).symm
  rw [h1, h2]
  nlinarith [abs_nonneg x.1, abs_nonneg x.2]

/-- Lagrange's identity in `ℝ²`: `det(x, y)² + ⟨x, y⟩² = ‖x‖² ‖y‖²`. -/
lemma vecDet_sq_add_vecDot_sq (x y : ℝ × ℝ) :
    vecDet x y ^ 2 + vecDot x y ^ 2 = vecNormSq x * vecNormSq y := by
  unfold vecDet vecDot vecNormSq
  ring

lemma vecDet_sq_le_mul_normSq (x y : ℝ × ℝ) :
    vecDet x y ^ 2 ≤ vecNormSq x * vecNormSq y := by
  linarith [vecDet_sq_add_vecDot_sq x y, sq_nonneg (vecDot x y)]

lemma abs_vecDet_le_mul_vecNorm (x y : ℝ × ℝ) :
    |vecDet x y| ≤ vecNorm x * vecNorm y := by
  have hsq : |vecDet x y| ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
    exact vecDet_sq_le_mul_normSq x y
  nlinarith [abs_nonneg (vecDet x y), mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)]

lemma vecDet_linComb (v₁ v₂ : ℝ × ℝ) (a b c d : ℤ) :
    vecDet (linComb v₁ v₂ a b) (linComb v₁ v₂ c d) = ((a * d - b * c : ℤ) : ℝ) * vecDet v₁ v₂ := by
  unfold vecDet linComb
  dsimp only
  push_cast
  ring

lemma linComb_linComb (v₁ v₂ : ℝ × ℝ) (a b c d m n : ℤ) :
    linComb (linComb v₁ v₂ a b) (linComb v₁ v₂ c d) m n =
      linComb v₁ v₂ (m * a + n * c) (m * b + n * d) := by
  unfold linComb
  ext <;> dsimp only <;> push_cast <;> ring

lemma linComb_one_zero (v₁ v₂ : ℝ × ℝ) : linComb v₁ v₂ 1 0 = v₁ := by
  unfold linComb; ext <;> simp

lemma linComb_zero_one (v₁ v₂ : ℝ × ℝ) : linComb v₁ v₂ 0 1 = v₂ := by
  unfold linComb; ext <;> simp

lemma vecNormSq_linComb_pos {v₁ v₂ : ℝ × ℝ} (hD : 0 < |vecDet v₁ v₂|) {m n : ℤ}
    (hne : (m, n) ≠ (0, 0)) : 0 < vecNormSq (linComb v₁ v₂ m n) := by
  have h1 : (m : ℝ) * vecDet v₁ v₂ = vecDet (linComb v₁ v₂ m n) v₂ := by
    unfold vecDet linComb; dsimp only; ring
  have h2 : (n : ℝ) * vecDet v₁ v₂ = vecDet v₁ (linComb v₁ v₂ m n) := by
    unfold vecDet linComb; dsimp only; ring
  have hsq1 : (m : ℝ) ^ 2 * vecDet v₁ v₂ ^ 2 ≤ vecNormSq (linComb v₁ v₂ m n) * vecNormSq v₂ := by
    rw [← mul_pow, h1]; exact vecDet_sq_le_mul_normSq _ _
  have hsq2 : (n : ℝ) ^ 2 * vecDet v₁ v₂ ^ 2 ≤ vecNormSq v₁ * vecNormSq (linComb v₁ v₂ m n) := by
    rw [← mul_pow, h2]; exact vecDet_sq_le_mul_normSq _ _
  have hDsq : 0 < vecDet v₁ v₂ ^ 2 := by
    have : vecDet v₁ v₂ ≠ 0 := abs_pos.mp hD
    positivity
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  rcases hmn with hm | hn
  · have hmR : (0 : ℝ) < (m : ℝ) ^ 2 := by
      have : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      positivity
    have hprod : 0 < vecNormSq (linComb v₁ v₂ m n) * vecNormSq v₂ :=
      lt_of_lt_of_le (mul_pos hmR hDsq) hsq1
    by_contra hle
    have h0 : vecNormSq (linComb v₁ v₂ m n) = 0 :=
      le_antisymm (not_lt.mp hle) (vecNormSq_nonneg _)
    rw [h0, zero_mul] at hprod
    exact lt_irrefl 0 hprod
  · have hnR : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      positivity
    have hprod : 0 < vecNormSq v₁ * vecNormSq (linComb v₁ v₂ m n) :=
      lt_of_lt_of_le (mul_pos hnR hDsq) hsq2
    by_contra hle
    have h0 : vecNormSq (linComb v₁ v₂ m n) = 0 :=
      le_antisymm (not_lt.mp hle) (vecNormSq_nonneg _)
    rw [h0, mul_zero] at hprod
    exact lt_irrefl 0 hprod

/-- `SL₂(ℤ)` coordinate invariance of `det2`. -/
lemma det2_sl2_inv {a b c d : ℤ} (hdet : a * d - b * c = 1) (u v : Vec2) :
    det2 (d * u.1 - c * u.2, -b * u.1 + a * u.2)
         (d * v.1 - c * v.2, -b * v.1 + a * v.2) = det2 u v := by
  unfold det2
  dsimp only
  linear_combination (u.1 * v.2 - u.2 * v.1) * hdet

/-! ## Section 1: 2D Gauss / Minkowski Lattice Reduction -/

/-- Existence of a shortest nonzero vector in a full-rank 2D lattice `ℤ v₁ + ℤ v₂`. -/
private lemma exists_shortest_lattice_vec {v₁ v₂ : ℝ × ℝ} (hD : 0 < |vecDet v₁ v₂|) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧
      ∀ m n : ℤ, (m, n) ≠ (0, 0) →
        vecNormSq (linComb v₁ v₂ a b) ≤ vecNormSq (linComb v₁ v₂ m n) := by
  have hDsq : 0 < vecDet v₁ v₂ ^ 2 := by
    have : vecDet v₁ v₂ ≠ 0 := abs_pos.mp hD
    positivity
  let R : ℝ := vecNormSq v₁ * (vecNormSq v₁ + vecNormSq v₂) / vecDet v₁ v₂ ^ 2 + 1
  have hR_nonneg : 0 ≤ R := by
    dsimp only [R]
    have h1 := vecNormSq_nonneg v₁
    have h2 := vecNormSq_nonneg v₂
    positivity
  let M : ℕ := ⌈R⌉₊ + 1
  have hM_ge : (1 : ℤ) ≤ (M : ℤ) := by
    dsimp only [M]; omega
  let box : Finset (ℤ × ℤ) := (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ (0, 0))
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ box := by
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ne_eq, Prod.mk.injEq,
      one_ne_zero, not_false_eq_true, and_true]
    omega
  have hne : box.Nonempty := ⟨(1, 0), h10_mem⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
    Finset.exists_min_image box (fun p => vecNormSq (linComb v₁ v₂ p.1 p.2)) hne
  have hab_ne : (a, b) ≠ (0, 0) := (Finset.mem_filter.mp hab_mem).2
  refine ⟨a, b, hab_ne, fun m n hmn => ?_⟩
  by_cases hmem : (m, n) ∈ box
  · exact hab_min (m, n) hmem
  · have hab_le_v1 : vecNormSq (linComb v₁ v₂ a b) ≤ vecNormSq v₁ := by
      have := hab_min (1, 0) h10_mem
      rwa [linComb_one_zero] at this
    by_contra hlt
    push Not at hlt
    have hmn_le_v1 : vecNormSq (linComb v₁ v₂ m n) ≤ vecNormSq v₁ :=
      le_trans (le_of_lt hlt) hab_le_v1
    have hcram1 : (m : ℝ) ^ 2 * vecDet v₁ v₂ ^ 2 ≤ vecNormSq (linComb v₁ v₂ m n) * vecNormSq v₂ := by
      have h1 : (m : ℝ) * vecDet v₁ v₂ = vecDet (linComb v₁ v₂ m n) v₂ := by
        unfold vecDet linComb; dsimp only; ring
      rw [← mul_pow, h1]; exact vecDet_sq_le_mul_normSq _ _
    have hcram2 : (n : ℝ) ^ 2 * vecDet v₁ v₂ ^ 2 ≤ vecNormSq v₁ * vecNormSq (linComb v₁ v₂ m n) := by
      have h2 : (n : ℝ) * vecDet v₁ v₂ = vecDet v₁ (linComb v₁ v₂ m n) := by
        unfold vecDet linComb; dsimp only; ring
      rw [← mul_pow, h2]; exact vecDet_sq_le_mul_normSq _ _
    have hm_sq : (m : ℝ) ^ 2 ≤ R - 1 := by
      dsimp only [R]
      rw [add_sub_cancel_right, le_div_iff₀ hDsq]
      calc (m : ℝ) ^ 2 * vecDet v₁ v₂ ^ 2
          ≤ vecNormSq (linComb v₁ v₂ m n) * vecNormSq v₂ := hcram1
        _ ≤ vecNormSq v₁ * vecNormSq v₂ :=
            mul_le_mul_of_nonneg_right hmn_le_v1 (vecNormSq_nonneg v₂)
        _ ≤ vecNormSq v₁ * (vecNormSq v₁ + vecNormSq v₂) := by
            nlinarith [vecNormSq_nonneg v₁]
    have hn_sq : (n : ℝ) ^ 2 ≤ R - 1 := by
      dsimp only [R]
      rw [add_sub_cancel_right, le_div_iff₀ hDsq]
      calc (n : ℝ) ^ 2 * vecDet v₁ v₂ ^ 2
          ≤ vecNormSq v₁ * vecNormSq (linComb v₁ v₂ m n) := hcram2
        _ ≤ vecNormSq v₁ * vecNormSq v₁ :=
            mul_le_mul_of_nonneg_left hmn_le_v1 (vecNormSq_nonneg v₁)
        _ ≤ vecNormSq v₁ * (vecNormSq v₁ + vecNormSq v₂) := by
            nlinarith [vecNormSq_nonneg v₁, vecNormSq_nonneg v₂]
    have hm_abs : |(m : ℝ)| ≤ (M : ℝ) := by
      have h1 : |(m : ℝ)| ≤ (m : ℝ) ^ 2 + 1 := by
        rw [← sq_abs]
        nlinarith [sq_nonneg (|(m : ℝ)| - 1)]
      have h2 : R ≤ (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil R]
      linarith
    have hn_abs : |(n : ℝ)| ≤ (M : ℝ) := by
      have h1 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 + 1 := by
        rw [← sq_abs]
        nlinarith [sq_nonneg (|(n : ℝ)| - 1)]
      have h2 : R ≤ (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil R]
      linarith
    have hm_Icc : -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) := by
      rw [abs_le] at hm_abs
      exact ⟨by exact_mod_cast hm_abs.1, by exact_mod_cast hm_abs.2⟩
    have hn_Icc : -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) := by
      rw [abs_le] at hn_abs
      exact ⟨by exact_mod_cast hn_abs.1, by exact_mod_cast hn_abs.2⟩
    exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm_Icc,
      Finset.mem_Icc.mpr hn_Icc⟩, hmn⟩)

/-- **2D Gauss/Minkowski Lattice Reduction**:
Given any 2D real basis `v₁, v₂` with nonzero determinant `D_lat = |vecDet v₁ v₂| > 0`,
there exists an `SL₂(ℤ)` change of basis `(a, b; c, d)` (`a d - b c = 1`) producing
reduced basis vectors `b₁ = a v₁ + b v₂`, `b₂ = c v₁ + d v₂` satisfying:
- `0 < ‖b₁‖² ≤ ‖b₂‖²`,
- `2 * |⟨b₁, b₂⟩| ≤ ‖b₁‖²`,
- `D_lat = |det(b₁, b₂)|`,
- `(3/4) * ‖b₁‖² * ‖b₂‖² ≤ D_lat²` and `‖b₁‖ * ‖b₂‖ ≤ (2 / √3) * D_lat`,
- `b₁` is a shortest nonzero vector in `ℤ b₁ + ℤ b₂ = ℤ v₁ + ℤ v₂`. -/
theorem gauss_2d_reduction {v₁ v₂ : ℝ × ℝ} (hD : 0 < |vecDet v₁ v₂|) :
    ∃ a b c d : ℤ,
      a * d - b * c = 1 ∧
      let b₁ := linComb v₁ v₂ a b
      let b₂ := linComb v₁ v₂ c d
      0 < vecNormSq b₁ ∧
      vecNormSq b₁ ≤ vecNormSq b₂ ∧
      2 * |vecDot b₁ b₂| ≤ vecNormSq b₁ ∧
      |vecDet v₁ v₂| = |vecDet b₁ b₂| ∧
      (3 / 4 : ℝ) * vecNormSq b₁ * vecNormSq b₂ ≤ |vecDet v₁ v₂| ^ 2 ∧
      vecNorm b₁ * vecNorm b₂ ≤ (2 / Real.sqrt 3) * |vecDet v₁ v₂| ∧
      ∀ m n : ℤ, (m, n) ≠ (0, 0) → vecNormSq b₁ ≤ vecNormSq (linComb b₁ b₂ m n) := by
  obtain ⟨a, b, hab_ne, hab_min⟩ := exists_shortest_lattice_vec hD
  -- `(a, b)` must be primitive since dividing out `g = gcd(a, b)` scales `vecNormSq` by `g²`.
  have hprim : IsPrimitive (a, b) := by
    unfold IsPrimitive
    dsimp only
    let g : ℕ := Int.gcd a b
    have hg_pos : 0 < g := by
      dsimp only [g]
      by_contra h0
      have hg0 : Int.gcd a b = 0 := by omega
      have ha0 : a = 0 := by
        have := Int.gcd_dvd_left a b
        rw [hg0] at this
        exact zero_dvd_iff.mp this
      have hb0 : b = 0 := by
        have := Int.gcd_dvd_right a b
        rw [hg0] at this
        exact zero_dvd_iff.mp this
      exact hab_ne (Prod.ext ha0 hb0)
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
    have hab'_ne : (a', b') ≠ (0, 0) := by
      intro h0
      have ha'0 : a' = 0 := congrArg Prod.fst h0
      have hb'0 : b' = 0 := congrArg Prod.snd h0
      rw [ha'0, mul_zero] at ha'
      rw [hb'0, mul_zero] at hb'
      exact hab_ne (Prod.ext ha' hb')
    have hscale : vecNormSq (linComb v₁ v₂ a b) =
        (g : ℝ) ^ 2 * vecNormSq (linComb v₁ v₂ a' b') := by
      have h1 : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by
        have h := congrArg (Int.cast : ℤ → ℝ) ha'
        simpa [g] using h
      have h2 : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by
        have h := congrArg (Int.cast : ℤ → ℝ) hb'
        simpa [g] using h
      unfold vecNormSq linComb
      dsimp only
      rw [h1, h2]
      ring
    have hpos' : 0 < vecNormSq (linComb v₁ v₂ a' b') := vecNormSq_linComb_pos hD hab'_ne
    have hle : vecNormSq (linComb v₁ v₂ a b) ≤ vecNormSq (linComb v₁ v₂ a' b') :=
      hab_min a' b' hab'_ne
    rw [hscale] at hle
    have hg_sq : (g : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hg_le1 : g ≤ 1 := by
      by_contra h2
      have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 2 ≤ g by omega)
      nlinarith
    omega
  obtain ⟨⟨c₀, d₀⟩, hbez⟩ := hprim.exists_bezout
  unfold det2 at hbez
  dsimp only at hbez
  -- Reduce `b₂₀` modulo `b₁` via `q = round(⟨b₁, b₂₀⟩ / ‖b₁‖²)`.
  let b₁ : ℝ × ℝ := linComb v₁ v₂ a b
  let b₂₀ : ℝ × ℝ := linComb v₁ v₂ c₀ d₀
  have hb₁_pos : 0 < vecNormSq b₁ := vecNormSq_linComb_pos hD hab_ne
  let q : ℤ := round (vecDot b₁ b₂₀ / vecNormSq b₁)
  let c : ℤ := c₀ - q * a
  let d : ℤ := d₀ - q * b
  let b₂ : ℝ × ℝ := linComb v₁ v₂ c d
  have hdet1 : a * d - b * c = 1 := by
    dsimp only [c, d]
    linear_combination hbez
  have hcd_ne : (c, d) ≠ (0, 0) := by
    intro h0
    have hc0 : c = 0 := congrArg Prod.fst h0
    have hd0 : d = 0 := congrArg Prod.snd h0
    rw [hc0, hd0] at hdet1
    omega
  have hb₁_le_b₂ : vecNormSq b₁ ≤ vecNormSq b₂ := hab_min c d hcd_ne
  have hdot_eq : vecDot b₁ b₂ = vecNormSq b₁ * (vecDot b₁ b₂₀ / vecNormSq b₁ - (q : ℝ)) := by
    have hlin : vecDot b₁ b₂ = vecDot b₁ b₂₀ - (q : ℝ) * vecNormSq b₁ := by
      dsimp only [b₁, b₂, b₂₀, c, d]
      unfold vecDot vecNormSq linComb
      dsimp only
      push_cast
      ring
    rw [hlin]
    field_simp [hb₁_pos.ne']
  have hdot_bound : 2 * |vecDot b₁ b₂| ≤ vecNormSq b₁ := by
    rw [hdot_eq, abs_mul, abs_of_pos hb₁_pos]
    have hq : |vecDot b₁ b₂₀ / vecNormSq b₁ - (q : ℝ)| ≤ 1 / 2 := abs_sub_round _
    nlinarith
  have hdet_eq : |vecDet v₁ v₂| = |vecDet b₁ b₂| := by
    dsimp only [b₁, b₂]
    rw [vecDet_linComb, hdet1]
    simp
  have hlag : (3 / 4 : ℝ) * vecNormSq b₁ * vecNormSq b₂ ≤ |vecDet v₁ v₂| ^ 2 := by
    rw [hdet_eq, sq_abs]
    have hdot_sq : vecDot b₁ b₂ ^ 2 ≤ (1 / 4 : ℝ) * vecNormSq b₁ ^ 2 := by
      have : (2 * |vecDot b₁ b₂|) ^ 2 ≤ vecNormSq b₁ ^ 2 := by
        nlinarith [abs_nonneg (vecDot b₁ b₂)]
      rw [mul_pow, sq_abs] at this
      linarith
    have hdot_sq' : vecDot b₁ b₂ ^ 2 ≤ (1 / 4 : ℝ) * vecNormSq b₁ * vecNormSq b₂ := by
      nlinarith
    linarith [vecDet_sq_add_vecDot_sq b₁ b₂]
  have hnorm_prod : vecNorm b₁ * vecNorm b₂ ≤ (2 / Real.sqrt 3) * |vecDet v₁ v₂| := by
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (vecNorm b₁ * vecNorm b₂) ^ 2 ≤ ((2 / Real.sqrt 3) * |vecDet v₁ v₂|) ^ 2 := by
      rw [mul_pow, mul_pow, vecNorm_sq, vecNorm_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hpos_rhs : 0 ≤ (2 / Real.sqrt 3) * |vecDet v₁ v₂| := by positivity
    nlinarith [vecNorm_nonneg b₁, vecNorm_nonneg b₂]
  have hshort : ∀ m n : ℤ, (m, n) ≠ (0, 0) → vecNormSq b₁ ≤ vecNormSq (linComb b₁ b₂ m n) := by
    intro m n hmn
    dsimp only [b₁, b₂]
    rw [linComb_linComb]
    apply hab_min
    intro h0
    have h1 : m * a + n * c = 0 := congrArg Prod.fst h0
    have h2 : m * b + n * d = 0 := congrArg Prod.snd h0
    have hm0 : m = 0 := by linear_combination d * h1 - c * h2 - m * hdet1
    have hn0 : n = 0 := by linear_combination -b * h1 + a * h2 - n * hdet1
    exact hmn (Prod.ext hm0 hn0)
  exact ⟨a, b, c, d, hdet1, hb₁_pos, hb₁_le_b₂, hdot_bound, hdet_eq, hlag, hnorm_prod, hshort⟩

/-- Coordinate bounds in a Gauss-reduced basis: if `x = k₁ b₁ + k₂ b₂` and `‖x‖ ≤ R`,
then `|k₁| ≤ (2 / √3) * R / ‖b₁‖` and `|k₂| ≤ (2 / √3) * R / ‖b₂‖`. -/
lemma reduced_basis_coord_bounds {b₁ b₂ : ℝ × ℝ} {D_lat R : ℝ}
    (hD : 0 < D_lat) (hdet : |vecDet b₁ b₂| = D_lat)
    (hb₁_pos : 0 < vecNorm b₁) (hb₂_pos : 0 < vecNorm b₂)
    (hprod : vecNorm b₁ * vecNorm b₂ ≤ (2 / Real.sqrt 3) * D_lat)
    {k₁ k₂ : ℤ} (hx : vecNorm (linComb b₁ b₂ k₁ k₂) ≤ R) :
    |(k₁ : ℝ)| ≤ (2 / Real.sqrt 3) * R / vecNorm b₁ ∧
    |(k₂ : ℝ)| ≤ (2 / Real.sqrt 3) * R / vecNorm b₂ := by
  have hR : 0 ≤ R := le_trans (vecNorm_nonneg _) hx
  have hc1 : (k₁ : ℝ) * vecDet b₁ b₂ = vecDet (linComb b₁ b₂ k₁ k₂) b₂ := by
    unfold vecDet linComb; dsimp only; ring
  have hc2 : (k₂ : ℝ) * vecDet b₁ b₂ = vecDet b₁ (linComb b₁ b₂ k₁ k₂) := by
    unfold vecDet linComb; dsimp only; ring
  constructor
  · have h1 : |(k₁ : ℝ)| * D_lat ≤ R * vecNorm b₂ := by
      rw [← hdet, ← abs_mul, hc1]
      exact le_trans (abs_vecDet_le_mul_vecNorm _ _)
        (mul_le_mul_of_nonneg_right hx (vecNorm_nonneg b₂))
    have h2 : vecNorm b₂ / D_lat ≤ (2 / Real.sqrt 3) / vecNorm b₁ := by
      rw [div_le_div_iff₀ hD hb₁_pos]
      linarith
    calc |(k₁ : ℝ)| = (|(k₁ : ℝ)| * D_lat) / D_lat := by field_simp [hD.ne']
      _ ≤ (R * vecNorm b₂) / D_lat := div_le_div_of_nonneg_right h1 hD.le
      _ = R * (vecNorm b₂ / D_lat) := by ring
      _ ≤ R * ((2 / Real.sqrt 3) / vecNorm b₁) := mul_le_mul_of_nonneg_left h2 hR
      _ = (2 / Real.sqrt 3) * R / vecNorm b₁ := by ring
  · have h1 : |(k₂ : ℝ)| * D_lat ≤ vecNorm b₁ * R := by
      rw [← hdet, ← abs_mul, hc2]
      exact le_trans (abs_vecDet_le_mul_vecNorm _ _)
        (mul_le_mul_of_nonneg_left hx (vecNorm_nonneg b₁))
    have h2 : vecNorm b₁ / D_lat ≤ (2 / Real.sqrt 3) / vecNorm b₂ := by
      rw [div_le_div_iff₀ hD hb₂_pos]
      linarith
    calc |(k₂ : ℝ)| = (|(k₂ : ℝ)| * D_lat) / D_lat := by field_simp [hD.ne']
      _ ≤ (vecNorm b₁ * R) / D_lat := div_le_div_of_nonneg_right h1 hD.le
      _ = R * (vecNorm b₁ / D_lat) := by ring
      _ ≤ R * ((2 / Real.sqrt 3) / vecNorm b₂) := mul_le_mul_of_nonneg_left h2 hR
      _ = (2 / Real.sqrt 3) * R / vecNorm b₂ := by ring

/-! ## Section 2: Application to Good-State Test 1 Lattice -/

/-- Good-State Test 1 condition (`final-paper.md` §3.2):
`∀ 1 ≤ l ≤ Y^{1/5}, Y^{-7/10} < ‖l d r_+‖`. -/
def GoodStateTest1 (Y d r_plus : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ (1 / 5 : ℝ) → Y ^ (-7 / 10 : ℝ) < circDist ((l : ℝ) * d * r_plus)

/-- First generator of the Test 1 lattice `Λ = {(l / Y, h₀ + l d r_+) : l, h₀ ∈ ℤ}`. -/
noncomputable def test1Basis1 (Y d r_plus : ℝ) : ℝ × ℝ := (1 / Y, d * r_plus)

/-- Second generator of the Test 1 lattice `Λ`. -/
def test1Basis2 : ℝ × ℝ := (0, 1)

lemma linComb_test1 (Y d r_plus : ℝ) (l h₀ : ℤ) :
    linComb (test1Basis1 Y d r_plus) test1Basis2 l h₀ =
      ((l : ℝ) / Y, (h₀ : ℝ) + (l : ℝ) * d * r_plus) := by
  unfold linComb test1Basis1 test1Basis2
  ext <;> dsimp only <;> ring

lemma vecDet_test1 (Y d r_plus : ℝ) :
    vecDet (test1Basis1 Y d r_plus) test1Basis2 = 1 / Y := by
  unfold vecDet test1Basis1 test1Basis2
  dsimp only
  ring

/-- Every nonzero vector in the Test 1 lattice `Λ` has Euclidean norm `≥ Y^{-4/5}`. -/
lemma test1Lattice_shortest_vec_ge {Y d r_plus : ℝ} (hY : 16 ≤ Y)
    (htest1 : GoodStateTest1 Y d r_plus) {l h₀ : ℤ} (hne : (l, h₀) ≠ (0, 0)) :
    Y ^ (-4 / 5 : ℝ) ≤ vecNorm (linComb (test1Basis1 Y d r_plus) test1Basis2 l h₀) := by
  have hYpos : 0 < Y := by linarith
  have hYge1 : 1 ≤ Y := by linarith
  rw [linComb_test1]
  by_cases hl : l = 0
  · subst hl
    have hh₀ : h₀ ≠ 0 := fun h => hne (Prod.ext rfl h)
    have h1 : (1 : ℝ) ≤ |(h₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |h₀| := Int.one_le_abs hh₀
      exact_mod_cast this
    have hpow : Y ^ (-4 / 5 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hYge1 (by norm_num)
    calc Y ^ (-4 / 5 : ℝ) ≤ 1 := hpow
      _ ≤ |(h₀ : ℝ)| := h1
      _ = |(h₀ : ℝ) + ((0 : ℤ) : ℝ) * d * r_plus| := by simp
      _ ≤ vecNorm (((0 : ℤ) : ℝ) / Y, (h₀ : ℝ) + ((0 : ℤ) : ℝ) * d * r_plus) :=
        abs_snd_le_vecNorm (((0 : ℤ) : ℝ) / Y, (h₀ : ℝ) + ((0 : ℤ) : ℝ) * d * r_plus)
  · by_cases hbig : Y ^ (1 / 5 : ℝ) < |(l : ℝ)|
    · have hdiv : Y ^ (-4 / 5 : ℝ) < |(l : ℝ) / Y| := by
        rw [abs_div, abs_of_pos hYpos]
        have hpow : Y ^ (-4 / 5 : ℝ) = Y ^ (1 / 5 : ℝ) / Y := by
          rw [show Y ^ (1 / 5 : ℝ) / Y = Y ^ (1 / 5 : ℝ) * Y ^ (-1 : ℝ) by
                rw [Real.rpow_neg_one, div_eq_mul_inv],
              ← Real.rpow_add hYpos]
          norm_num
        rw [hpow]
        exact div_lt_div_of_pos_right hbig hYpos
      exact le_trans hdiv.le (abs_fst_le_vecNorm ((l : ℝ) / Y, (h₀ : ℝ) + (l : ℝ) * d * r_plus))
    · push Not at hbig
      let m : ℕ := l.natAbs
      have hm1 : 1 ≤ m := Int.natAbs_pos.mpr hl
      have hm_cast : (m : ℝ) = |(l : ℝ)| := by
        dsimp only [m]
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hm_le : (m : ℝ) ≤ Y ^ (1 / 5 : ℝ) := by rwa [hm_cast]
      have hcd_eq : circDist ((l : ℝ) * d * r_plus) = circDist ((m : ℝ) * d * r_plus) := by
        rcases Int.natAbs_eq l with hpos | hneg
        · have hR : (l : ℝ) = (m : ℝ) := by
            rw [← Int.cast_natCast]
            exact congrArg (Int.cast : ℤ → ℝ) hpos
          rw [hR]
        · have hR : (l : ℝ) = -(m : ℝ) := by
            rw [← Int.cast_natCast, ← Int.cast_neg]
            exact congrArg (Int.cast : ℤ → ℝ) hneg
          rw [hR]
          have : -(m : ℝ) * d * r_plus = -((m : ℝ) * d * r_plus) := by ring
          rw [this, circDist_neg]
      have hcd_gt : Y ^ (-7 / 10 : ℝ) < circDist ((l : ℝ) * d * r_plus) := by
        rw [hcd_eq]
        exact htest1 m hm1 hm_le
      have hpow_le : Y ^ (-4 / 5 : ℝ) ≤ Y ^ (-7 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hYge1 (by norm_num)
      have hdist_le : circDist ((l : ℝ) * d * r_plus) ≤ |(h₀ : ℝ) + (l : ℝ) * d * r_plus| := by
        rw [add_comm]
        exact circDist_le_abs_add_int _ h₀
      exact le_trans (le_trans hpow_le hcd_gt.le)
        (le_trans hdist_le (abs_snd_le_vecNorm ((l : ℝ) / Y, (h₀ : ℝ) + (l : ℝ) * d * r_plus)))

/-- **Test 1 Lattice Reduction and Reduced Box Bounds**:
Under Good-State Test 1 (`Y ≥ 16`), there exists an `SL₂(ℤ)` reduced basis `b₁, b₂` of `Λ`
satisfying:
- `Y^{-4/5} ≤ ‖b₁‖ ≤ 2 Y^{-1/2}` and `Y^{-1/2} ≤ ‖b₂‖ ≤ 2 Y^{-1/5}`,
- For any box bounds `C₁, C₂ ≥ 0`, setting `C' = max 2 (2 (C₁ + C₂))`, `A' = ⌈C' / ‖b₁‖⌉₊`,
  `B' = ⌈C' / ‖b₂‖⌉₊`, `C'' = 4 C'²`, we have `1 ≤ A'`, `1 ≤ B'`, `A' B' ≤ C'' Y`,
  `A' ≤ C'' Y^{9/10}`, `B' ≤ C'' Y^{9/10}`, and every `(l, h₀) ∈ ℤ²` with `|l|/Y ≤ C₁` and
  `|h₀ + l d r_+| ≤ C₂` maps via `U⁻¹ ∈ SL₂(ℤ)` into `[-A', A'] × [-B', B']`. -/
theorem unlink_lattice_box_bounds {Y d r_plus C₁ C₂ : ℝ} (hY : 16 ≤ Y)
    (hd : 1 ≤ d) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (htest1 : GoodStateTest1 Y d r_plus) :
    let _ := hd
    let C' : ℝ := max 2 (2 * (C₁ + C₂))
    let C'' : ℝ := 4 * C' ^ 2
    ∃ (u₁₁ u₁₂ u₂₁ u₂₂ : ℤ) (A' B' : ℕ),
      u₁₁ * u₂₂ - u₁₂ * u₂₁ = 1 ∧
      let v₁ := test1Basis1 Y d r_plus
      let v₂ := test1Basis2
      let b₁ := linComb v₁ v₂ u₁₁ u₁₂
      let b₂ := linComb v₁ v₂ u₂₁ u₂₂
      Y ^ (-4 / 5 : ℝ) ≤ vecNorm b₁ ∧
      vecNorm b₁ ≤ 2 * Y ^ (-1 / 2 : ℝ) ∧
      Y ^ (-1 / 2 : ℝ) ≤ vecNorm b₂ ∧
      vecNorm b₂ ≤ 2 * Y ^ (-1 / 5 : ℝ) ∧
      A' = ⌈C' / vecNorm b₁⌉₊ ∧
      B' = ⌈C' / vecNorm b₂⌉₊ ∧
      1 ≤ A' ∧ 1 ≤ B' ∧
      (A' : ℝ) * (B' : ℝ) ≤ C'' * Y ∧
      (A' : ℝ) ≤ C'' * Y ^ (9 / 10 : ℝ) ∧
      (B' : ℝ) ≤ C'' * Y ^ (9 / 10 : ℝ) ∧
      ∀ l h₀ : ℤ,
        |(l : ℝ) / Y| ≤ C₁ → |(h₀ : ℝ) + (l : ℝ) * d * r_plus| ≤ C₂ →
        let k₁ : ℤ := u₂₂ * l - u₂₁ * h₀
        let k₂ : ℤ := -u₁₂ * l + u₁₁ * h₀
        linComb v₁ v₂ l h₀ = linComb b₁ b₂ k₁ k₂ ∧
        k₁ ∈ Finset.Icc (-(A' : ℤ)) (A' : ℤ) ∧
        k₂ ∈ Finset.Icc (-(B' : ℤ)) (B' : ℤ) := by
  have hYpos : 0 < Y := by linarith
  have hYge1 : 1 ≤ Y := by linarith
  let v₁ := test1Basis1 Y d r_plus
  let v₂ := test1Basis2
  have hdet_val : vecDet v₁ v₂ = 1 / Y := vecDet_test1 Y d r_plus
  have hD_eq : |vecDet v₁ v₂| = 1 / Y := by
    rw [hdet_val, abs_of_pos (one_div_pos.mpr hYpos)]
  have hD_pos : 0 < |vecDet v₁ v₂| := by
    rw [hD_eq]; positivity
  obtain ⟨u₁₁, u₁₂, u₂₁, u₂₂, hdet1, hb₁_sq_pos, hb₁_le_b₂, _, hdet_eq, _, hprod, _⟩ :=
    gauss_2d_reduction hD_pos
  let b₁ := linComb v₁ v₂ u₁₁ u₁₂
  let b₂ := linComb v₁ v₂ u₂₁ u₂₂
  have hb₁_pos : 0 < vecNorm b₁ := Real.sqrt_pos.mpr hb₁_sq_pos
  have hb₁_le_b₂_norm : vecNorm b₁ ≤ vecNorm b₂ := Real.sqrt_le_sqrt hb₁_le_b₂
  have hb₂_pos : 0 < vecNorm b₂ := lt_of_lt_of_le hb₁_pos hb₁_le_b₂_norm
  have h12_ne : (u₁₁, u₁₂) ≠ (0, 0) := by
    intro h0
    have h1 : u₁₁ = 0 := congrArg Prod.fst h0
    have h2 : u₁₂ = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hdet1; omega
  have hb₁_lo : Y ^ (-4 / 5 : ℝ) ≤ vecNorm b₁ :=
    test1Lattice_shortest_vec_ge hY htest1 h12_ne
  have hdet_b : |vecDet b₁ b₂| = 1 / Y := by rw [← hdet_eq, hD_eq]
  have hprod_lo : 1 / Y ≤ vecNorm b₁ * vecNorm b₂ := by
    rw [← hdet_b]; exact abs_vecDet_le_mul_vecNorm b₁ b₂
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2div_le2 : 2 / Real.sqrt 3 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hprod_hi : vecNorm b₁ * vecNorm b₂ ≤ (2 / Real.sqrt 3) * (1 / Y) := by
    simpa [hD_eq] using hprod
  have hprod_hi2 : vecNorm b₁ * vecNorm b₂ ≤ 2 / Y := by
    calc vecNorm b₁ * vecNorm b₂ ≤ (2 / Real.sqrt 3) * (1 / Y) := hprod_hi
      _ ≤ 2 * (1 / Y) := mul_le_mul_of_nonneg_right h2div_le2 (by positivity)
      _ = 2 / Y := by ring
  have hb₁_hi : vecNorm b₁ ≤ 2 * Y ^ (-1 / 2 : ℝ) := by
    have hsq : vecNorm b₁ ^ 2 ≤ (2 * Y ^ (-1 / 2 : ℝ)) ^ 2 := by
      have h1 : vecNorm b₁ ^ 2 ≤ vecNorm b₁ * vecNorm b₂ := by nlinarith
      have h2 : (2 * Y ^ (-1 / 2 : ℝ)) ^ 2 = 4 / Y := by
        rw [mul_pow, ← Real.rpow_natCast (Y ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
        norm_num
        rw [Real.rpow_neg_one]
        ring
      rw [h2]
      have h24 : 2 / Y ≤ 4 / Y := div_le_div_of_nonneg_right (by norm_num) hYpos.le
      linarith [h1, hprod_hi2, h24]
    have hrhs : 0 ≤ 2 * Y ^ (-1 / 2 : ℝ) := by positivity
    nlinarith [vecNorm_nonneg b₁]
  have hb₂_lo : Y ^ (-1 / 2 : ℝ) ≤ vecNorm b₂ := by
    have hsq : (Y ^ (-1 / 2 : ℝ)) ^ 2 ≤ vecNorm b₂ ^ 2 := by
      have h1 : (Y ^ (-1 / 2 : ℝ)) ^ 2 = 1 / Y := by
        rw [← Real.rpow_natCast (Y ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hYpos.le]
        norm_num
        rw [Real.rpow_neg_one]
      rw [h1]
      nlinarith [hprod_lo, hb₁_le_b₂_norm, vecNorm_nonneg b₂]
    have hlhs : 0 ≤ Y ^ (-1 / 2 : ℝ) := by positivity
    nlinarith [vecNorm_nonneg b₂]
  have hb₂_hi : vecNorm b₂ ≤ 2 * Y ^ (-1 / 5 : ℝ) := by
    have h1 : vecNorm b₂ ≤ (2 / Y) / vecNorm b₁ := (le_div_iff₀ hb₁_pos).mpr (by linarith [hprod_hi2])
    have hpow_pos : 0 < Y ^ (-4 / 5 : ℝ) := Real.rpow_pos_of_pos hYpos _
    have h2 : (2 / Y) / vecNorm b₁ ≤ (2 / Y) / Y ^ (-4 / 5 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hpow_pos hb₁_lo
    have h3 : (2 / Y) / Y ^ (-4 / 5 : ℝ) = 2 * Y ^ (-1 / 5 : ℝ) := by
      have : (2 / Y) / Y ^ (-4 / 5 : ℝ) = 2 * (Y ^ (-1 : ℝ) / Y ^ (-4 / 5 : ℝ)) := by
        rw [Real.rpow_neg_one]; ring
      rw [this, ← Real.rpow_sub hYpos]
      norm_num
    linarith
  let C' : ℝ := max 2 (2 * (C₁ + C₂))
  let C'' : ℝ := 4 * C' ^ 2
  have hC'_ge2 : 2 ≤ C' := le_max_left _ _
  have hC'_pos : 0 < C' := by linarith
  let A' : ℕ := ⌈C' / vecNorm b₁⌉₊
  let B' : ℕ := ⌈C' / vecNorm b₂⌉₊
  have hb₁_le2 : vecNorm b₁ ≤ 2 := by
    have : Y ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hYge1 (by norm_num)
    linarith
  have hb₂_le2 : vecNorm b₂ ≤ 2 := by
    have : Y ^ (-1 / 5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hYge1 (by norm_num)
    linarith
  have hdivA_ge1 : 1 ≤ C' / vecNorm b₁ := (one_le_div hb₁_pos).mpr (le_trans hb₁_le2 hC'_ge2)
  have hdivB_ge1 : 1 ≤ C' / vecNorm b₂ := (one_le_div hb₂_pos).mpr (le_trans hb₂_le2 hC'_ge2)
  have hA'_ge1 : 1 ≤ A' := Nat.one_le_iff_ne_zero.mpr (by
    dsimp only [A']; intro h0
    have : C' / vecNorm b₁ ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hB'_ge1 : 1 ≤ B' := Nat.one_le_iff_ne_zero.mpr (by
    dsimp only [B']; intro h0
    have : C' / vecNorm b₂ ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hA'_le : (A' : ℝ) ≤ 2 * C' / vecNorm b₁ := by
    have hlt : (A' : ℝ) < C' / vecNorm b₁ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [show 2 * C' / vecNorm b₁ = C' / vecNorm b₁ + C' / vecNorm b₁ by ring]
  have hB'_le : (B' : ℝ) ≤ 2 * C' / vecNorm b₂ := by
    have hlt : (B' : ℝ) < C' / vecNorm b₂ + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [show 2 * C' / vecNorm b₂ = C' / vecNorm b₂ + C' / vecNorm b₂ by ring]
  have hAB : (A' : ℝ) * (B' : ℝ) ≤ C'' * Y := by
    calc (A' : ℝ) * (B' : ℝ)
        ≤ (2 * C' / vecNorm b₁) * (2 * C' / vecNorm b₂) :=
          mul_le_mul hA'_le hB'_le (Nat.cast_nonneg _) (by positivity)
      _ = C'' / (vecNorm b₁ * vecNorm b₂) := by dsimp only [C'']; ring
      _ ≤ C'' / (1 / Y) :=
          div_le_div_of_nonneg_left (by positivity) (one_div_pos.mpr hYpos) hprod_lo
      _ = C'' * Y := by field_simp [hYpos.ne']
  have h2C'_le : 2 * C' ≤ C'' := by
    dsimp only [C'']; nlinarith
  have hA'_910 : (A' : ℝ) ≤ C'' * Y ^ (9 / 10 : ℝ) := by
    have hpow_pos : 0 < Y ^ (-4 / 5 : ℝ) := Real.rpow_pos_of_pos hYpos _
    calc (A' : ℝ) ≤ 2 * C' / vecNorm b₁ := hA'_le
      _ ≤ 2 * C' / Y ^ (-4 / 5 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hpow_pos hb₁_lo
      _ = 2 * C' * Y ^ (4 / 5 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hYpos.le]; norm_num
      _ ≤ C'' * Y ^ (4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h2C'_le (Real.rpow_nonneg hYpos.le _)
      _ ≤ C'' * Y ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hYge1 (by norm_num)) (by positivity)
  have hB'_910 : (B' : ℝ) ≤ C'' * Y ^ (9 / 10 : ℝ) := by
    have hpow_pos : 0 < Y ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hYpos _
    calc (B' : ℝ) ≤ 2 * C' / vecNorm b₂ := hB'_le
      _ ≤ 2 * C' / Y ^ (-1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hpow_pos hb₂_lo
      _ = 2 * C' * Y ^ (1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hYpos.le]; norm_num
      _ ≤ C'' * Y ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2C'_le (Real.rpow_nonneg hYpos.le _)
      _ ≤ C'' * Y ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hYge1 (by norm_num)) (by positivity)
  refine ⟨u₁₁, u₁₂, u₂₁, u₂₂, A', B', hdet1, hb₁_lo, hb₁_hi, hb₂_lo, hb₂_hi,
    rfl, rfl, hA'_ge1, hB'_ge1, hAB, hA'_910, hB'_910, ?_⟩
  intro l h₀ hl hh₀
  let k₁ : ℤ := u₂₂ * l - u₂₁ * h₀
  let k₂ : ℤ := -u₁₂ * l + u₁₁ * h₀
  have hlin_eq : linComb v₁ v₂ l h₀ = linComb b₁ b₂ k₁ k₂ := by
    dsimp only [b₁, b₂, k₁, k₂]
    rw [linComb_linComb]
    congr 1
    · linear_combination -l * hdet1
    · linear_combination -h₀ * hdet1
  have hnorm_x : vecNorm (linComb b₁ b₂ k₁ k₂) ≤ C₁ + C₂ := by
    rw [← hlin_eq, linComb_test1]
    exact le_trans (vecNorm_le_abs_add_abs _) (add_le_add hl hh₀)
  have ⟨hk₁_le, hk₂_le⟩ := reduced_basis_coord_bounds (one_div_pos.mpr hYpos) hdet_b
    hb₁_pos hb₂_pos hprod_hi hnorm_x
  have hk₁_C' : |(k₁ : ℝ)| ≤ (A' : ℝ) := by
    have h1 : (2 / Real.sqrt 3) * (C₁ + C₂) ≤ C' := by
      have : (2 / Real.sqrt 3) * (C₁ + C₂) ≤ 2 * (C₁ + C₂) :=
        mul_le_mul_of_nonneg_right h2div_le2 (by linarith)
      exact le_trans this (le_max_right _ _)
    calc |(k₁ : ℝ)| ≤ (2 / Real.sqrt 3) * (C₁ + C₂) / vecNorm b₁ := hk₁_le
      _ ≤ C' / vecNorm b₁ := div_le_div_of_nonneg_right h1 hb₁_pos.le
      _ ≤ (A' : ℝ) := Nat.le_ceil _
  have hk₂_C' : |(k₂ : ℝ)| ≤ (B' : ℝ) := by
    have h1 : (2 / Real.sqrt 3) * (C₁ + C₂) ≤ C' := by
      have : (2 / Real.sqrt 3) * (C₁ + C₂) ≤ 2 * (C₁ + C₂) :=
        mul_le_mul_of_nonneg_right h2div_le2 (by linarith)
      exact le_trans this (le_max_right _ _)
    calc |(k₂ : ℝ)| ≤ (2 / Real.sqrt 3) * (C₁ + C₂) / vecNorm b₂ := hk₂_le
      _ ≤ C' / vecNorm b₂ := div_le_div_of_nonneg_right h1 hb₂_pos.le
      _ ≤ (B' : ℝ) := Nat.le_ceil _
  refine ⟨hlin_eq, ?_, ?_⟩
  · rw [Finset.mem_Icc]
    rw [abs_le] at hk₁_C'
    exact ⟨by exact_mod_cast hk₁_C'.1, by exact_mod_cast hk₁_C'.2⟩
  · rw [Finset.mem_Icc]
    rw [abs_le] at hk₂_C'
    exact ⟨by exact_mod_cast hk₂_C'.1, by exact_mod_cast hk₂_C'.2⟩

/-! ## Section 3: 1D Dirichlet Kernel & Toeplitz-Schur Exponential Sum Operator Bound -/

/-- Symmetric 1D Dirichlet exponential sum `∑_{k = -M}^M e(θ k)`. -/
noncomputable def dirichletSum (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), eReal (θ * (k : ℝ))

/-- Telescoping sum on symmetric integer intervals `Icc (-M) M`. -/
private lemma sum_Icc_sub_succ (f : ℤ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (k + 1) - f k) = f ((M : ℤ) + 1) - f (-(M : ℤ)) := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((n + 1 : ℕ) : ℤ) ∉ insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
    have heq1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    have heq2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [heq1, heq2]
    ring

/-- Lower bound `4 * circDist θ ≤ ‖e(θ) - 1‖` via Jordan's inequality. -/
lemma four_mul_circDist_le_norm_eReal_sub_one (θ : ℝ) :
    4 * circDist θ ≤ ‖eReal θ - 1‖ := by
  let δ : ℝ := θ - (round θ : ℝ)
  have hδ_abs : |δ| = circDist θ := rfl
  have hδ_le : |δ| ≤ 1 / 2 := circDist_le_half θ
  have heReal_eq : eReal θ = eReal δ := (eReal_sub_int θ (round θ)).symm
  rw [heReal_eq]
  have hfactor : eReal δ - 1 =
      Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) *
        ((2 * Real.sin (Real.pi * δ) : ℝ) * Complex.I) := by
    have h1 : eReal δ = Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
      unfold eReal
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : (1 : ℂ) = Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have : ((Real.pi * δ : ℝ) : ℂ) * Complex.I + ((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    have h3 : Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin (Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      have hcos : Complex.cos (((-(Real.pi * δ) : ℝ) : ℂ)) = Complex.cos (((Real.pi * δ : ℝ) : ℂ)) := by
        rw [Complex.ofReal_neg, Complex.cos_neg]
      have hsin : Complex.sin (((-(Real.pi * δ) : ℝ) : ℂ)) = -Complex.sin (((Real.pi * δ : ℝ) : ℂ)) := by
        rw [Complex.ofReal_neg, Complex.sin_neg]
      rw [hcos, hsin, ← Complex.ofReal_sin]
      push_cast
      ring
    calc eReal δ - 1
        = Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(Real.pi * δ) : ℝ) : ℂ) * Complex.I)) := by
          rw [mul_sub, ← h1, ← h2]
      _ = Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) *
            ((2 * Real.sin (Real.pi * δ) : ℝ) * Complex.I) := by rw [h3]
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpi_le : |Real.pi * δ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_abs_le_abs_sin hpi_le
  rw [abs_mul, abs_of_pos Real.pi_pos] at hjordan
  have hcancel : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
    field_simp [Real.pi_ne_zero]
  rw [hcancel, hδ_abs] at hjordan
  linarith

/-- Trivial triangle-inequality bound `‖dirichletSum M θ‖ ≤ 2 M + 1`. -/
lemma norm_dirichletSum_le_card (M : ℕ) (θ : ℝ) :
    ‖dirichletSum M θ‖ ≤ 2 * (M : ℝ) + 1 := by
  unfold dirichletSum
  calc ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), eReal (θ * (k : ℝ))‖
      ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖eReal (θ * (k : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => norm_eReal _
    _ = ((Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) := by simp
    _ = 2 * (M : ℝ) + 1 := by
        rw [Int.card_Icc]
        have h : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
        rw [h]
        push_cast
        ring

/-- Geometric series bound `‖dirichletSum M θ‖ ≤ 1 / (2 * circDist θ)` when `circDist θ > 0`. -/
lemma norm_dirichletSum_le_inv_circDist (M : ℕ) {θ : ℝ} (hθ : 0 < circDist θ) :
    ‖dirichletSum M θ‖ ≤ 1 / (2 * circDist θ) := by
  have htele : dirichletSum M θ * (eReal θ - 1) =
      eReal (θ * (((M : ℤ) + 1 : ℤ) : ℝ)) - eReal (θ * ((-(M : ℤ) : ℤ) : ℝ)) := by
    unfold dirichletSum
    rw [Finset.sum_mul]
    have hterm : ∀ k : ℤ, eReal (θ * (k : ℝ)) * (eReal θ - 1) =
        eReal (θ * ((k + 1 : ℤ) : ℝ)) - eReal (θ * (k : ℝ)) := by
      intro k
      rw [mul_sub, mul_one, ← eReal_add]
      congr 2
      push_cast
      ring
    simp_rw [hterm]
    exact sum_Icc_sub_succ (fun k => eReal (θ * (k : ℝ))) M
  have hnorm_prod : ‖dirichletSum M θ‖ * ‖eReal θ - 1‖ ≤ 2 := by
    rw [← norm_mul, htele]
    calc ‖eReal (θ * (((M : ℤ) + 1 : ℤ) : ℝ)) - eReal (θ * ((-(M : ℤ) : ℤ) : ℝ))‖
        ≤ ‖eReal (θ * (((M : ℤ) + 1 : ℤ) : ℝ))‖ + ‖eReal (θ * ((-(M : ℤ) : ℤ) : ℝ))‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [norm_eReal, norm_eReal]; norm_num
  have h4 := four_mul_circDist_le_norm_eReal_sub_one θ
  have hmul : ‖dirichletSum M θ‖ * (4 * circDist θ) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) hnorm_prod
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Combined Dirichlet kernel bound: for any `θ : ℝ` with `circDist θ > 0`,
`‖∑_{k = -M}^M exp(2πi θ k)‖ ≤ min (2M + 1) (1 / (2 circDist θ))`. -/
theorem norm_dirichletSum_le (M : ℕ) {θ : ℝ} (hθ : 0 < circDist θ) :
    ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖ ≤
      min (2 * (M : ℝ) + 1) (1 / (2 * circDist θ)) := by
  have heq : (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) = dirichletSum M θ := by
    unfold dirichletSum eReal
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; push_cast; ring
  rw [heq]
  exact le_min (norm_dirichletSum_le_card M θ) (norm_dirichletSum_le_inv_circDist M hθ)

/-- Unconditional form of the Dirichlet kernel bound (handling `circDist θ = 0` via `if`). -/
lemma norm_dirichletSum_le_min (M : ℕ) (θ : ℝ) :
    ‖dirichletSum M θ‖ ≤
      min (2 * (M : ℝ) + 1)
        (if circDist θ = 0 then (2 * (M : ℝ) + 1) else 1 / (2 * circDist θ)) := by
  split_ifs with h0
  · simp [norm_dirichletSum_le_card M θ]
  · have hpos : 0 < circDist θ := lt_of_le_of_ne (circDist_nonneg θ) (Ne.symm h0)
    exact le_min (norm_dirichletSum_le_card M θ) (norm_dirichletSum_le_inv_circDist M hpos)

/-- Elementary telescoping harmonic bound: `∑_{k=2}^m 1/k ≤ log m` for every `m ≥ 1`. -/
private lemma sum_inv_Icc_le_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / (k : ℝ) ≤ Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := by omega
      have hset : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
      rw [hset, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hn1_pos.ne']; ring
        rw [hsub] at hlog
        linarith
      linarith [ih hn1]

/-- Exact circular distance of a rational `n / q` in terms of `x = (n : ZMod q)`. -/
private lemma circDist_int_div_nat {q : ℕ} [NeZero q] (n : ℤ) :
    circDist ((n : ℝ) / (q : ℝ)) =
      ((min ((n : ZMod q).val) (q - (n : ZMod q).val) : ℕ) : ℝ) / (q : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let x : ZMod q := (n : ZMod q)
  have hmod_eq : (n % (q : ℤ)).toNat = x.val := by
    have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq_pos.ne')
    have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hq_pos)
    have hltN : (n % (q : ℤ)).toNat < q := by omega
    have hcast : (((n % (q : ℤ)).toNat : ℕ) : ZMod q) = x := by
      dsimp only [x]
      have : (((n % (q : ℤ)).toNat : ℕ) : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast, this]
      have hdiv := Int.mul_ediv_add_emod n (q : ℤ)
      have h1 : (n : ZMod q) = (((q : ℤ) * (n / (q : ℤ)) + n % (q : ℤ) : ℤ) : ZMod q) := by
        rw [hdiv]
      rw [h1]
      push_cast
      rw [ZMod.natCast_self q, zero_mul, zero_add]
    rw [← hcast, ZMod.val_natCast_of_lt hltN]
  have hdecomp : (n : ℝ) / (q : ℝ) = (x.val : ℝ) / (q : ℝ) + ((n / (q : ℤ) : ℤ) : ℝ) := by
    have hdiv := Int.mul_ediv_add_emod n (q : ℤ)
    have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n (by exact_mod_cast hq_pos.ne')
    have hrem : ((n % (q : ℤ) : ℤ) : ℝ) = (x.val : ℝ) := by
      rw [← hmod_eq, ← Int.cast_natCast]
      exact congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg hnn).symm
    have hdivR : (n : ℝ) = (q : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) + (x.val : ℝ) := by
      rw [← hrem]
      have h := congrArg (Int.cast : ℤ → ℝ) hdiv.symm
      simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
    rw [hdivR]
    field_simp [hqR_pos.ne']
    ring
  rw [hdecomp, circDist_add_int]
  unfold circDist
  rw [abs_sub_round_eq_min]
  have hx_lt : x.val < q := x.val_lt
  have hfrac_nonneg : 0 ≤ (x.val : ℝ) / (q : ℝ) := by positivity
  have hfrac_lt1 : (x.val : ℝ) / (q : ℝ) < 1 := (div_lt_one hqR_pos).mpr (by exact_mod_cast hx_lt)
  rw [Int.fract_eq_self.mpr ⟨hfrac_nonneg, hfrac_lt1⟩]
  have hsub : 1 - (x.val : ℝ) / (q : ℝ) = ((q - x.val : ℕ) : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub hx_lt.le]
    field_simp [hqR_pos.ne']
  rw [hsub, Nat.cast_min, min_div_div_right hqR_pos.le]

/-- Single-block bound for the Dirichlet-approximation sum over a length-`q` block. -/
private lemma sum_block_min_inv_circDist_le {ξ : ℝ} {a : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    {M : ℝ} (hM : 0 ≤ M) (h₀ : ℤ) :
    ∑ r ∈ Finset.range q,
      min M (if circDist (ξ * ((h₀ + (r : ℤ) : ℤ) : ℝ)) = 0 then M
        else 1 / (2 * circDist (ξ * ((h₀ + (r : ℤ) : ℤ) : ℝ)))) ≤
      4 * (M + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let δ : ℝ := ξ - (a : ℝ) / (q : ℝ)
  have hδ : |δ| ≤ 1 / (q : ℝ) ^ 2 := happrox
  let β : ℝ := ξ * (h₀ : ℝ)
  let b : ℤ := round ((q : ℝ) * β)
  let ε : ℝ := (q : ℝ) * β - (b : ℝ)
  have hε : |ε| ≤ 1 / 2 := abs_sub_round _
  let f : ℤ → ℝ := fun h =>
    min M (if circDist (ξ * (h : ℝ)) = 0 then M else 1 / (2 * circDist (ξ * (h : ℝ))))
  have hf_le_M : ∀ h : ℤ, f h ≤ M := fun h => min_le_left _ _
  -- Bijection `φ : Fin q ≃ ZMod q`, `r ↦ (b + a * r : ZMod q)`.
  have ha_unit : IsUnit (a : ZMod q) :=
    (ZMod.coe_int_isUnit_iff_isCoprime a q).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop.symm))
  let φ_fun : Fin q → ZMod q := fun r => ((b + a * (r.val : ℤ) : ℤ) : ZMod q)
  have hφ_inj : Function.Injective φ_fun := by
    intro r₁ r₂ heq
    dsimp only [φ_fun] at heq
    push_cast at heq
    have hmul : (a : ZMod q) * ((r₁.val : ℕ) : ZMod q) = (a : ZMod q) * ((r₂.val : ℕ) : ZMod q) := by
      exact add_left_cancel heq
    have hcast : ((r₁.val : ℕ) : ZMod q) = ((r₂.val : ℕ) : ZMod q) := ha_unit.mul_left_cancel hmul
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt r₁.isLt, ZMod.val_natCast_of_lt r₂.isLt] at hval
    exact Fin.ext hval
  have hφ_bij : Function.Bijective φ_fun :=
    (Fintype.bijective_iff_injective_and_card φ_fun).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, ZMod.card]⟩
  let e : Fin q ≃ ZMod q := Equiv.ofBijective φ_fun hφ_bij
  -- Bound `f(h₀ + r)` in terms of `s(e r) = min (e r).val (q - (e r).val)`.
  let g : ZMod q → ℝ := fun x =>
    if min x.val (q - x.val) ≤ 1 then M else 2 * (q : ℝ) / ((min x.val (q - x.val) : ℕ) : ℝ)
  have hterm_le : ∀ r : Fin q, f (h₀ + (r.val : ℤ)) ≤ g (e r) := by
    intro r
    dsimp only [g]
    split_ifs with hs
    · exact hf_le_M _
    · push Not at hs
      have hs2 : 2 ≤ min (e r).val (q - (e r).val) := hs
      have hdecomp : ξ * ((h₀ + (r.val : ℤ) : ℤ) : ℝ) =
          (((b + a * (r.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) + (ε / (q : ℝ) + δ * (r.val : ℝ)) := by
        dsimp only [δ, β, ε]
        push_cast
        field_simp [hqR_pos.ne']
        ring
      have herr : |ε / (q : ℝ) + δ * (r.val : ℝ)| ≤ 3 / (2 * (q : ℝ)) := by
        have hr_le : (r.val : ℝ) ≤ (q : ℝ) := by exact_mod_cast r.isLt.le
        have h1 : |ε / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
          rw [abs_div, abs_of_pos hqR_pos]
          calc |ε| / (q : ℝ) ≤ (1 / 2) / (q : ℝ) := div_le_div_of_nonneg_right hε hqR_pos.le
            _ = 1 / (2 * (q : ℝ)) := by ring
        have h2 : |δ * (r.val : ℝ)| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.val)]
          calc |δ| * (r.val : ℝ) ≤ (1 / (q : ℝ) ^ 2) * (q : ℝ) :=
                mul_le_mul hδ hr_le (Nat.cast_nonneg _) (by positivity)
            _ = 1 / (q : ℝ) := by field_simp [hqR_pos.ne']
        calc |ε / (q : ℝ) + δ * (r.val : ℝ)|
            ≤ |ε / (q : ℝ)| + |δ * (r.val : ℝ)| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add h1 h2
          _ = 3 / (2 * (q : ℝ)) := by ring
      have hcd_rat : circDist (((b + a * (r.val : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          ((min (e r).val (q - (e r).val) : ℕ) : ℝ) / (q : ℝ) := by
        simpa [e, φ_fun] using circDist_int_div_nat (q := q) (b + a * (r.val : ℤ))
      have hcd_lo : ((min (e r).val (q - (e r).val) : ℕ) : ℝ) / (4 * (q : ℝ)) ≤
          circDist (ξ * ((h₀ + (r.val : ℤ) : ℤ) : ℝ)) := by
        rw [hdecomp]
        have hrev := circDist_sub_le_abs (((b + a * (r.val : ℤ) : ℤ) : ℝ) / (q : ℝ))
          (ε / (q : ℝ) + δ * (r.val : ℝ))
        rw [hcd_rat] at hrev
        have hsR : (2 : ℝ) ≤ ((min (e r).val (q - (e r).val) : ℕ) : ℝ) := by exact_mod_cast hs2
        have hnum : ((min (e r).val (q - (e r).val) : ℕ) : ℝ) / (4 * (q : ℝ)) ≤
            ((min (e r).val (q - (e r).val) : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          rw [div_sub_div _ _ hqR_pos.ne' (by positivity)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hs_pos : (0 : ℝ) < ((min (e r).val (q - (e r).val) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < min (e r).val (q - (e r).val) by omega)
      have hcd_pos : 0 < circDist (ξ * ((h₀ + (r.val : ℤ) : ℤ) : ℝ)) :=
        lt_of_lt_of_le (by positivity) hcd_lo
      dsimp only [f]
      simp only [hcd_pos.ne', ↓reduceIte]
      calc min M (1 / (2 * circDist (ξ * ((h₀ + (r.val : ℤ) : ℤ) : ℝ))))
          ≤ 1 / (2 * circDist (ξ * ((h₀ + (r.val : ℤ) : ℤ) : ℝ))) := min_le_right _ _
        _ ≤ 1 / (2 * (((min (e r).val (q - (e r).val) : ℕ) : ℝ) / (4 * (q : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 2 * (q : ℝ) / ((min (e r).val (q - (e r).val) : ℕ) : ℝ) := by
            field_simp [hqR_pos.ne', hs_pos.ne']
            ring
  -- Change summation from `Finset.range q` to `Fin q` and then via `e` to `ZMod q`.
  have hsum_eq : ∑ r ∈ Finset.range q, f (h₀ + (r : ℤ)) = ∑ r : Fin q, f (h₀ + (r.val : ℤ)) :=
    (Fin.sum_univ_eq_sum_range (fun r : ℕ => f (h₀ + (r : ℤ))) q).symm
  rw [hsum_eq]
  have hsum_le_g : ∑ r : Fin q, f (h₀ + (r.val : ℤ)) ≤ ∑ x : ZMod q, g x := by
    calc ∑ r : Fin q, f (h₀ + (r.val : ℤ))
        ≤ ∑ r : Fin q, g (e r) := Finset.sum_le_sum fun r _ => hterm_le r
      _ = ∑ x : ZMod q, g x := Fintype.sum_equiv e _ _ (fun _ => rfl)
  -- Split `∑ x : ZMod q, g x` into `min ≤ 1` (at most 3 elements) and `min ≥ 2` (two harmonic halves).
  let S_small : Finset (ZMod q) := Finset.univ.filter fun x : ZMod q => min x.val (q - x.val) ≤ 1
  let S_lo : Finset (ZMod q) :=
    Finset.univ.filter fun x : ZMod q => 2 ≤ x.val ∧ x.val ≤ q / 2
  let S_hi : Finset (ZMod q) :=
    Finset.univ.filter fun x : ZMod q => q / 2 < x.val ∧ x.val + 2 ≤ q
  have hcover : ∀ x : ZMod q, x ∈ S_small ∨ x ∈ S_lo ∨ x ∈ S_hi := by
    intro x
    have hx := x.val_lt
    simp only [S_small, S_lo, S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hg_nonneg : ∀ x : ZMod q, 0 ≤ g x := by
    intro x; dsimp only [g]; split_ifs <;> positivity
  have hsum_union_le : ∀ s t : Finset (ZMod q),
      ∑ x ∈ s ∪ t, g x ≤ (∑ x ∈ s, g x) + ∑ x ∈ t, g x := by
    intro s t
    have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
    have h2 : 0 ≤ ∑ x ∈ s ∩ t, g x := Finset.sum_nonneg fun x _ => hg_nonneg x
    linarith
  have hsum_split : ∑ x : ZMod q, g x ≤
      (∑ x ∈ S_small, g x) + (∑ x ∈ S_lo, g x) + (∑ x ∈ S_hi, g x) := by
    have hunion : (Finset.univ : Finset (ZMod q)) ⊆ S_small ∪ (S_lo ∪ S_hi) := by
      intro x _
      simp only [Finset.mem_union]
      exact hcover x
    calc ∑ x : ZMod q, g x
        ≤ ∑ x ∈ S_small ∪ (S_lo ∪ S_hi), g x :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion (fun x _ _ => hg_nonneg x)
      _ ≤ (∑ x ∈ S_small, g x) + ∑ x ∈ S_lo ∪ S_hi, g x := hsum_union_le _ _
      _ ≤ (∑ x ∈ S_small, g x) + ((∑ x ∈ S_lo, g x) + ∑ x ∈ S_hi, g x) :=
          add_le_add le_rfl (hsum_union_le _ _)
      _ = (∑ x ∈ S_small, g x) + (∑ x ∈ S_lo, g x) + ∑ x ∈ S_hi, g x := by ring
  -- Bound `S_small`: subset of `{0, 1, -1}`, hence cardinality `≤ 3`.
  have hsmall_card : S_small.card ≤ 3 := by
    have hsub : S_small ⊆ ({0, 1, -1} : Finset (ZMod q)) := by
      intro x hx
      have hmin : min x.val (q - x.val) ≤ 1 := (Finset.mem_filter.mp hx).2
      have hxlt : x.val < q := x.val_lt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val + 1 = q := by omega
      rcases hcases with h0 | h1 | hq1
      · left; rw [← ZMod.natCast_zmod_val x, h0]; simp
      · right; left; rw [← ZMod.natCast_zmod_val x, h1]; simp
      · right; right
        have hcast : ((x.val + 1 : ℕ) : ZMod q) = 0 := by rw [hq1]; simp
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hcast
        exact eq_neg_of_add_eq_zero_left hcast
    calc S_small.card ≤ ({0, 1, -1} : Finset (ZMod q)).card := Finset.card_le_card hsub
      _ ≤ 3 := by
        calc ({0, 1, -1} : Finset (ZMod q)).card
            ≤ ({1, -1} : Finset (ZMod q)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({-1} : Finset (ZMod q)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
  have hsum_small : ∑ x ∈ S_small, g x ≤ 3 * M := by
    have h1 : ∑ x ∈ S_small, g x = ∑ _x ∈ S_small, M := by
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [g]
      have hle := (Finset.mem_filter.mp hx).2
      simp only [hle, ↓reduceIte]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hcardR : (S_small.card : ℝ) ≤ 3 := by exact_mod_cast hsmall_card
    exact mul_le_mul_of_nonneg_right hcardR hM
  -- Bound `S_lo`: `x ↦ x.val` injects into `Icc 2 (q / 2)`.
  let hterm : ℕ → ℝ := fun k => 2 * (q : ℝ) * ((1 : ℝ) / (k : ℝ))
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ hterm k := fun k => by dsimp only [hterm]; positivity
  have hsum_lo : ∑ x ∈ S_lo, g x ≤ 2 * (q : ℝ) * ∑ k ∈ Finset.Icc 2 (q / 2), (1 : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    have hmap : ∑ x ∈ S_lo, g x = ∑ x ∈ S_lo, hterm x.val := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have ⟨h2, hle⟩ := (Finset.mem_filter.mp hx).2
      have hmin : min x.val (q - x.val) = x.val := by omega
      have hnot : ¬ x.val ≤ 1 := by omega
      dsimp only [g, hterm]
      rw [hmin]
      simp only [hnot, ↓reduceIte]
      ring
    rw [hmap]
    have hinj : Set.InjOn ZMod.val (S_lo : Set (ZMod q)) :=
      fun x _ y _ h => ZMod.val_injective q h
    have himg_sub : S_lo.image ZMod.val ⊆ Finset.Icc 2 (q / 2) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have ⟨h2, hle⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_Icc.mpr ⟨h2, hle⟩
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun k _ _ => hterm_nonneg k)
  -- Bound `S_hi`: `x ↦ q - x.val` injects into `Icc 2 (q / 2)`.
  have hsum_hi : ∑ x ∈ S_hi, g x ≤ 2 * (q : ℝ) * ∑ k ∈ Finset.Icc 2 (q / 2), (1 : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    have hmap : ∑ x ∈ S_hi, g x = ∑ x ∈ S_hi, hterm (q - x.val) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have ⟨hgt, hle⟩ := (Finset.mem_filter.mp hx).2
      have hmin : min x.val (q - x.val) = q - x.val := by omega
      have hnot : ¬ q - x.val ≤ 1 := by omega
      dsimp only [g, hterm]
      rw [hmin]
      simp only [hnot, ↓reduceIte]
      ring
    rw [hmap]
    have hinj : Set.InjOn (fun x : ZMod q => q - x.val) (S_hi : Set (ZMod q)) := by
      intro x _ y _ h
      dsimp only at h
      have hxlt := x.val_lt
      have hylt := y.val_lt
      exact ZMod.val_injective q (by omega)
    have himg_sub : S_hi.image (fun x : ZMod q => q - x.val) ⊆ Finset.Icc 2 (q / 2) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      have ⟨hgt, hle⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_Icc.mpr (by omega)
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun k _ _ => hterm_nonneg k)
  have hharm : ∑ k ∈ Finset.Icc 2 (q / 2), (1 : ℝ) / (k : ℝ) ≤ Real.log (q : ℝ) := by
    by_cases hq2 : q / 2 = 0
    · rw [hq2]
      have hempty : Finset.Icc 2 0 = ∅ := by simp
      rw [hempty, Finset.sum_empty]
      exact Real.log_nonneg (by exact_mod_cast hq)
    · have h1 : 1 ≤ q / 2 := by omega
      have hle_q : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.div_le_self q 2
      have hpos_half : (0 : ℝ) < ((q / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      exact le_trans (sum_inv_Icc_le_log (q / 2) h1) (Real.log_le_log hpos_half hle_q)
  have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  calc ∑ r : Fin q, f (h₀ + (r.val : ℤ))
      ≤ ∑ x : ZMod q, g x := hsum_le_g
    _ ≤ (∑ x ∈ S_small, g x) + (∑ x ∈ S_lo, g x) + ∑ x ∈ S_hi, g x := hsum_split
    _ ≤ 3 * M + 2 * (q : ℝ) * Real.log (q : ℝ) + 2 * (q : ℝ) * Real.log (q : ℝ) := by
        have hlo' := le_trans hsum_lo (mul_le_mul_of_nonneg_left hharm (by positivity))
        have hhi' := le_trans hsum_hi (mul_le_mul_of_nonneg_left hharm (by positivity))
        linarith
    _ ≤ 4 * (M + (q : ℝ) * (1 + Real.log (q : ℝ))) := by nlinarith

/-- **Dirichlet-Approximation Sum Bound**:
If `|ξ - a / q| ≤ 1 / q²` with `gcd(|a|, q) = 1` and `q ≥ 1`, then for any `H : ℕ` and `M ≥ 0`:
`∑_{h = -H}^H min(M, (if ‖ξ h‖ = 0 then M else 1 / (2 ‖ξ h‖))) ≤ 8 (H / q + 1) (M + q (1 + log q))`. -/
theorem sum_min_inv_circDist_le {ξ : ℝ} {a : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (H : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      min M (if circDist (ξ * (h : ℝ)) = 0 then M else 1 / (2 * circDist (ξ * (h : ℝ)))) ≤
      8 * ((H : ℝ) / (q : ℝ) + 1) * (M + (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let f : ℤ → ℝ := fun h =>
    min M (if circDist (ξ * (h : ℝ)) = 0 then M else 1 / (2 * circDist (ξ * (h : ℝ))))
  have hf_nonneg : ∀ h : ℤ, 0 ≤ f h := by
    intro h; dsimp only [f]; split_ifs
    · exact le_min hM hM
    · exact le_min hM (by positivity [circDist_nonneg (ξ * (h : ℝ))])
  let K : ℕ := (2 * H) / q + 1
  let blocks : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range q
  let ψ : ℕ × ℕ → ℤ := fun p => -(H : ℤ) + ((p.1 * q + p.2 : ℕ) : ℤ)
  have hψ_inj : Set.InjOn ψ (blocks : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hr₁ : p₁.2 < q := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have hr₂ : p₂.2 < q := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have hnat : p₁.1 * q + p₁.2 = p₂.1 * q + p₂.2 := by
      dsimp only [ψ] at heq
      omega
    have hmod : p₁.2 = p₂.2 := by
      have h1 : (p₁.1 * q + p₁.2) % q = p₁.2 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
      have h2 : (p₂.1 * q + p₂.2) % q = p₂.2 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
      rw [← h1, hnat, h2]
    have hdiv : p₁.1 = p₂.1 := by
      have hmul : p₁.1 * q = p₂.1 * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
    exact Prod.ext hdiv hmod
  have hsub : Finset.Icc (-(H : ℤ)) (H : ℤ) ⊆ blocks.image ψ := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    let n : ℕ := (h + (H : ℤ)).toNat
    have hn_le : n ≤ 2 * H := by dsimp only [n]; omega
    have hn_lt : n < K * q := by
      dsimp only [K]
      have hdm := Nat.div_add_mod (2 * H) q
      have hmod := Nat.mod_lt (2 * H) hq_pos
      nlinarith
    have hdiv_lt : n / q < K := (Nat.div_lt_iff_lt_mul hq_pos).mpr hn_lt
    have hmod_lt : n % q < q := Nat.mod_lt n hq_pos
    refine Finset.mem_image.mpr ⟨(n / q, n % q),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hdiv_lt, Finset.mem_range.mpr hmod_lt⟩, ?_⟩
    dsimp only [ψ]
    have hdm : n / q * q + n % q = n := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod n q
    rw [hdm]
    dsimp only [n]
    omega
  have hsum_le : ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f h ≤
      ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range q, f ((-(H : ℤ) + ((j * q : ℕ) : ℤ)) + (r : ℤ)) := by
    calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f h
        ≤ ∑ h ∈ blocks.image ψ, f h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hf_nonneg h)
      _ = ∑ p ∈ blocks, f (ψ p) := Finset.sum_image hψ_inj
      _ = ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range q, f (ψ (j, r)) := Finset.sum_product _ _ _
      _ = ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range q,
            f ((-(H : ℤ) + ((j * q : ℕ) : ℤ)) + (r : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
          dsimp only [ψ]; congr 1; push_cast; ring
  have hK_le : (K : ℝ) ≤ 2 * ((H : ℝ) / (q : ℝ) + 1) := by
    dsimp only [K]
    push_cast
    have hdiv : (((2 * H) / q : ℕ) : ℝ) ≤ (2 * (H : ℝ)) / (q : ℝ) := by
      have h1 : (((2 * H) / q : ℕ) : ℝ) * (q : ℝ) ≤ ((2 * H : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (2 * H) q
      rw [le_div_iff₀ hqR_pos]
      simpa [Nat.cast_mul] using h1
    linarith [show (2 * (H : ℝ)) / (q : ℝ) = 2 * ((H : ℝ) / (q : ℝ)) by ring]
  have hRHS_nonneg : 0 ≤ M + (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq)
    positivity
  calc ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f h
      ≤ ∑ j ∈ Finset.range K, ∑ r ∈ Finset.range q,
          f ((-(H : ℤ) + ((j * q : ℕ) : ℤ)) + (r : ℤ)) := hsum_le
    _ ≤ ∑ _j ∈ Finset.range K, (4 * (M + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
        Finset.sum_le_sum fun j _ =>
          sum_block_min_inv_circDist_le hq hcop happrox hM (-(H : ℤ) + ((j * q : ℕ) : ℤ))
    _ = (K : ℝ) * (4 * (M + (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((H : ℝ) / (q : ℝ) + 1)) * (4 * (M + (q : ℝ) * (1 + Real.log (q : ℝ)))) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 8 * ((H : ℝ) / (q : ℝ) + 1) * (M + (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring

/-- The 1D Fourier matrix `F_{k, l}(ξ) = exp(2πi ξ k l)`. -/
noncomputable def fourierMatrix (ξ : ℝ) (k l : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (k : ℂ) * (l : ℂ))

lemma fourierMatrix_eq_eReal (ξ : ℝ) (k l : ℤ) :
    fourierMatrix ξ k l = eReal (ξ * (k : ℝ) * (l : ℝ)) := by
  unfold fourierMatrix eReal
  congr 1; push_cast; ring

/-- **1D Toeplitz-Schur Exponential Sum Operator Bound**:
For `A, B ≥ 1`, `|ξ - a / q| ≤ 1 / q²` with `gcd(|a|, q) = 1` and `q ≥ 1`, and any `x : ℤ → ℂ`:
`∑_{k = -A}^A ‖∑_{l = -B}^B F_{k, l}(ξ) x_l‖² ≤ 48 (A B / q + A + B + q) (1 + log q) ∑_{l = -B}^B ‖x_l‖²`. -/
theorem toeplitz_schur_1d {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {ξ : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (x : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
      ‖∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), fourierMatrix ξ k l * x l‖ ^ 2 ≤
      48 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) *
        ∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖x l‖ ^ 2 := by
  let IA : Finset ℤ := Finset.Icc (-(A : ℤ)) (A : ℤ)
  let IB : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let I2B : Finset ℤ := Finset.Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  let M : ℝ := 2 * (A : ℝ) + 1
  let K : ℤ → ℝ := fun h =>
    min M (if circDist (ξ * (h : ℝ)) = 0 then M else 1 / (2 * circDist (ξ * (h : ℝ))))
  have hK_nonneg : ∀ h : ℤ, 0 ≤ K h := by
    intro h; dsimp only [K, M]; split_ifs
    · exact le_min (by positivity) (by positivity)
    · exact le_min (by positivity) (by positivity [circDist_nonneg (ξ * (h : ℝ))])
  -- Step 1: Expand `‖∑ l, F k l * x l‖² = ((∑ l, ...) * star (∑ l, ...)).re` and swap the `k`-sum.
  have hexpand : ∑ k ∈ IA, ‖∑ l ∈ IB, fourierMatrix ξ k l * x l‖ ^ 2 =
      (∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
        dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re := by
    have hnorm_sq : ∀ k ∈ IA,
        ‖∑ l ∈ IB, fourierMatrix ξ k l * x l‖ ^ 2 =
          (∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
            eReal (ξ * ((l₁ - l₂ : ℤ) : ℝ) * (k : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re := by
      intro k _
      have h1 : (‖∑ l ∈ IB, fourierMatrix ξ k l * x l‖ ^ 2 : ℝ) =
          ((∑ l ∈ IB, fourierMatrix ξ k l * x l) *
            starRingEnd ℂ (∑ l ∈ IB, fourierMatrix ξ k l * x l)).re := by
        rw [Complex.mul_conj']
        norm_cast
      rw [h1]
      congr 1
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      rw [map_mul, fourierMatrix_eq_eReal, fourierMatrix_eq_eReal, star_eReal]
      have hexp : eReal (ξ * (k : ℝ) * (l₁ : ℝ)) * eReal (-(ξ * (k : ℝ) * (l₂ : ℝ))) =
          eReal (ξ * ((l₁ - l₂ : ℤ) : ℝ) * (k : ℝ)) := by
        rw [← eReal_add]
        congr 1; push_cast; ring
      rw [← hexp]
      ring
    calc ∑ k ∈ IA, ‖∑ l ∈ IB, fourierMatrix ξ k l * x l‖ ^ 2
        = ∑ k ∈ IA, (∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
            eReal (ξ * ((l₁ - l₂ : ℤ) : ℝ) * (k : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re :=
          Finset.sum_congr rfl hnorm_sq
      _ = (∑ k ∈ IA, ∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
            eReal (ξ * ((l₁ - l₂ : ℤ) : ℝ) * (k : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re := by
          rw [Complex.re_sum]
      _ = (∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
            dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l₂ _ => ?_
          unfold dirichletSum
          rw [Finset.sum_mul, Finset.sum_mul]
  -- Step 2: Apply triangle inequality + Dirichlet kernel bound + AM-GM (Schur test).
  have hschur : ∑ k ∈ IA, ‖∑ l ∈ IB, fourierMatrix ξ k l * x l‖ ^ 2 ≤
      (∑ h ∈ I2B, K h) * ∑ l ∈ IB, ‖x l‖ ^ 2 := by
    rw [hexpand]
    have hre_le : (∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
        dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re ≤
        ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, K (l₁ - l₂) * ((‖x l₁‖ ^ 2 + ‖x l₂‖ ^ 2) / 2) := by
      calc (∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
              dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)).re
          ≤ ‖∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
              dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)‖ :=
            Complex.re_le_norm _
        _ ≤ ∑ l₁ ∈ IB, ‖∑ l₂ ∈ IB,
              dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ l₁ ∈ IB, ∑ l₂ ∈ IB,
              ‖dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ)) * x l₁ * starRingEnd ℂ (x l₂)‖ :=
            Finset.sum_le_sum fun l₁ _ => norm_sum_le _ _
        _ ≤ ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, K (l₁ - l₂) * ((‖x l₁‖ ^ 2 + ‖x l₂‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun l₂ _ => ?_
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            have hD := norm_dirichletSum_le_min A (ξ * ((l₁ - l₂ : ℤ) : ℝ))
            have hamgm : ‖x l₁‖ * ‖x l₂‖ ≤ (‖x l₁‖ ^ 2 + ‖x l₂‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖x l₁‖ - ‖x l₂‖)]
            calc ‖dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ))‖ * ‖x l₁‖ * ‖x l₂‖
                = ‖dirichletSum A (ξ * ((l₁ - l₂ : ℤ) : ℝ))‖ * (‖x l₁‖ * ‖x l₂‖) := by ring
              _ ≤ K (l₁ - l₂) * ((‖x l₁‖ ^ 2 + ‖x l₂‖ ^ 2) / 2) :=
                  mul_le_mul hD hamgm (by positivity) (hK_nonneg _)
    have hrow1 : ∀ l₁ ∈ IB, ∑ l₂ ∈ IB, K (l₁ - l₂) ≤ ∑ h ∈ I2B, K h := by
      intro l₁ hl₁
      have hinj : Set.InjOn (fun l₂ : ℤ => l₁ - l₂) (IB : Set ℤ) := by
        intro u _ v _ h; dsimp only at h; omega
      have hsub : IB.image (fun l₂ : ℤ => l₁ - l₂) ⊆ I2B := by
        intro h hh
        obtain ⟨l₂, hl₂, rfl⟩ := Finset.mem_image.mp hh
        have h1 := Finset.mem_Icc.mp hl₁
        have h2 := Finset.mem_Icc.mp hl₂
        exact Finset.mem_Icc.mpr (by omega)
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hK_nonneg h)
    have hrow2 : ∀ l₂ ∈ IB, ∑ l₁ ∈ IB, K (l₁ - l₂) ≤ ∑ h ∈ I2B, K h := by
      intro l₂ hl₂
      have hinj : Set.InjOn (fun l₁ : ℤ => l₁ - l₂) (IB : Set ℤ) := by
        intro u _ v _ h; dsimp only at h; omega
      have hsub : IB.image (fun l₁ : ℤ => l₁ - l₂) ⊆ I2B := by
        intro h hh
        obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hh
        have h1 := Finset.mem_Icc.mp hl₁
        have h2 := Finset.mem_Icc.mp hl₂
        exact Finset.mem_Icc.mpr (by omega)
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hK_nonneg h)
    have hsplit : ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, K (l₁ - l₂) * ((‖x l₁‖ ^ 2 + ‖x l₂‖ ^ 2) / 2) =
        (1 / 2 : ℝ) * (∑ l₁ ∈ IB, ‖x l₁‖ ^ 2 * ∑ l₂ ∈ IB, K (l₁ - l₂)) +
        (1 / 2 : ℝ) * (∑ l₂ ∈ IB, ‖x l₂‖ ^ 2 * ∑ l₁ ∈ IB, K (l₁ - l₂)) := by
      have hadd : ∀ l₁ l₂ : ℤ, K (l₁ - l₂) * ((‖x l₁‖ ^ 2 + ‖x l₂‖ ^ 2) / 2) =
          (1 / 2 : ℝ) * (‖x l₁‖ ^ 2 * K (l₁ - l₂)) + (1 / 2 : ℝ) * (‖x l₂‖ ^ 2 * K (l₁ - l₂)) := by
        intro l₁ l₂; ring
      simp_rw [hadd, Finset.sum_add_distrib]
      congr 1
      · calc ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, (1 / 2 : ℝ) * (‖x l₁‖ ^ 2 * K (l₁ - l₂))
            = (1 / 2 : ℝ) * ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, ‖x l₁‖ ^ 2 * K (l₁ - l₂) := by
              simp_rw [← Finset.mul_sum]
          _ = (1 / 2 : ℝ) * ∑ l₁ ∈ IB, ‖x l₁‖ ^ 2 * ∑ l₂ ∈ IB, K (l₁ - l₂) := by
              congr 1; refine Finset.sum_congr rfl fun l₁ _ => (Finset.mul_sum _ _ _).symm
      · calc ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, (1 / 2 : ℝ) * (‖x l₂‖ ^ 2 * K (l₁ - l₂))
            = (1 / 2 : ℝ) * ∑ l₁ ∈ IB, ∑ l₂ ∈ IB, ‖x l₂‖ ^ 2 * K (l₁ - l₂) := by
              simp_rw [← Finset.mul_sum]
          _ = (1 / 2 : ℝ) * ∑ l₂ ∈ IB, ∑ l₁ ∈ IB, ‖x l₂‖ ^ 2 * K (l₁ - l₂) := by
              rw [Finset.sum_comm]
          _ = (1 / 2 : ℝ) * ∑ l₂ ∈ IB, ‖x l₂‖ ^ 2 * ∑ l₁ ∈ IB, K (l₁ - l₂) := by
              congr 1; refine Finset.sum_congr rfl fun l₂ _ => (Finset.mul_sum _ _ _).symm
    have hpart1 : ∑ l₁ ∈ IB, ‖x l₁‖ ^ 2 * ∑ l₂ ∈ IB, K (l₁ - l₂) ≤
        (∑ h ∈ I2B, K h) * ∑ l ∈ IB, ‖x l‖ ^ 2 := by
      calc ∑ l₁ ∈ IB, ‖x l₁‖ ^ 2 * ∑ l₂ ∈ IB, K (l₁ - l₂)
          ≤ ∑ l₁ ∈ IB, ‖x l₁‖ ^ 2 * ∑ h ∈ I2B, K h :=
            Finset.sum_le_sum fun l₁ hl₁ => mul_le_mul_of_nonneg_left (hrow1 l₁ hl₁) (sq_nonneg _)
        _ = (∑ h ∈ I2B, K h) * ∑ l ∈ IB, ‖x l‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    have hpart2 : ∑ l₂ ∈ IB, ‖x l₂‖ ^ 2 * ∑ l₁ ∈ IB, K (l₁ - l₂) ≤
        (∑ h ∈ I2B, K h) * ∑ l ∈ IB, ‖x l‖ ^ 2 := by
      calc ∑ l₂ ∈ IB, ‖x l₂‖ ^ 2 * ∑ l₁ ∈ IB, K (l₁ - l₂)
          ≤ ∑ l₂ ∈ IB, ‖x l₂‖ ^ 2 * ∑ h ∈ I2B, K h :=
            Finset.sum_le_sum fun l₂ hl₂ => mul_le_mul_of_nonneg_left (hrow2 l₂ hl₂) (sq_nonneg _)
        _ = (∑ h ∈ I2B, K h) * ∑ l ∈ IB, ‖x l‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    linarith
  -- Step 3: Apply `sum_min_inv_circDist_le` with `H = 2 * B`, `M = 2 * A + 1`.
  have hKsum : ∑ h ∈ I2B, K h ≤
      48 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
    have hD := sum_min_inv_circDist_le hq hcop happrox (2 * B) (show 0 ≤ M by dsimp only [M]; positivity)
    have hAR : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
    have hM_le : M ≤ 3 * (A : ℝ) := by dsimp only [M]; linarith
    have hfactor1 : M + (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
        (3 * (A : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) := by
      nlinarith
    have hfactor2 : (((2 * B : ℕ) : ℝ) / (q : ℝ) + 1) * (3 * (A : ℝ) + (q : ℝ)) ≤
        6 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ)) := by
      push_cast
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      have hid : (2 * (B : ℝ) / (q : ℝ) + 1) * (3 * (A : ℝ) + (q : ℝ)) =
          6 * ((A : ℝ) * (B : ℝ) / (q : ℝ)) + 3 * (A : ℝ) + 2 * (B : ℝ) + (q : ℝ) := by
        field_simp [hq_ne]; ring
      rw [hid]
      have hdiv_nonneg : 0 ≤ (A : ℝ) * (B : ℝ) / (q : ℝ) := by positivity
      linarith
    calc ∑ h ∈ I2B, K h
        ≤ 8 * (((2 * B : ℕ) : ℝ) / (q : ℝ) + 1) * (M + (q : ℝ) * (1 + Real.log (q : ℝ))) := hD
      _ ≤ 8 * (((2 * B : ℕ) : ℝ) / (q : ℝ) + 1) *
            ((3 * (A : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ))) := by
          gcongr
      _ = 8 * ((((2 * B : ℕ) : ℝ) / (q : ℝ) + 1) * (3 * (A : ℝ) + (q : ℝ))) *
            (1 + Real.log (q : ℝ)) := by ring
      _ ≤ 8 * (6 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ))) *
            (1 + Real.log (q : ℝ)) := by
          gcongr
      _ = 48 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ)) *
            (1 + Real.log (q : ℝ)) := by ring
  calc ∑ k ∈ IA, ‖∑ l ∈ IB, fourierMatrix ξ k l * x l‖ ^ 2
      ≤ (∑ h ∈ I2B, K h) * ∑ l ∈ IB, ‖x l‖ ^ 2 := hschur
    _ ≤ 48 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ)) *
          (1 + Real.log (q : ℝ)) * ∑ l ∈ IB, ‖x l‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hKsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Negated-frequency corollary of `toeplitz_schur_1d` for `F_{k, l}(-ξ)`. -/
lemma toeplitz_schur_1d_neg {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {ξ : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (x : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(A : ℤ)) (A : ℤ),
      ‖∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), fourierMatrix (-ξ) k l * x l‖ ^ 2 ≤
      48 * ((A : ℝ) * (B : ℝ) / (q : ℝ) + (A : ℝ) + (B : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ)) *
        ∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖x l‖ ^ 2 := by
  have hcop' : Nat.Coprime (-a).natAbs q := by simpa [Int.natAbs_neg] using hcop
  have happrox' : |-ξ - ((-a : ℤ) : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    have heq : -ξ - ((-a : ℤ) : ℝ) / (q : ℝ) = -(ξ - (a : ℝ) / (q : ℝ)) := by push_cast; ring
    rw [heq, abs_neg]
    exact happrox
  exact toeplitz_schur_1d hA hB hq hcop' happrox' x

/-! ## Section 4: 2D Tensor Product Norm & `unlink-min` Operator Bound -/

/-- **General Finite-Dimensional Tensor-Product Operator Norm Bound (Lossless)**:
If `‖T₁ u‖² ≤ M₁² ‖u‖²` and `‖T₂ v‖² ≤ M₂² ‖v‖²`, then the tensor operator
`(T₁ ⊗ T₂)(x)(i₁, i₂) = ∑ j₁ j₂, T₁ i₁ j₁ * T₂ i₂ j₂ * x j₁ j₂` satisfies
`‖(T₁ ⊗ T₂) x‖² ≤ M₁² * M₂² * ‖x‖²` with zero square-root loss. -/
theorem tensor_operator_norm_le {α₁ β₁ α₂ β₂ : Type*}
    (I₁ : Finset α₁) (J₁ : Finset β₁) (I₂ : Finset α₂) (J₂ : Finset β₂)
    (T₁ : α₁ → β₁ → ℂ) (T₂ : α₂ → β₂ → ℂ) (M₁ M₂ : ℝ)
    (hT₁ : ∀ u : β₁ → ℂ,
      ∑ i₁ ∈ I₁, ‖∑ j₁ ∈ J₁, T₁ i₁ j₁ * u j₁‖ ^ 2 ≤ M₁ ^ 2 * ∑ j₁ ∈ J₁, ‖u j₁‖ ^ 2)
    (hT₂ : ∀ v : β₂ → ℂ,
      ∑ i₂ ∈ I₂, ‖∑ j₂ ∈ J₂, T₂ i₂ j₂ * v j₂‖ ^ 2 ≤ M₂ ^ 2 * ∑ j₂ ∈ J₂, ‖v j₂‖ ^ 2)
    (x : β₁ → β₂ → ℂ) :
    ∑ i₁ ∈ I₁, ∑ i₂ ∈ I₂,
      ‖∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, T₁ i₁ j₁ * T₂ i₂ j₂ * x j₁ j₂‖ ^ 2 ≤
      M₁ ^ 2 * M₂ ^ 2 * ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ‖x j₁ j₂‖ ^ 2 := by
  let y : β₁ → α₂ → ℂ := fun j₁ i₂ => ∑ j₂ ∈ J₂, T₂ i₂ j₂ * x j₁ j₂
  have hfactor : ∀ i₁ i₂,
      ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, T₁ i₁ j₁ * T₂ i₂ j₂ * x j₁ j₂ =
        ∑ j₁ ∈ J₁, T₁ i₁ j₁ * y j₁ i₂ := by
    intro i₁ i₂
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    dsimp only [y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => by ring
  simp_rw [hfactor]
  calc ∑ i₁ ∈ I₁, ∑ i₂ ∈ I₂, ‖∑ j₁ ∈ J₁, T₁ i₁ j₁ * y j₁ i₂‖ ^ 2
      = ∑ i₂ ∈ I₂, ∑ i₁ ∈ I₁, ‖∑ j₁ ∈ J₁, T₁ i₁ j₁ * y j₁ i₂‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i₂ ∈ I₂, (M₁ ^ 2 * ∑ j₁ ∈ J₁, ‖y j₁ i₂‖ ^ 2) :=
        Finset.sum_le_sum fun i₂ _ => hT₁ (fun j₁ => y j₁ i₂)
    _ = M₁ ^ 2 * ∑ i₂ ∈ I₂, ∑ j₁ ∈ J₁, ‖y j₁ i₂‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M₁ ^ 2 * ∑ j₁ ∈ J₁, ∑ i₂ ∈ I₂, ‖∑ j₂ ∈ J₂, T₂ i₂ j₂ * x j₁ j₂‖ ^ 2 := by
        rw [Finset.sum_comm]
    _ ≤ M₁ ^ 2 * ∑ j₁ ∈ J₁, (M₂ ^ 2 * ∑ j₂ ∈ J₂, ‖x j₁ j₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j₁ _ => hT₂ (fun j₂ => x j₁ j₂)) (sq_nonneg M₁)
    _ = M₁ ^ 2 * M₂ ^ 2 * ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ‖x j₁ j₂‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]

/-- Product-Finset variant of `tensor_operator_norm_le`. -/
lemma tensor_operator_norm_le_prod {α₁ β₁ α₂ β₂ : Type*}
    (I₁ : Finset α₁) (J₁ : Finset β₁) (I₂ : Finset α₂) (J₂ : Finset β₂)
    (T₁ : α₁ → β₁ → ℂ) (T₂ : α₂ → β₂ → ℂ) (M₁ M₂ : ℝ)
    (hT₁ : ∀ u : β₁ → ℂ,
      ∑ i₁ ∈ I₁, ‖∑ j₁ ∈ J₁, T₁ i₁ j₁ * u j₁‖ ^ 2 ≤ M₁ ^ 2 * ∑ j₁ ∈ J₁, ‖u j₁‖ ^ 2)
    (hT₂ : ∀ v : β₂ → ℂ,
      ∑ i₂ ∈ I₂, ‖∑ j₂ ∈ J₂, T₂ i₂ j₂ * v j₂‖ ^ 2 ≤ M₂ ^ 2 * ∑ j₂ ∈ J₂, ‖v j₂‖ ^ 2)
    (x : β₁ × β₂ → ℂ) :
    ∑ i ∈ I₁ ×ˢ I₂, ‖∑ j ∈ J₁ ×ˢ J₂, T₁ i.1 j.1 * T₂ i.2 j.2 * x j‖ ^ 2 ≤
      M₁ ^ 2 * M₂ ^ 2 * ∑ j ∈ J₁ ×ˢ J₂, ‖x j‖ ^ 2 := by
  rw [Finset.sum_product, Finset.sum_product]
  simp_rw [Finset.sum_product]
  exact tensor_operator_norm_le I₁ J₁ I₂ J₂ T₁ T₂ M₁ M₂ hT₁ hT₂ (fun j₁ j₂ => x (j₁, j₂))

/-- Normalized 2D determinant Fourier kernel `K_d(ξ)_{k, l} = (1 / Y) * e(ξ * det2 k l)`. -/
noncomputable def unlinkDetKernel (Y ξ : ℝ) (k l : Vec2) : ℂ :=
  (1 / (Y : ℂ)) * eReal (ξ * (det2 k l : ℝ))

/-- **Unlink-Min 2D Determinant Kernel Operator Bound (given rational approximation `a / q`)**:
For `Y ≥ 16`, reduced box `[-A', A'] × [-B', B']` satisfying `A' B' ≤ C_box Y` and
`A', B' ≤ C_box Y^{9/10}` (`C_box ≥ 1`), and `|ξ - a / q| ≤ 1 / q²` with `gcd(|a|, q) = 1`,
`1 ≤ q ≤ Y`:
`‖K_d(ξ) x‖₂² ≤ (96 C_box (1/q + Y^{-1/10} + q/Y) (1 + log Y))² * ‖x‖₂²`. -/
theorem unlink_min_kernel_bound {Y C_box ξ : ℝ} {A' B' q : ℕ} {a : ℤ}
    (hY : 16 ≤ Y) (hC_box : 1 ≤ C_box) (hA' : 1 ≤ A') (hB' : 1 ≤ B')
    (hAB : (A' : ℝ) * (B' : ℝ) ≤ C_box * Y)
    (hA_le : (A' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hB_le : (B' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hq : 1 ≤ q) (hqY : (q : ℝ) ≤ Y) (hcop : Nat.Coprime a.natAbs q)
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (x : Vec2 → ℂ) :
    let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
    ∑ k ∈ R_box, ‖∑ l ∈ R_box, unlinkDetKernel Y ξ k l * x l‖ ^ 2 ≤
      (96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)) ^ 2 *
        ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
  have hYpos : 0 < Y := by linarith
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let IA : Finset ℤ := Finset.Icc (-(A' : ℤ)) (A' : ℤ)
  let IB : Finset ℤ := Finset.Icc (-(B' : ℤ)) (B' : ℤ)
  let Msq : ℝ :=
    48 * ((A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ)) * (1 + Real.log (q : ℝ))
  have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hMsq_nonneg : 0 ≤ Msq := by dsimp only [Msq]; positivity
  let M : ℝ := Real.sqrt Msq
  have hM_sq : M ^ 2 = Msq := Real.sq_sqrt hMsq_nonneg
  -- Tensor factors `T₁ = fourierMatrix ξ` (`IB → IA`) and `T₂ = fourierMatrix (-ξ)` (`IA → IB`).
  have hT₁ : ∀ u : ℤ → ℂ,
      ∑ k₁ ∈ IA, ‖∑ l₂ ∈ IB, fourierMatrix ξ k₁ l₂ * u l₂‖ ^ 2 ≤
        M ^ 2 * ∑ l₂ ∈ IB, ‖u l₂‖ ^ 2 := by
    rw [hM_sq]
    exact fun u => toeplitz_schur_1d hA' hB' hq hcop happrox u
  have hT₂ : ∀ v : ℤ → ℂ,
      ∑ k₂ ∈ IB, ‖∑ l₁ ∈ IA, fourierMatrix (-ξ) k₂ l₁ * v l₁‖ ^ 2 ≤
        M ^ 2 * ∑ l₁ ∈ IA, ‖v l₁‖ ^ 2 := by
    rw [hM_sq]
    intro v
    have h := toeplitz_schur_1d_neg hB' hA' hq hcop happrox v
    have heq : (B' : ℝ) * (A' : ℝ) / (q : ℝ) + (B' : ℝ) + (A' : ℝ) + (q : ℝ) =
        (A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ) := by ring
    rwa [heq] at h
  -- Rewrite the 2D determinant kernel as `(1 / Y) * (T₁ ⊗ T₂)` applied to `x_swap l₂ l₁ = x (l₁, l₂)`.
  have htensor := tensor_operator_norm_le IA IB IB IA (fourierMatrix ξ) (fourierMatrix (-ξ))
    M M hT₁ hT₂ (fun l₂ l₁ => x (l₁, l₂))
  have hnorm_sum : ∑ k ∈ IA ×ˢ IB, ‖∑ l ∈ IA ×ˢ IB, unlinkDetKernel Y ξ k l * x l‖ ^ 2 =
      (1 / Y ^ 2) * ∑ k₁ ∈ IA, ∑ k₂ ∈ IB,
        ‖∑ l₂ ∈ IB, ∑ l₁ ∈ IA, fourierMatrix ξ k₁ l₂ * fourierMatrix (-ξ) k₂ l₁ * x (l₁, l₂)‖ ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have hinner : ∑ l ∈ IA ×ˢ IB, unlinkDetKernel Y ξ (k₁, k₂) l * x l =
        (1 / (Y : ℂ)) *
          ∑ l₂ ∈ IB, ∑ l₁ ∈ IA, fourierMatrix ξ k₁ l₂ * fourierMatrix (-ξ) k₂ l₁ * x (l₁, l₂) := by
      rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      unfold unlinkDetKernel det2
      dsimp only
      rw [fourierMatrix_eq_eReal, fourierMatrix_eq_eReal, ← eReal_add]
      have harg : ξ * ((k₁ * l₂ - k₂ * l₁ : ℤ) : ℝ) =
          ξ * (k₁ : ℝ) * (l₂ : ℝ) + (-ξ) * (k₂ : ℝ) * (l₁ : ℝ) := by push_cast; ring
      rw [harg]
      ring
    rw [hinner, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hYpos, div_pow, one_pow]
  have hx_eq : ∑ l₂ ∈ IB, ∑ l₁ ∈ IA, ‖x (l₁, l₂)‖ ^ 2 = ∑ l ∈ IA ×ˢ IB, ‖x l‖ ^ 2 := by
    rw [Finset.sum_product, Finset.sum_comm]
  -- Bound `Msq / Y ≤ 96 * C_box * (1/q + Y^{-1/10} + q/Y) * (1 + log Y)`.
  have hMsq_div : Msq / Y ≤
      96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y) := by
    have hlog_le : 1 + Real.log (q : ℝ) ≤ 1 + Real.log Y := by
      linarith [Real.log_le_log hqR_pos hqY]
    have h1 : (A' : ℝ) * (B' : ℝ) / (q : ℝ) / Y ≤ C_box * (1 / (q : ℝ)) := by
      calc (A' : ℝ) * (B' : ℝ) / (q : ℝ) / Y
          = ((A' : ℝ) * (B' : ℝ) / Y) * (1 / (q : ℝ)) := by ring
        _ ≤ C_box * (1 / (q : ℝ)) := by
            gcongr
            exact (div_le_iff₀ hYpos).mpr hAB
    have hpow_div : Y ^ (9 / 10 : ℝ) / Y = Y ^ (-1 / 10 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hYpos]
      norm_num
    have h2 : (A' : ℝ) / Y ≤ C_box * Y ^ (-1 / 10 : ℝ) := by
      calc (A' : ℝ) / Y ≤ (C_box * Y ^ (9 / 10 : ℝ)) / Y :=
            div_le_div_of_nonneg_right hA_le hYpos.le
        _ = C_box * (Y ^ (9 / 10 : ℝ) / Y) := by ring
        _ = C_box * Y ^ (-1 / 10 : ℝ) := by rw [hpow_div]
    have h3 : (B' : ℝ) / Y ≤ C_box * Y ^ (-1 / 10 : ℝ) := by
      calc (B' : ℝ) / Y ≤ (C_box * Y ^ (9 / 10 : ℝ)) / Y :=
            div_le_div_of_nonneg_right hB_le hYpos.le
        _ = C_box * (Y ^ (9 / 10 : ℝ) / Y) := by ring
        _ = C_box * Y ^ (-1 / 10 : ℝ) := by rw [hpow_div]
    have h4 : (q : ℝ) / Y ≤ C_box * ((q : ℝ) / Y) := by
      have : 0 ≤ (q : ℝ) / Y := by positivity
      nlinarith
    have hsum_div : ((A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ)) / Y ≤
        2 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) := by
      have hdiv : ((A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ)) / Y =
          (A' : ℝ) * (B' : ℝ) / (q : ℝ) / Y + (A' : ℝ) / Y + (B' : ℝ) / Y + (q : ℝ) / Y := by ring
      rw [hdiv]
      have hC_pos : 0 ≤ C_box := by linarith
      have h1q : 0 ≤ 1 / (q : ℝ) := by positivity
      have hqY' : 0 ≤ (q : ℝ) / Y := by positivity
      nlinarith
    dsimp only [Msq]
    have hrearr : 48 * ((A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ)) *
        (1 + Real.log (q : ℝ)) / Y =
        48 * (((A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ)) / Y) *
          (1 + Real.log (q : ℝ)) := by ring
    rw [hrearr]
    calc 48 * (((A' : ℝ) * (B' : ℝ) / (q : ℝ) + (A' : ℝ) + (B' : ℝ) + (q : ℝ)) / Y) *
            (1 + Real.log (q : ℝ))
        ≤ 48 * (2 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y)) *
            (1 + Real.log Y) := by
          gcongr
      _ = 96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y) := by ring
  have hsq_bound : (1 / Y ^ 2) * (M ^ 2 * M ^ 2) ≤
      (96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)) ^ 2 := by
    rw [hM_sq]
    have heq : (1 / Y ^ 2) * (Msq * Msq) = (Msq / Y) ^ 2 := by ring
    rw [heq]
    have h0 : 0 ≤ Msq / Y := div_nonneg hMsq_nonneg hYpos.le
    nlinarith
  dsimp only
  rw [hnorm_sum]
  calc (1 / Y ^ 2) * ∑ k₁ ∈ IA, ∑ k₂ ∈ IB,
          ‖∑ l₂ ∈ IB, ∑ l₁ ∈ IA, fourierMatrix ξ k₁ l₂ * fourierMatrix (-ξ) k₂ l₁ * x (l₁, l₂)‖ ^ 2
      ≤ (1 / Y ^ 2) * (M ^ 2 * M ^ 2 * ∑ l₂ ∈ IB, ∑ l₁ ∈ IA, ‖x (l₁, l₂)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htensor (by positivity)
    _ = ((1 / Y ^ 2) * (M ^ 2 * M ^ 2)) * ∑ l ∈ IA ×ˢ IB, ‖x l‖ ^ 2 := by rw [hx_eq]; ring
    _ ≤ (96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)) ^ 2 *
          ∑ l ∈ IA ×ˢ IB, ‖x l‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_bound (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Minor-arc predicate at cutoff `Q₀ = L^{A₀}` and scale `Y`:
`ξ` is not approximated within `Q₀ / (q Y)` by any reduced fraction `a / q` with `1 ≤ q ≤ Q₀`. -/
def IsMinorArc (Q₀ Y ξ : ℝ) : Prop :=
  ∀ (a : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Q₀ → Nat.Coprime a.natAbs q →
    Q₀ / ((q : ℝ) * Y) < |ξ - (a : ℝ) / (q : ℝ)|

/-- **Dirichlet Approximation on Minor Arcs**:
For `1 ≤ Q₀ ≤ Y` and any minor-arc point `ξ` (`IsMinorArc Q₀ Y ξ`), there exists a reduced
fraction `a / q` with `Q₀ < q ≤ ⌊Y / Q₀⌋₊ ≤ ⌈Y / Q₀⌉₊`, `q ≤ Y`,
`|ξ - a / q| ≤ 1 / (q * ⌈Y / Q₀⌉₊) ≤ 1 / q²`, and `1 / q + q / Y ≤ 2 / Q₀`. -/
theorem dirichlet_minor_arc_approx {Q₀ Y ξ : ℝ} (hQ₀ : 1 ≤ Q₀) (hQ₀Y : Q₀ ≤ Y)
    (hminor : IsMinorArc Q₀ Y ξ) :
    ∃ (a : ℤ) (q : ℕ),
      1 ≤ q ∧
      Q₀ < (q : ℝ) ∧
      q ≤ ⌈Y / Q₀⌉₊ ∧
      (q : ℝ) ≤ Y ∧
      Nat.Coprime a.natAbs q ∧
      |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (⌈Y / Q₀⌉₊ : ℝ)) ∧
      |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 ∧
      1 / (q : ℝ) + (q : ℝ) / Y ≤ 2 / Q₀ := by
  have hQ₀_pos : 0 < Q₀ := by linarith
  have hY_pos : 0 < Y := by linarith
  have hrat_ge1 : 1 ≤ Y / Q₀ := (one_le_div hQ₀_pos).mpr hQ₀Y
  let n : ℕ := ⌊Y / Q₀⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr hrat_ge1
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hn_pos
  let a : ℤ := r.num
  let q : ℕ := r.den
  have hq1 : 1 ≤ q := r.pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hcop : Nat.Coprime a.natAbs q := r.reduced
  have hr_cast : (r : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def r
  rw [hr_cast] at hr_approx
  have hq_le_n : q ≤ n := hr_den
  have hq_le_YQ : (q : ℝ) ≤ Y / Q₀ :=
    le_trans (by exact_mod_cast hq_le_n) (Nat.floor_le (by positivity))
  have hq_le_ceil : q ≤ ⌈Y / Q₀⌉₊ :=
    Nat.le_of_lt_succ (by
      have : (q : ℝ) < (⌈Y / Q₀⌉₊ : ℝ) + 1 := by
        linarith [Nat.le_ceil (Y / Q₀)]
      exact_mod_cast this)
  have hq_le_Y : (q : ℝ) ≤ Y := by
    calc (q : ℝ) ≤ Y / Q₀ := hq_le_YQ
      _ ≤ Y / 1 := div_le_div_of_nonneg_left hY_pos.le (by norm_num) hQ₀
      _ = Y := div_one Y
  have hceil_le_n1 : (⌈Y / Q₀⌉₊ : ℝ) ≤ (n : ℝ) + 1 := by
    have hnat : ⌈Y / Q₀⌉₊ ≤ n + 1 :=
      Nat.ceil_le.mpr (by push_cast; exact le_of_lt (Nat.lt_floor_add_one (Y / Q₀)))
    exact_mod_cast hnat
  have hceil_pos : (0 : ℝ) < (⌈Y / Q₀⌉₊ : ℝ) := by
    have : 0 < ⌈Y / Q₀⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have happrox_ceil : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (⌈Y / Q₀⌉₊ : ℝ)) := by
    calc |ξ - (a : ℝ) / (q : ℝ)|
        ≤ 1 / (((n : ℝ) + 1) * (q : ℝ)) := hr_approx
      _ ≤ 1 / ((q : ℝ) * (⌈Y / Q₀⌉₊ : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
  have happrox_YQ : |ξ - (a : ℝ) / (q : ℝ)| ≤ Q₀ / ((q : ℝ) * Y) := by
    calc |ξ - (a : ℝ) / (q : ℝ)|
        ≤ 1 / ((q : ℝ) * (⌈Y / Q₀⌉₊ : ℝ)) := happrox_ceil
      _ ≤ 1 / ((q : ℝ) * (Y / Q₀)) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hqR_pos.le
      _ = Q₀ / ((q : ℝ) * Y) := by field_simp [hQ₀_pos.ne', hY_pos.ne', hqR_pos.ne']
  have happrox_q2 : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    calc |ξ - (a : ℝ) / (q : ℝ)|
        ≤ 1 / (((n : ℝ) + 1) * (q : ℝ)) := hr_approx
      _ ≤ 1 / (q : ℝ) ^ 2 := by
          apply one_div_le_one_div_of_le (by positivity)
          have hqn : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_le_n
          nlinarith
  have hQ₀_lt_q : Q₀ < (q : ℝ) := by
    by_contra hle
    push Not at hle
    have hgt := hminor a q hq1 hle hcop
    linarith
  have hsum_inv : 1 / (q : ℝ) + (q : ℝ) / Y ≤ 2 / Q₀ := by
    have h1 : 1 / (q : ℝ) ≤ 1 / Q₀ := one_div_le_one_div_of_le hQ₀_pos hQ₀_lt_q.le
    have h2 : (q : ℝ) / Y ≤ 1 / Q₀ := by
      calc (q : ℝ) / Y ≤ (Y / Q₀) / Y := div_le_div_of_nonneg_right hq_le_YQ hY_pos.le
        _ = 1 / Q₀ := by field_simp [hY_pos.ne', hQ₀_pos.ne']
    have h3 : 1 / Q₀ + 1 / Q₀ = 2 / Q₀ := by ring
    linarith
  exact ⟨a, q, hq1, hQ₀_lt_q, hq_le_ceil, hq_le_Y, hcop, happrox_ceil, happrox_q2, hsum_inv⟩

/-- **Combined `unlink-min` Minor-Arc Operator Bound**:
For `Y ≥ 16`, `L ≥ 2`, `A₀ > 0`, `β > 0`, `L^{A₀} ≤ Y`, `1 + log Y ≤ C_log * L^β`,
reduced box `[-A', A'] × [-B', B']` satisfying `A' B' ≤ C_box Y` and `A', B' ≤ C_box Y^{9/10}`,
and any minor-arc point `ξ` (`IsMinorArc (L ^ A₀) Y ξ`):
`‖K_d(ξ) x‖₂² ≤ (192 * C_box * (C_log * L^{β - A₀} + Y^{-1/10} * log Y))² * ‖x‖₂²`. -/
theorem unlink_min_operator_bound {Y L A₀ β C_box C_log ξ : ℝ} {A' B' : ℕ}
    (hY : 16 ≤ Y) (hL : 2 ≤ L) (hA₀ : 0 < A₀) (hC_box : 1 ≤ C_box)
    (hLQY : L ^ A₀ ≤ Y) (hlogY : 1 + Real.log Y ≤ C_log * L ^ β)
    (hA' : 1 ≤ A') (hB' : 1 ≤ B')
    (hAB : (A' : ℝ) * (B' : ℝ) ≤ C_box * Y)
    (hA_le : (A' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hB_le : (B' : ℝ) ≤ C_box * Y ^ (9 / 10 : ℝ))
    (hminor : IsMinorArc (L ^ A₀) Y ξ)
    (x : Vec2 → ℂ) :
    let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
    ∑ k ∈ R_box, ‖∑ l ∈ R_box, unlinkDetKernel Y ξ k l * x l‖ ^ 2 ≤
      (192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)) ^ 2 *
        ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := by linarith
  have hQ₀_ge1 : 1 ≤ L ^ A₀ := Real.one_le_rpow (by linarith) hA₀.le
  obtain ⟨a, q, hq1, _, _, hqY, hcop, _, happrox_q2, hsum_inv⟩ :=
    dirichlet_minor_arc_approx hQ₀_ge1 hLQY hminor
  have hker := unlink_min_kernel_bound hY hC_box hA' hB' hAB hA_le hB_le hq1 hqY hcop happrox_q2 x
  -- Since `Y ≥ 16 > e`, `1 < Real.log Y`, so `1 + Real.log Y ≤ 2 * Real.log Y`.
  have hlogY_gt1 : 1 ≤ Real.log Y := by
    have hexp : Real.exp 1 ≤ Y := le_trans (le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))) hY
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Y := Real.log_le_log (Real.exp_pos 1) hexp
  have h1logY_le : 1 + Real.log Y ≤ 2 * Real.log Y := by linarith
  have hbound : 96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y) ≤
      192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y) := by
    have hpow_sub : L ^ β / L ^ A₀ = L ^ (β - A₀) := (Real.rpow_sub hL_pos β A₀).symm
    have hterm1 : (2 / L ^ A₀) * (1 + Real.log Y) ≤ 2 * (C_log * L ^ (β - A₀)) := by
      calc (2 / L ^ A₀) * (1 + Real.log Y)
          ≤ (2 / L ^ A₀) * (C_log * L ^ β) :=
            mul_le_mul_of_nonneg_left hlogY (by positivity)
        _ = 2 * (C_log * (L ^ β / L ^ A₀)) := by ring
        _ = 2 * (C_log * L ^ (β - A₀)) := by rw [hpow_sub]
    have hterm2 : Y ^ (-1 / 10 : ℝ) * (1 + Real.log Y) ≤ 2 * (Y ^ (-1 / 10 : ℝ) * Real.log Y) := by
      have hpos : 0 ≤ Y ^ (-1 / 10 : ℝ) := Real.rpow_nonneg hY_pos.le _
      nlinarith
    have hcomb : (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y) ≤
        2 * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y) := by
      have h1 : 1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y ≤ 2 / L ^ A₀ + Y ^ (-1 / 10 : ℝ) := by
        linarith
      calc (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)
          ≤ (2 / L ^ A₀ + Y ^ (-1 / 10 : ℝ)) * (1 + Real.log Y) :=
            mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = (2 / L ^ A₀) * (1 + Real.log Y) + Y ^ (-1 / 10 : ℝ) * (1 + Real.log Y) := by ring
        _ ≤ 2 * (C_log * L ^ (β - A₀)) + 2 * (Y ^ (-1 / 10 : ℝ) * Real.log Y) :=
            add_le_add hterm1 hterm2
        _ = 2 * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y) := by ring
    calc 96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)
        = 96 * C_box * ((1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)) := by
          ring
      _ ≤ 96 * C_box * (2 * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y) := by ring
  have hlhs_nonneg : 0 ≤ 96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) *
      (1 + Real.log Y) := by
    have : 0 ≤ Y ^ (-1 / 10 : ℝ) := Real.rpow_nonneg hY_pos.le _
    positivity
  have hsq : (96 * C_box * (1 / (q : ℝ) + Y ^ (-1 / 10 : ℝ) + (q : ℝ) / Y) * (1 + Real.log Y)) ^ 2 ≤
      (192 * C_box * (C_log * L ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)) ^ 2 := by
    nlinarith
  dsimp only at hker ⊢
  exact le_trans hker (mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Cauchy-Schwarz inequality for complex finite sums: `‖∑ i ∈ s, z i‖² ≤ s.card * ∑ i ∈ s, ‖z i‖²`. -/
lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, z i‖ ≤ ∑ i ∈ s, ‖z i‖ := norm_sum_le s z
  have h2 : ‖∑ i ∈ s, z i‖ ^ 2 ≤ (∑ i ∈ s, ‖z i‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ i ∈ s, z i), Finset.sum_nonneg (fun i (_ : i ∈ s) => norm_nonneg (z i))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖z i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact le_trans h2 hcs

/-- **Cauchy-Schwarz Averaging Reduction over `d` (Fixed Index Set)**:
If `D` is a nonempty finite set of size `M = D.card` (e.g., `M = (J + 1)^k`), and every operator
`K d` satisfies `‖K d x‖₂² ≤ B² ‖x‖₂²`, then the averaged operator
`K_avg i j = (1 / M) ∑_{d ∈ D} K d i j` satisfies `‖K_avg x‖₂² ≤ B² ‖x‖₂²`. -/
theorem cauchy_schwarz_avg_operator_norm_le {α β δ : Type*}
    (I : Finset α) (J : Finset β) (D : Finset δ) (hD : D.Nonempty)
    (K : δ → α → β → ℂ) (B : ℝ)
    (hK : ∀ d ∈ D, ∀ x : β → ℂ,
      ∑ i ∈ I, ‖∑ j ∈ J, K d i j * x j‖ ^ 2 ≤ B ^ 2 * ∑ j ∈ J, ‖x j‖ ^ 2)
    (x : β → ℂ) :
    ∑ i ∈ I, ‖∑ j ∈ J, ((1 / (D.card : ℂ)) * ∑ d ∈ D, K d i j) * x j‖ ^ 2 ≤
      B ^ 2 * ∑ j ∈ J, ‖x j‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hterm : ∀ i ∈ I,
      ‖∑ j ∈ J, ((1 / (D.card : ℂ)) * ∑ d ∈ D, K d i j) * x j‖ ^ 2 ≤
        (1 / (D.card : ℝ)) * ∑ d ∈ D, ‖∑ j ∈ J, K d i j * x j‖ ^ 2 := by
    intro i _
    have hrearr : ∑ j ∈ J, ((1 / (D.card : ℂ)) * ∑ d ∈ D, K d i j) * x j =
        (1 / (D.card : ℂ)) * ∑ d ∈ D, ∑ j ∈ J, K d i j * x j := by
      calc ∑ j ∈ J, ((1 / (D.card : ℂ)) * ∑ d ∈ D, K d i j) * x j
          = ∑ j ∈ J, (1 / (D.card : ℂ)) * ∑ d ∈ D, K d i j * x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc, Finset.sum_mul]
        _ = (1 / (D.card : ℂ)) * ∑ j ∈ J, ∑ d ∈ D, K d i j * x j := (Finset.mul_sum _ _ _).symm
        _ = (1 / (D.card : ℂ)) * ∑ d ∈ D, ∑ j ∈ J, K d i j * x j := by rw [Finset.sum_comm]
    rw [hrearr, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq D (fun d => ∑ j ∈ J, K d i j * x j)
    calc 1 / (D.card : ℝ) ^ 2 * ‖∑ d ∈ D, ∑ j ∈ J, K d i j * x j‖ ^ 2
        ≤ 1 / (D.card : ℝ) ^ 2 * ((D.card : ℝ) * ∑ d ∈ D, ‖∑ j ∈ J, K d i j * x j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / (D.card : ℝ)) * ∑ d ∈ D, ‖∑ j ∈ J, K d i j * x j‖ ^ 2 := by
          field_simp [hcard_pos.ne']
  calc ∑ i ∈ I, ‖∑ j ∈ J, ((1 / (D.card : ℂ)) * ∑ d ∈ D, K d i j) * x j‖ ^ 2
      ≤ ∑ i ∈ I, ((1 / (D.card : ℝ)) * ∑ d ∈ D, ‖∑ j ∈ J, K d i j * x j‖ ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (1 / (D.card : ℝ)) * ∑ d ∈ D, ∑ i ∈ I, ‖∑ j ∈ J, K d i j * x j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / (D.card : ℝ)) * ∑ _d ∈ D, (B ^ 2 * ∑ j ∈ J, ‖x j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => hK d hd x) (by positivity)
    _ = B ^ 2 * ∑ j ∈ J, ‖x j‖ ^ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp [hcard_pos.ne']

/-- **Fibered Cauchy-Schwarz Reduction over Divisors `d ∣ c` (`(J+1)^k` Cancellation)**:
Each source state `i ∈ I` averages over a divisor set `D_of i ⊆ D_all` of cardinality `≤ M`
(`M = (J + 1)^k`), normalized by `1 / M`. If each fiber operator `f d` satisfies
`∑_{i ∈ I, d ∈ D_of i} ‖f d i‖² ≤ B² * E d` and the fiber input energies satisfy
`∑_{d ∈ D_all} E d ≤ M * E_tot` (from each target state `c'` having `≤ M` divisors `d ∣ c'`),
then the factor `M` cancels `(1 / M)` exactly:
`∑_{i ∈ I} ‖(1 / M) ∑_{d ∈ D_of i} f d i‖² ≤ B² * E_tot`. -/
theorem cauchy_schwarz_divisor_operator_norm_le {α δ : Type*} [DecidableEq δ]
    (I : Finset α) (D_all : Finset δ) (D_of : α → Finset δ)
    (M : ℕ) (hM : 1 ≤ M)
    (hsub : ∀ i ∈ I, D_of i ⊆ D_all)
    (hcard : ∀ i ∈ I, (D_of i).card ≤ M)
    (f : δ → α → ℂ) (E : δ → ℝ) (B E_tot : ℝ)
    (hfiber : ∀ d ∈ D_all, ∑ i ∈ I.filter (fun i => d ∈ D_of i), ‖f d i‖ ^ 2 ≤ B ^ 2 * E d)
    (henergy : ∑ d ∈ D_all, E d ≤ (M : ℝ) * E_tot) :
    ∑ i ∈ I, ‖(1 / (M : ℂ)) * ∑ d ∈ D_of i, f d i‖ ^ 2 ≤ B ^ 2 * E_tot := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hterm : ∀ i ∈ I,
      ‖(1 / (M : ℂ)) * ∑ d ∈ D_of i, f d i‖ ^ 2 ≤
        (1 / (M : ℝ)) * ∑ d ∈ D_of i, ‖f d i‖ ^ 2 := by
    intro i hi
    rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (D_of i) (fun d => f d i)
    have hcardR : ((D_of i).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard i hi
    calc 1 / (M : ℝ) ^ 2 * ‖∑ d ∈ D_of i, f d i‖ ^ 2
        ≤ 1 / (M : ℝ) ^ 2 * (((D_of i).card : ℝ) * ∑ d ∈ D_of i, ‖f d i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ 1 / (M : ℝ) ^ 2 * ((M : ℝ) * ∑ d ∈ D_of i, ‖f d i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (by positivity)
      _ = (1 / (M : ℝ)) * ∑ d ∈ D_of i, ‖f d i‖ ^ 2 := by field_simp [hMR_pos.ne']
  have hswap : ∑ i ∈ I, ∑ d ∈ D_of i, ‖f d i‖ ^ 2 =
      ∑ d ∈ D_all, ∑ i ∈ I.filter (fun i => d ∈ D_of i), ‖f d i‖ ^ 2 := by
    have h1 : ∀ i ∈ I, ∑ d ∈ D_of i, ‖f d i‖ ^ 2 =
        ∑ d ∈ D_all, if d ∈ D_of i then ‖f d i‖ ^ 2 else 0 := by
      intro i hi
      rw [← Finset.sum_filter]
      have hf : D_all.filter (fun d => d ∈ D_of i) = D_of i := by
        ext d
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hd => hsub i hi hd
      rw [hf]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter]
  calc ∑ i ∈ I, ‖(1 / (M : ℂ)) * ∑ d ∈ D_of i, f d i‖ ^ 2
      ≤ ∑ i ∈ I, ((1 / (M : ℝ)) * ∑ d ∈ D_of i, ‖f d i‖ ^ 2) := Finset.sum_le_sum hterm
    _ = (1 / (M : ℝ)) * ∑ i ∈ I, ∑ d ∈ D_of i, ‖f d i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (1 / (M : ℝ)) * ∑ d ∈ D_all, ∑ i ∈ I.filter (fun i => d ∈ D_of i), ‖f d i‖ ^ 2 := by
        rw [hswap]
    _ ≤ (1 / (M : ℝ)) * ∑ d ∈ D_all, (B ^ 2 * E d) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber) (by positivity)
    _ = (1 / (M : ℝ)) * (B ^ 2 * ∑ d ∈ D_all, E d) := by rw [← Finset.mul_sum]
    _ ≤ (1 / (M : ℝ)) * (B ^ 2 * ((M : ℝ) * E_tot)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left henergy (sq_nonneg B)) (by positivity)
    _ = B ^ 2 * E_tot := by field_simp [hMR_pos.ne']

end GoldbachE9
