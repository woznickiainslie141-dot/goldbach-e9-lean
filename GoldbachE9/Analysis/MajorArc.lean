import GoldbachE9.Parameters
import GoldbachE9.Statement
import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Reduction.BilinearSplit
import GoldbachE9.Analysis.ComplexAnalysis
import GoldbachE9.Analysis.RankinSmooth
import GoldbachE9.Analysis.HybridLargeSieve
import GoldbachE9.Analysis.MajorArcExpand
import GoldbachE9.Analysis.QRHBounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Major Arc Estimates under `QRH σ₀` (Lemmas 5.4, 5.5, Eq. (5.1), and Proposition 4.1)

This module formalizes Proposition 4.1 (`final-paper.md` §4 & `rev1` §5.2–§5.5):
the generalized Major Arc bound `‖Q_Y_maj‖ ≪_{A, k, q₁, η, σ₀} N * Y * (log N)^{-A}`
under `QRH σ₀`, uniformly over fine boxes `(M, M'] × (N₀, N₀']`, Mellin twists
`m^{-i v}, r^{-i v}` (`|v| ≤ L^{10}`), Dirichlet twists `ξ (mod q₁)`, and dyadic scales `Y`.

Main components:
1. **Duality / Schur bound & Exponential-Sum Euler–Maclaurin**:
   - `duality_gram_bound`, `duality_gram_bound_sup'`
   - `norm_sum_rpow_it_le`
   - `divisors_card_le_C_mul_rpow`, `totient_div_ge_inv_four_log`
2. **Lemma 5.4 (`major_arc_gram_bound`)**:
   Gram-matrix bound for `N_tilde` on the large-value set `E` under `QRH σ₀`.
3. **Lemma 5.5 (`major_arc_M_tilde_bound`)**:
   `z`-rough Möbius cancellation with coprimality stripping `(d, N) = 1` under `QRH σ₀`.
4. **Combined `J`-Integral Bound (`major_arc_J_bound`, Eq. `(5.1)` of `rev1`)**:
   Combines `major_arc_small_values`, `major_arc_large_value_set_card`, `major_arc_gram_bound`,
   and `major_arc_M_tilde_bound`.
5. **Proposition 4.1 (`major_arc_proposition_4_1`, `major_arc_proposition_4_1_coprime`)**:
   Full Major Arc bilinear bound for `Q_Y_maj` and its `(a, b) = 1` counterpart `Q_Y_maj_coprime`.
-/

set_option Elab.async false

open scoped Classical BigOperators ComplexConjugate FourierTransform Interval
open Finset MeasureTheory Real Filter Topology Set

namespace GoldbachE9

private lemma mul3_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) :
    a₁ * a₂ * a₃ ≤ b₁ * b₂ * b₃ :=
  mul_le_mul (mul_le_mul h₁ h₂ ha₂ (ha₁.trans h₁)) h₃ ha₃
    (mul_nonneg (ha₁.trans h₁) (ha₂.trans h₂))

private lemma mul4_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (h₄ : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ :=
  mul_le_mul (mul3_le ha₁ ha₂ ha₃ h₁ h₂ h₃) h₄ ha₄
    (mul_nonneg (mul_nonneg (ha₁.trans h₁) (ha₂.trans h₂)) (ha₃.trans h₃))

private lemma re_I_mul_ofReal (x : ℝ) : (Complex.I * (x : ℂ)).re = 0 := by
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero]

private lemma re_neg_I_mul_ofReal (x : ℝ) : (-Complex.I * (x : ℂ)).re = 0 := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero]

private lemma nn_ofNat (n : ℕ) [n.AtLeastTwo] : (0 : ℝ) ≤ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat]; exact Nat.cast_nonneg n

private lemma pos_ofNat (n : ℕ) [n.AtLeastTwo] : (0 : ℝ) < OfNat.ofNat n := by
  rw [← Nat.cast_ofNat]
  exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.two_pos (Nat.AtLeastTwo.prop (n := n)))

private lemma ne_zero_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℝ) ≠ 0 :=
  (pos_ofNat n).ne'

private lemma nn_half : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one (nn_ofNat 2)
private lemma pos_half : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one (pos_ofNat 2)
private lemma nn_quarter : (0 : ℝ) ≤ 1 / 4 := div_nonneg zero_le_one (nn_ofNat 4)
private lemma pos_quarter : (0 : ℝ) < 1 / 4 := div_pos zero_lt_one (pos_ofNat 4)
private lemma nn_eighth : (0 : ℝ) ≤ 1 / 8 := div_nonneg zero_le_one (nn_ofNat 8)
private lemma half_le_oneR : (1 / 2 : ℝ) ≤ 1 := by linarith
private lemma quarter_le_oneR : (1 / 4 : ℝ) ≤ 1 := by linarith
private lemma one_le_fourR : (1 : ℝ) ≤ 4 := by linarith
private lemma one_lt_fourR : (1 : ℝ) < 4 := by linarith
private lemma one_le_eightR : (1 : ℝ) ≤ 8 := by linarith
private lemma one_le_64R : (1 : ℝ) ≤ 64 := by linarith
private lemma half_le_fourR : (1 / 2 : ℝ) ≤ 4 := by linarith
private lemma quarter_lt_64R : (1 / 4 : ℝ) < 64 := by linarith
private lemma eight_le_four_div_half : (8 : ℝ) ≤ (4 : ℝ) / (1 / 2 : ℝ) := by
  rw [div_div_eq_mul_div, div_one]; linarith
private lemma pos_nine_sixteenths : (0 : ℝ) < 9 / 16 := div_pos (pos_ofNat 9) (pos_ofNat 16)
private lemma nonpos_neg_three_quarters : -(3 / 4 : ℝ) ≤ 0 :=
  neg_nonpos.mpr (div_nonneg (nn_ofNat 3) (nn_ofNat 4))
private lemma two_pow_threeR : (2 : ℝ) ^ 3 = 8 := by ring
private lemma rpow_twoR (x : ℝ) : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat]
private lemma rpow_threeR (x : ℝ) : x ^ (3 : ℕ) = x ^ (3 : ℝ) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat]
private lemma one_sq_le_oneR : (1 : ℝ) ^ 2 ≤ 1 := by rw [one_pow]
private lemma two_pow_posR (d : ℕ) : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) :=
  Nat.cast_pos.mpr (Nat.pow_pos Nat.two_pos)
private lemma abs_roughInd_le_one (z d : ℕ) : |roughInd z d| ≤ 1 := by
  unfold roughInd; split_ifs
  · rw [abs_one]
  · rw [abs_zero]; exact zero_le_one

/-! ## Section 1: Duality / Schur Bound, Exponential-Sum Euler–Maclaurin, Divisor & Totient Helpers -/

section DualityAndElementary

/-- General duality / Schur bound for bilinear forms on finite index sets:
if every Gram row sum `∑ r' ∈ R_idx, ‖∑ n ∈ I_n, x r n * conj (x r' n)‖ ≤ G_max` (`0 ≤ G_max`),
then `∑ r ∈ R_idx, ‖∑ n ∈ I_n, b n * x r n‖^2 ≤ G_max * ∑ n ∈ I_n, ‖b n‖^2`. -/
theorem duality_gram_bound {ι : Type*} (R_idx : Finset ι) (I_n : Finset ℕ)
    (b : ℕ → ℂ) (x : ι → ℕ → ℂ) {G_max : ℝ} (hG0 : 0 ≤ G_max)
    (hG : ∀ r ∈ R_idx,
      ∑ r' ∈ R_idx, ‖∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n)‖ ≤ G_max) :
    ∑ r ∈ R_idx, ‖∑ n ∈ I_n, b n * x r n‖ ^ 2 ≤
      G_max * ∑ n ∈ I_n, ‖b n‖ ^ 2 := by
  let y : ι → ℂ := fun r => ∑ n ∈ I_n, b n * x r n
  set S : ℝ := ∑ r ∈ R_idx, ‖y r‖ ^ 2
  set B : ℝ := ∑ n ∈ I_n, ‖b n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0]
    exact mul_nonneg hG0 hB_nn
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    -- Express `S` as `∑ n ∈ I_n, b n * (∑ r ∈ R_idx, conj (y r) * x r n)`.
    have hS_eq : ((S : ℝ) : ℂ) =
        ∑ n ∈ I_n, b n * (∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n) := by
      have h1 : ((S : ℝ) : ℂ) = ∑ r ∈ R_idx, starRingEnd ℂ (y r) * y r := by
        dsimp only [S]
        push_cast
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_comm, Complex.mul_conj']
      rw [h1]
      calc ∑ r ∈ R_idx, starRingEnd ℂ (y r) * (∑ n ∈ I_n, b n * x r n)
          = ∑ r ∈ R_idx, ∑ n ∈ I_n, starRingEnd ℂ (y r) * (b n * x r n) := by
              refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
        _ = ∑ n ∈ I_n, ∑ r ∈ R_idx, b n * (starRingEnd ℂ (y r) * x r n) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ n ∈ I_n, b n * ∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n := by
              refine Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
    -- Apply triangle inequality and Cauchy–Schwarz in `n`.
    have hS_le_sum : S ≤ ∑ n ∈ I_n, ‖b n‖ * ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ := by
      have hnormS : ‖((S : ℝ) : ℂ)‖ = S := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nn]
      rw [← hnormS, hS_eq]
      calc ‖∑ n ∈ I_n, b n * ∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖
          ≤ ∑ n ∈ I_n, ‖b n * ∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ := norm_sum_le _ _
        _ = ∑ n ∈ I_n, ‖b n‖ * ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ := by
              refine Finset.sum_congr rfl fun n _ => norm_mul _ _
    have hCS : S ^ 2 ≤ B * ∑ n ∈ I_n, ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 := by
      calc S ^ 2
          ≤ (∑ n ∈ I_n, ‖b n‖ * ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖) ^ 2 :=
            pow_le_pow_left₀ hS_nn hS_le_sum 2
        _ ≤ B * ∑ n ∈ I_n, ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq I_n (fun n => ‖b n‖)
              (fun n => ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖)
    -- Expand the dual quadratic form into the Gram matrix.
    let K : ι → ι → ℝ := fun r r' => ‖∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n)‖
    have hK_symm : ∀ r r', K r r' = K r' r := by
      intro r r'
      dsimp only [K]
      rw [← Complex.norm_conj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    have hdual_le : ∑ n ∈ I_n, ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 ≤ G_max * S := by
      have hexpand : ∑ n ∈ I_n, ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 =
          (∑ r ∈ R_idx, ∑ r' ∈ R_idx,
            (starRingEnd ℂ (y r) * y r') * (∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n))).re := by
        have hre_n : ∀ n ∈ I_n,
            ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 =
              (∑ r ∈ R_idx, ∑ r' ∈ R_idx,
                (starRingEnd ℂ (y r) * y r') * (x r n * starRingEnd ℂ (x r' n))).re := by
          intro n _
          have hsq : ((‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 : ℝ) : ℂ) =
              (∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n) *
                starRingEnd ℂ (∑ r' ∈ R_idx, starRingEnd ℂ (y r') * x r' n) := by
            rw [Complex.mul_conj', Complex.ofReal_pow]
          have hre : ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 =
              ((∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n) *
                starRingEnd ℂ (∑ r' ∈ R_idx, starRingEnd ℂ (y r') * x r' n)).re := by
            rw [← hsq, Complex.ofReal_re]
          rw [hre]
          congr 1
          rw [map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
          rw [map_mul, Complex.conj_conj]
          ring
        rw [Finset.sum_congr rfl hre_n, ← Complex.re_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        exact (Finset.mul_sum I_n (fun n => x r n * starRingEnd ℂ (x r' n))
          (starRingEnd ℂ (y r) * y r')).symm
      rw [hexpand, Complex.re_sum]
      have hstep1 :
          ∑ r ∈ R_idx, (∑ r' ∈ R_idx,
            (starRingEnd ℂ (y r) * y r') * (∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n))).re ≤
          ∑ r ∈ R_idx, ∑ r' ∈ R_idx, ((‖y r‖ ^ 2 + ‖y r'‖ ^ 2) / 2) * K r r' := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_le_sum fun r' _ => ?_
        have h1 : ((starRingEnd ℂ (y r) * y r') *
              (∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n))).re ≤
            ‖(starRingEnd ℂ (y r) * y r') *
              (∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n))‖ := Complex.re_le_norm _
        rw [norm_mul, norm_mul, Complex.norm_conj] at h1
        have ham : ‖y r‖ * ‖y r'‖ ≤ (‖y r‖ ^ 2 + ‖y r'‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖y r‖ - ‖y r'‖)]
        exact h1.trans (mul_le_mul_of_nonneg_right ham (norm_nonneg _))
      have hsymm :
          ∑ r ∈ R_idx, ∑ r' ∈ R_idx, ((‖y r‖ ^ 2 + ‖y r'‖ ^ 2) / 2) * K r r' =
          ∑ r ∈ R_idx, ‖y r‖ ^ 2 * ∑ r' ∈ R_idx, K r r' := by
        have hsplit : ∀ r r',
            ((‖y r‖ ^ 2 + ‖y r'‖ ^ 2) / 2) * K r r' =
              (‖y r‖ ^ 2 / 2) * K r r' + (‖y r'‖ ^ 2 / 2) * K r r' := fun _ _ => by ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hswap : ∑ r ∈ R_idx, ∑ r' ∈ R_idx, (‖y r'‖ ^ 2 / 2) * K r r' =
            ∑ r ∈ R_idx, ∑ r' ∈ R_idx, (‖y r‖ ^ 2 / 2) * K r r' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
          rw [hK_symm r' r]
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => by ring
      calc ∑ r ∈ R_idx, (∑ r' ∈ R_idx,
              (starRingEnd ℂ (y r) * y r') * (∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n))).re
          ≤ ∑ r ∈ R_idx, ∑ r' ∈ R_idx, ((‖y r‖ ^ 2 + ‖y r'‖ ^ 2) / 2) * K r r' := hstep1
        _ = ∑ r ∈ R_idx, ‖y r‖ ^ 2 * ∑ r' ∈ R_idx, K r r' := hsymm
        _ ≤ ∑ r ∈ R_idx, ‖y r‖ ^ 2 * G_max :=
            Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hG r hr) (sq_nonneg _)
        _ = G_max * S := by rw [← Finset.sum_mul, mul_comm]
    have hmul : S * S ≤ S * (G_max * B) := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ B * ∑ n ∈ I_n, ‖∑ r ∈ R_idx, starRingEnd ℂ (y r) * x r n‖ ^ 2 := hCS
        _ ≤ B * (G_max * S) := mul_le_mul_of_nonneg_left hdual_le hB_nn
        _ = S * (G_max * B) := by ring
    exact le_of_mul_le_mul_left hmul hS_pos

/-- `Finset.sup'` form of the duality / Schur bound for nonempty `R_idx`. -/
theorem duality_gram_bound_sup' {ι : Type*} (R_idx : Finset ι) (hR : R_idx.Nonempty)
    (I_n : Finset ℕ) (b : ℕ → ℂ) (x : ι → ℕ → ℂ) :
    ∑ r ∈ R_idx, ‖∑ n ∈ I_n, b n * x r n‖ ^ 2 ≤
      (∑ n ∈ I_n, ‖b n‖ ^ 2) *
        R_idx.sup' hR (fun r => ∑ r' ∈ R_idx, ‖∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n)‖) := by
  set G_max : ℝ :=
    R_idx.sup' hR (fun r => ∑ r' ∈ R_idx, ‖∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n)‖)
  obtain ⟨r₀, hr₀⟩ := hR
  have hG0 : 0 ≤ G_max :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
      (Finset.le_sup' (fun r => ∑ r' ∈ R_idx, ‖∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n)‖) hr₀)
  rw [mul_comm]
  exact duality_gram_bound R_idx I_n b x hG0 fun r hr =>
    Finset.le_sup' (fun r => ∑ r' ∈ R_idx, ‖∑ n ∈ I_n, x r n * starRingEnd ℂ (x r' n)‖) hr

/-- Helper: `HasDerivAt` for `t ↦ (t : ℂ) ^ (I * Δ)` on `t > 0`. -/
private lemma hasDerivAt_ofReal_cpow_I_mul {Δ t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ (Complex.I * (Δ : ℂ)))
      ((Complex.I * (Δ : ℂ) / (t : ℂ)) * (t : ℂ) ^ (Complex.I * (Δ : ℂ))) t := by
  have heq : (fun u : ℝ => (u : ℂ) ^ (Complex.I * (Δ : ℂ))) =ᶠ[𝓝 t]
      fun u : ℝ => Complex.exp ((Complex.I * (Δ : ℂ)) * ((Real.log u : ℝ) : ℂ)) := by
    filter_upwards [(isOpen_Ioi.mem_nhds ht)] with u hu
    have hu_pos : (0 : ℝ) < u := hu
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
      Complex.ofReal_log hu_pos.le, mul_comm]
  have hlog : HasDerivAt (fun u : ℝ => ((Real.log u : ℝ) : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hmul : HasDerivAt (fun u : ℝ => (Complex.I * (Δ : ℂ)) * ((Real.log u : ℝ) : ℂ))
      ((Complex.I * (Δ : ℂ)) * ((t⁻¹ : ℝ) : ℂ)) t := hlog.const_mul _
  have hexp := hmul.cexp
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    Complex.ofReal_log ht.le]
  push_cast
  rw [mul_comm (Complex.log (t : ℂ)), div_eq_mul_inv]
  ring

/-- Helper: second derivative `HasDerivAt` for `(I * Δ / t) * t^(I * Δ)` on `t > 0`. -/
private lemma hasDerivAt_ofReal_cpow_I_mul_deriv {Δ t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ => (Complex.I * (Δ : ℂ) / (u : ℂ)) * (u : ℂ) ^ (Complex.I * (Δ : ℂ)))
      ((Complex.I * (Δ : ℂ) * (Complex.I * (Δ : ℂ) - 1) / (t : ℂ) ^ 2) *
        (t : ℂ) ^ (Complex.I * (Δ : ℂ))) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 : HasDerivAt (fun u : ℝ => Complex.I * (Δ : ℂ) / (u : ℂ))
      (-(Complex.I * (Δ : ℂ) / (t : ℂ) ^ 2)) t := by
    have hinv : HasDerivAt (fun u : ℝ => (u : ℂ)⁻¹) (-(1 : ℂ) / (t : ℂ) ^ 2) t := by
      simpa only [Function.comp_def, id_eq, Complex.ofReal_one] using ((hasDerivAt_id t).ofReal_comp).fun_inv ht0
    have hcm := hinv.const_mul (Complex.I * (Δ : ℂ))
    refine (hcm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
      rw [div_eq_mul_inv])).congr_deriv ?_
    ring
  have h2 := hasDerivAt_ofReal_cpow_I_mul (Δ := Δ) ht
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- Local trapezoidal Euler–Maclaurin bound on a single unit interval `[k, k+1]` (`1 ≤ k`):
`‖(f(k) + f(k+1)) / 2 - ∫ t in k..(k+1), f(t)‖ ≤ (1 / 8) * |Δ| * (|Δ| + 1) * ∫ t in k..(k+1), 1 / t^2`. -/
private lemma trapezoid_rpow_it_unit {Δ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    let f : ℝ → ℂ := fun u => (u : ℂ) ^ (Complex.I * (Δ : ℂ))
    ‖(f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t‖ ≤
      (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / t ^ 2 := by
  intro f
  set f' : ℝ → ℂ := fun u => (Complex.I * (Δ : ℂ) / (u : ℂ)) * f u
  set f'' : ℝ → ℂ := fun u =>
    (Complex.I * (Δ : ℂ) * (Complex.I * (Δ : ℂ) - 1) / (u : ℂ) ^ 2) * f u
  set p : ℝ → ℂ := fun u => (((u - (k : ℝ) - 1 / 2 : ℝ) : ℂ))
  set q : ℝ → ℂ := fun u => ((((u - (k : ℝ)) * (u - (k : ℝ) - 1) / 2 : ℝ) : ℂ))
  set H : ℝ → ℂ := fun u => p u * f u - q u * f' u
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont_f : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro t ht
    exact (hasDerivAt_ofReal_cpow_I_mul (hk_pos.trans_le ht.1)).continuousAt.continuousWithinAt
  have hcont_f'' : ContinuousOn f'' (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro t ht
    have ht_pos : 0 < t := hk_pos.trans_le ht.1
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hsq0 : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    have h1 : ContinuousAt (fun u : ℝ => Complex.I * (Δ : ℂ) * (Complex.I * (Δ : ℂ) - 1) / (u : ℂ) ^ 2) t :=
      continuousAt_const.div ((Complex.continuous_ofReal.pow 2).continuousAt) hsq0
    exact (h1.mul (hasDerivAt_ofReal_cpow_I_mul ht_pos).continuousAt).continuousWithinAt
  have hcont_qf'' : ContinuousOn (fun u => q u * f'' u) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    have hq_cont : Continuous q :=
      Complex.continuous_ofReal.comp
        ((((continuous_id.sub continuous_const).mul
          ((continuous_id.sub continuous_const).sub continuous_const)).div_const 2))
    exact hq_cont.continuousOn.mul hcont_f''
  have hderiv_H : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      HasDerivAt H (f t - q t * f'' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht_pos : 0 < t := hk_pos.trans_le ht.1
    have hp_d : HasDerivAt p 1 t := by
      have h1 : HasDerivAt (fun u : ℝ => u - (k : ℝ) - 1 / 2) 1 t :=
        ((hasDerivAt_id t).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
      simpa only [p, Function.comp_def, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast] using h1.ofReal_comp
    have hq_d : HasDerivAt q (p t) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u - (k : ℝ)) * (u - (k : ℝ) - 1) / 2)
          (t - (k : ℝ) - 1 / 2) t := by
        have ha : HasDerivAt (fun u : ℝ => u - (k : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
        have hb : HasDerivAt (fun u : ℝ => u - (k : ℝ) - 1) 1 t :=
          ((hasDerivAt_id t).sub_const _).sub_const _
        refine ((ha.mul hb).div_const 2).congr_deriv ?_
        ring
      simpa only [q, p, Function.comp_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast] using h1.ofReal_comp
    have hf_d : HasDerivAt f (f' t) t := hasDerivAt_ofReal_cpow_I_mul ht_pos
    have hf'_d : HasDerivAt f' (f'' t) t := hasDerivAt_ofReal_cpow_I_mul_deriv ht_pos
    refine ((hp_d.mul hf_d).sub (hq_d.mul hf'_d)).congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_H
    ((hcont_f.sub hcont_qf'').intervalIntegrable_of_Icc hle)
  have hHk : H (k : ℝ) = -f (k : ℝ) / 2 := by
    dsimp only [H, p, q]; push_cast; ring
  have hHk1 : H ((k + 1 : ℕ) : ℝ) = f ((k + 1 : ℕ) : ℝ) / 2 := by
    dsimp only [H, p, q]; push_cast; ring
  rw [hHk1, hHk, intervalIntegral.integral_sub (hcont_f.intervalIntegrable_of_Icc hle)
    (hcont_qf''.intervalIntegrable_of_Icc hle)] at hftc
  have hdiff_eq :
      (f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t =
        -(∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), q t * f'' t) := by
    linear_combination -hftc
  rw [hdiff_eq, norm_neg]
  have hint_invsq : IntervalIntegrable (fun t : ℝ => (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * (1 / t ^ 2))
      volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle fun t ht => ?_
    have hsq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 (hk_pos.trans_le ht.1).ne'
    exact (continuousAt_const.mul
      (continuousAt_const.div ((continuous_id.pow 2).continuousAt) hsq0)).continuousWithinAt
  have hpt : ∀ t ∈ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ),
      ‖q t * f'' t‖ ≤ (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * (1 / t ^ 2) := by
    intro t ht
    have ht_pos : 0 < t := hk_pos.trans ht.1
    have hq_le : ‖q t‖ ≤ 1 / 8 := by
      dsimp only [q]
      rw [Complex.norm_real, Real.norm_eq_abs]
      set u : ℝ := t - (k : ℝ)
      have hu0 : 0 ≤ u := by dsimp only [u]; linarith [ht.1]
      have hu1 : u ≤ 1 := by
        dsimp only [u]; have := ht.2; push_cast at this; linarith
      have hneg : u * (u - 1) / 2 ≤ 0 := by nlinarith
      have hlo : -(1 / 8 : ℝ) ≤ u * (u - 1) / 2 := by
        nlinarith [sq_nonneg (u - 1 / 2)]
      rw [abs_of_nonpos hneg]
      linarith
    have hf_norm : ‖f t‖ = 1 := by
      dsimp only [f]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (Complex.I * (Δ : ℂ)).re = 0 := re_I_mul_ofReal Δ
      rw [hre, Real.rpow_zero]
    have hf''_le : ‖f'' t‖ ≤ |Δ| * (|Δ| + 1) * (1 / t ^ 2) := by
      dsimp only [f'']
      rw [norm_mul, hf_norm, mul_one, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht_pos, div_eq_mul_one_div]
      have hsub : ‖Complex.I * (Δ : ℂ) - 1‖ ≤ |Δ| + 1 := by
        calc ‖Complex.I * (Δ : ℂ) - 1‖ ≤ ‖Complex.I * (Δ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = |Δ| + 1 := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (abs_nonneg Δ))
        (div_nonneg zero_le_one (sq_nonneg t))
    calc ‖q t * f'' t‖ = ‖q t‖ * ‖f'' t‖ := norm_mul _ _
      _ ≤ (1 / 8 : ℝ) * (|Δ| * (|Δ| + 1) * (1 / t ^ 2)) :=
          mul_le_mul hq_le hf''_le (norm_nonneg _) nn_eighth
      _ = (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * (1 / t ^ 2) := by ring
  have hbd := intervalIntegral.norm_integral_le_of_norm_le hle (ae_of_all _ hpt) hint_invsq
  rwa [intervalIntegral.integral_const_mul] at hbd

/-- Elementary exponential-sum Euler–Maclaurin bound: for `1 ≤ A ≤ B` and `Δ ≠ 0`,
`‖∑ k ∈ Finset.Ioc A B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤ 2 * (B : ℝ) / |Δ| + 4 + 2 * |Δ|`. -/
theorem norm_sum_rpow_it_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ‖∑ k ∈ Finset.Ioc A B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
      2 * (B : ℝ) / |Δ| + 4 + 2 * |Δ| := by
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  let f : ℝ → ℂ := fun u => (u : ℂ) ^ (Complex.I * (Δ : ℂ))
  have hf_norm : ∀ {u : ℝ}, 0 < u → ‖f u‖ = 1 := fun {u} hu => by
    dsimp only [f]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    have hre : (Complex.I * (Δ : ℂ)).re = 0 := re_I_mul_ofReal Δ
    rw [hre, Real.rpow_zero]
  -- Core trapezoidal bound on any `(X, B]` with `1 ≤ X ≤ B`.
  have htrap_tail : ∀ X : ℕ, 1 ≤ X → X ≤ B →
      ‖∑ k ∈ Finset.Ioc X B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
        2 * (B : ℝ) / |Δ| + 1 + (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ) := by
    intro X hX hXB
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (hX.trans hXB)
    have hXB_R : (X : ℝ) ≤ (B : ℝ) := by exact_mod_cast hXB
    have hcont_f : ContinuousOn f (Set.Icc (X : ℝ) (B : ℝ)) := fun t ht =>
      (hasDerivAt_ofReal_cpow_I_mul (hX_pos.trans_le ht.1)).continuousAt.continuousWithinAt
    have hcont_invsq : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Icc (X : ℝ) (B : ℝ)) := by
      intro t ht
      have hsq0 : t ^ 2 ≠ 0 := pow_ne_zero 2 (hX_pos.trans_le ht.1).ne'
      exact (continuousAt_const.div ((continuous_id.pow 2).continuousAt) hsq0).continuousWithinAt
    -- Sum the unit-interval trapezoidal identities over `k ∈ Ico X B`.
    have hsum_id : ∀ m : ℕ, X ≤ m → m ≤ B →
        ∑ k ∈ Finset.Ico X m,
            ((f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) =
          (∑ k ∈ Finset.Ioc X m, f (k : ℝ)) + (f (X : ℝ) - f (m : ℝ)) / 2 -
            ∫ t in (X : ℝ)..(m : ℝ), f t := by
      intro m hXm hmB
      induction m, hXm using Nat.le_induction with
      | base =>
          rw [Finset.Ico_self, Finset.Ioc_self, Finset.sum_empty, Finset.sum_empty,
            sub_self, zero_div, add_zero, intervalIntegral.integral_same, sub_self]
      | succ k hk ih =>
        have hIco : Finset.Ico X (k + 1) = insert k (Finset.Ico X k) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hIoc : Finset.Ioc X (k + 1) = insert (k + 1) (Finset.Ioc X k) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hk_not_Ico : k ∉ Finset.Ico X k := fun h => (Finset.mem_Ico.mp h).2.false
        have hk1_not_Ioc : k + 1 ∉ Finset.Ioc X k := fun h => by have := (Finset.mem_Ioc.mp h).2; omega
        rw [hIco, Finset.sum_insert hk_not_Ico, hIoc, Finset.sum_insert hk1_not_Ioc, ih (by omega)]
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (a := (X : ℝ)) (b := (k : ℝ)) (c := ((k + 1 : ℕ) : ℝ))
          ((hcont_f.mono (Set.Icc_subset_Icc_right (by exact_mod_cast (by omega : k ≤ B)))).intervalIntegrable_of_Icc
            (by exact_mod_cast hk))
          ((hcont_f.mono (Set.Icc_subset_Icc (by exact_mod_cast hk) (by exact_mod_cast hmB))).intervalIntegrable_of_Icc
            (by push_cast; linarith))
        rw [← hadd]
        ring
    have hsum_invsq : ∀ m : ℕ, X ≤ m → m ≤ B →
        ∑ k ∈ Finset.Ico X m, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / t ^ 2 =
          ∫ t in (X : ℝ)..(m : ℝ), (1 : ℝ) / t ^ 2 := by
      intro m hXm hmB
      induction m, hXm using Nat.le_induction with
      | base =>
          rw [Finset.Ico_self, Finset.sum_empty, intervalIntegral.integral_same]
      | succ k hk ih =>
        have hIco : Finset.Ico X (k + 1) = insert k (Finset.Ico X k) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hk_not_Ico : k ∉ Finset.Ico X k := fun h => (Finset.mem_Ico.mp h).2.false
        rw [hIco, Finset.sum_insert hk_not_Ico, ih (by omega), add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hcont_invsq.mono (Set.Icc_subset_Icc_right (by exact_mod_cast (by omega : k ≤ B)))).intervalIntegrable_of_Icc
            (by exact_mod_cast hk))
          ((hcont_invsq.mono (Set.Icc_subset_Icc (by exact_mod_cast hk) (by exact_mod_cast hmB))).intervalIntegrable_of_Icc
            (by push_cast; linarith))
    have hint_invsq_eval : ∫ t in (X : ℝ)..(B : ℝ), (1 : ℝ) / t ^ 2 ≤ 1 / (X : ℝ) := by
      have hftc : ∫ t in (X : ℝ)..(B : ℝ), (1 : ℝ) / t ^ 2 = (-((B : ℝ)⁻¹)) - (-((X : ℝ)⁻¹)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => -(u⁻¹))
          (fun t ht => ?_) (hcont_invsq.intervalIntegrable_of_Icc hXB_R)
        rw [Set.uIcc_of_le hXB_R] at ht
        have ht0 : t ≠ 0 := (hX_pos.trans_le ht.1).ne'
        refine ((hasDerivAt_id' t).fun_inv ht0).neg.congr_deriv ?_
        ring
      rw [hftc]
      have : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hB_pos.le
      rw [one_div]; linarith
    have hint_f_le : ‖∫ t in (X : ℝ)..(B : ℝ), f t‖ ≤ 2 * (B : ℝ) / |Δ| := by
      have h1Δ : (1 : ℂ) + Complex.I * (Δ : ℂ) ≠ 0 := by
        intro h0
        have := congr_arg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, re_I_mul_ofReal, add_zero, Complex.zero_re] at this
        exact one_ne_zero this
      have hftc : ∫ t in (X : ℝ)..(B : ℝ), f t =
          (((B : ℂ) * f (B : ℝ)) - ((X : ℂ) * f (X : ℝ))) / (1 + Complex.I * (Δ : ℂ)) := by
        rw [sub_div]
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ => ((u : ℂ) * f u) / (1 + Complex.I * (Δ : ℂ)))
          (fun t ht => ?_) (hcont_f.intervalIntegrable_of_Icc hXB_R)
        · exact h
        · rw [Set.uIcc_of_le hXB_R] at ht
          have ht_pos : 0 < t := hX_pos.trans_le ht.1
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
          have hd := (((hasDerivAt_id t).ofReal_comp).mul
            (hasDerivAt_ofReal_cpow_I_mul (Δ := Δ) ht_pos)).div_const (1 + Complex.I * (Δ : ℂ))
          refine hd.congr_deriv ?_
          dsimp only [f]
          rw [Complex.ofReal_one, id_eq, one_mul, ← mul_assoc, mul_div_cancel₀ _ ht0,
            show (t : ℂ) ^ (Complex.I * (Δ : ℂ)) + Complex.I * (Δ : ℂ) * (t : ℂ) ^ (Complex.I * (Δ : ℂ)) =
              (1 + Complex.I * (Δ : ℂ)) * (t : ℂ) ^ (Complex.I * (Δ : ℂ)) by ring,
            mul_div_cancel_left₀ _ h1Δ]
      rw [hftc, norm_div]
      have hnum : ‖(B : ℂ) * f (B : ℝ) - (X : ℂ) * f (X : ℝ)‖ ≤ 2 * (B : ℝ) := by
        calc ‖(B : ℂ) * f (B : ℝ) - (X : ℂ) * f (X : ℝ)‖
            ≤ ‖(B : ℂ) * f (B : ℝ)‖ + ‖(X : ℂ) * f (X : ℝ)‖ := norm_sub_le _ _
          _ = (B : ℝ) * 1 + (X : ℝ) * 1 := by
              rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
                hf_norm hB_pos, hf_norm hX_pos]
          _ ≤ 2 * (B : ℝ) := by linarith
      have hden : |Δ| ≤ ‖(1 : ℂ) + Complex.I * (Δ : ℂ)‖ := by
        have := Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * (Δ : ℂ))
        simpa only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add] using this
      exact div_le_div₀ (mul_nonneg (nn_ofNat 2) (Nat.cast_nonneg B)) hnum hΔ_pos hden
    have htrap_err :
        ‖(∑ k ∈ Finset.Ioc X B, f (k : ℝ)) + (f (X : ℝ) - f (B : ℝ)) / 2 -
          ∫ t in (X : ℝ)..(B : ℝ), f t‖ ≤
        (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ) := by
      rw [← hsum_id B hXB le_rfl]
      calc ‖∑ k ∈ Finset.Ico X B,
              ((f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t)‖
          ≤ ∑ k ∈ Finset.Ico X B,
              ‖(f (k : ℝ) + f ((k + 1 : ℕ) : ℝ)) / 2 - ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico X B,
              (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / t ^ 2 :=
            Finset.sum_le_sum fun k hk => trapezoid_rpow_it_unit (hX.trans (Finset.mem_Ico.mp hk).1)
        _ = (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) *
              ∑ k ∈ Finset.Ico X B, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (1 : ℝ) / t ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * ∫ t in (X : ℝ)..(B : ℝ), (1 : ℝ) / t ^ 2 := by
            rw [hsum_invsq B hXB le_rfl]
        _ ≤ (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) * (1 / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_invsq_eval
              (mul_nonneg (mul_nonneg nn_eighth (abs_nonneg Δ)) (by linarith [abs_nonneg Δ]))
        _ = (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ) := by ring
    have hbdry : ‖(f (X : ℝ) - f (B : ℝ)) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖f (X : ℝ) - f (B : ℝ)‖ ≤ 2 := by
        calc ‖f (X : ℝ) - f (B : ℝ)‖ ≤ ‖f (X : ℝ)‖ + ‖f (B : ℝ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [hf_norm hX_pos, hf_norm hB_pos]
          _ = 2 := one_add_one_eq_two
      linarith
    have hsum_cast : (∑ k ∈ Finset.Ioc X B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))) =
        ∑ k ∈ Finset.Ioc X B, f (k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => rfl
    rw [hsum_cast]
    have hdecomp : (∑ k ∈ Finset.Ioc X B, f (k : ℝ)) =
        ((∑ k ∈ Finset.Ioc X B, f (k : ℝ)) + (f (X : ℝ) - f (B : ℝ)) / 2 -
          ∫ t in (X : ℝ)..(B : ℝ), f t) +
        (∫ t in (X : ℝ)..(B : ℝ), f t) - (f (X : ℝ) - f (B : ℝ)) / 2 := by ring
    rw [hdecomp]
    calc ‖_ + _ - _‖
        ≤ ‖((∑ k ∈ Finset.Ioc X B, f (k : ℝ)) + (f (X : ℝ) - f (B : ℝ)) / 2 -
              ∫ t in (X : ℝ)..(B : ℝ), f t) + ∫ t in (X : ℝ)..(B : ℝ), f t‖ +
            ‖(f (X : ℝ) - f (B : ℝ)) / 2‖ := norm_sub_le _ _
      _ ≤ ‖(∑ k ∈ Finset.Ioc X B, f (k : ℝ)) + (f (X : ℝ) - f (B : ℝ)) / 2 -
              ∫ t in (X : ℝ)..(B : ℝ), f t‖ + ‖∫ t in (X : ℝ)..(B : ℝ), f t‖ +
            ‖(f (X : ℝ) - f (B : ℝ)) / 2‖ := by
            have := norm_add_le
              ((∑ k ∈ Finset.Ioc X B, f (k : ℝ)) + (f (X : ℝ) - f (B : ℝ)) / 2 -
                ∫ t in (X : ℝ)..(B : ℝ), f t)
              (∫ t in (X : ℝ)..(B : ℝ), f t)
            linarith
      _ ≤ (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ) + 2 * (B : ℝ) / |Δ| + 1 := by
            linarith [htrap_err, hint_f_le, hbdry]
      _ = 2 * (B : ℝ) / |Δ| + 1 + (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ) := by ring
  -- Split `Ioc A B` at `X = max A (min B ⌈|Δ|⌉₊)`.
  set X : ℕ := max A (min B ⌈|Δ|⌉₊)
  have hAX : A ≤ X := le_max_left A _
  have hXB : X ≤ B := max_le hAB (min_le_left B _)
  have hsplit : ∑ k ∈ Finset.Ioc A B, (k : ℂ) ^ (Complex.I * (Δ : ℂ)) =
      (∑ k ∈ Finset.Ioc A X, (k : ℂ) ^ (Complex.I * (Δ : ℂ))) +
        ∑ k ∈ Finset.Ioc X B, (k : ℂ) ^ (Complex.I * (Δ : ℂ)) := by
    have hu : Finset.Ioc A B = Finset.Ioc A X ∪ Finset.Ioc X B := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ioc A X) (Finset.Ioc X B) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hu, Finset.sum_union hd]
  rw [hsplit]
  have hhead : ‖∑ k ∈ Finset.Ioc A X, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤ |Δ| := by
    calc ‖∑ k ∈ Finset.Ioc A X, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖
        ≤ ∑ k ∈ Finset.Ioc A X, ‖(k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.Ioc A X, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast (show 0 < k by have := (Finset.mem_Ioc.mp hk).1; omega)
          exact hf_norm hk_pos
      _ = ((X - A : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      _ ≤ |Δ| := by
          by_cases hXA : X = A
          · rw [hXA, Nat.sub_self, Nat.cast_zero]; exact abs_nonneg Δ
          · have hX_lt_ceil : X ≤ ⌈|Δ|⌉₊ := by
              have : X = min B ⌈|Δ|⌉₊ := by
                rcases max_choice A (min B ⌈|Δ|⌉₊) with h | h
                · exact absurd h hXA
                · exact h
              rw [this]; exact min_le_right B _
            have hceil_lt : (⌈|Δ|⌉₊ : ℝ) < |Δ| + 1 := Nat.ceil_lt_add_one hΔ_pos.le
            have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
            have hX_leR : (X : ℝ) ≤ (⌈|Δ|⌉₊ : ℝ) := by exact_mod_cast hX_lt_ceil
            rw [Nat.cast_sub hAX]
            linarith
  have htail : ‖∑ k ∈ Finset.Ioc X B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
      2 * (B : ℝ) / |Δ| + 2 + |Δ| := by
    by_cases hXB_eq : X = B
    · rw [hXB_eq]
      simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, norm_zero]
      exact add_nonneg (add_nonneg (div_nonneg (mul_nonneg (nn_ofNat 2) (Nat.cast_nonneg B)) (abs_nonneg Δ))
        (nn_ofNat 2)) (abs_nonneg Δ)
    · have hX_lt_B : X < B := lt_of_le_of_ne hXB hXB_eq
      have hceil_le_X : ⌈|Δ|⌉₊ ≤ X := by
        have hmin_lt : min B ⌈|Δ|⌉₊ < B := lt_of_le_of_lt (le_max_right A _) hX_lt_B
        have hmin_eq : min B ⌈|Δ|⌉₊ = ⌈|Δ|⌉₊ := by
          rcases le_or_gt B ⌈|Δ|⌉₊ with h | h
          · rw [min_eq_left h] at hmin_lt; exact absurd hmin_lt (lt_irrefl B)
          · exact min_eq_right h.le
        exact hmin_eq ▸ le_max_right A _
      have hΔ_le_X : |Δ| ≤ (X : ℝ) := (Nat.le_ceil |Δ|).trans (by exact_mod_cast hceil_le_X)
      have hX_pos : (0 : ℝ) < (X : ℝ) := hΔ_pos.trans_le hΔ_le_X
      have hdiv_le : |Δ| / (X : ℝ) ≤ 1 := (div_le_one hX_pos).mpr hΔ_le_X
      have h1 := htrap_tail X (hA.trans hAX) hXB
      have h2 : (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ) ≤ (1 / 8 : ℝ) * (|Δ| + 1) := by
        calc (1 / 8 : ℝ) * |Δ| * (|Δ| + 1) / (X : ℝ)
            = (1 / 8 : ℝ) * (|Δ| + 1) * (|Δ| / (X : ℝ)) := by ring
          _ ≤ (1 / 8 : ℝ) * (|Δ| + 1) * 1 :=
              mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg nn_eighth (by linarith [abs_nonneg Δ]))
          _ = (1 / 8 : ℝ) * (|Δ| + 1) := mul_one _
      linarith
  calc ‖(∑ k ∈ Finset.Ioc A X, (k : ℂ) ^ (Complex.I * (Δ : ℂ))) +
          ∑ k ∈ Finset.Ioc X B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖
      ≤ ‖∑ k ∈ Finset.Ioc A X, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ +
          ‖∑ k ∈ Finset.Ioc X B, (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ := norm_add_le _ _
    _ ≤ |Δ| + (2 * (B : ℝ) / |Δ| + 2 + |Δ|) := add_le_add hhead htail
    _ ≤ 2 * (B : ℝ) / |Δ| + 4 + 2 * |Δ| := by linarith

/-- Elementary divisor bound `τ(Q) ≤ C_ε * Q ^ ε` for every `ε > 0` and `Q ≥ 1`. -/
theorem divisors_card_le_C_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ Q : ℕ, 1 ≤ Q → (Q.divisors.card : ℝ) ≤ C * (Q : ℝ) ^ ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := max 1 (1 / (ε * Real.log 2))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  set P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨K ^ P₀, pow_pos hK_pos P₀, fun Q hQ => ?_⟩
  have hQ0 : Q ≠ 0 := by omega
  -- Prime-power bound: for every prime `p` and `a : ℕ`,
  -- `(a + 1 : ℝ) ≤ (if p ≤ P₀ then K else 1) * ((p ^ a : ℕ) : ℝ) ^ ε`.
  have hpp : ∀ (p a : ℕ), p.Prime →
      ((a + 1 : ℕ) : ℝ) ≤ (if p ≤ P₀ then K else 1) * ((p ^ a : ℕ) : ℝ) ^ ε := by
    intro p a hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpow_eq : ((p ^ a : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ a := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le,
        mul_comm (a : ℝ) ε, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    rw [hpow_eq]
    split_ifs with hpP
    · have hge2 : (2 : ℝ) ^ ((a : ℝ) * ε) ≤ ((p : ℝ) ^ ε) ^ a := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ ε) a, ← Real.rpow_mul hp_pos.le, mul_comm ε (a : ℝ)]
        exact Real.rpow_le_rpow (nn_ofNat 2) hp2 (mul_nonneg (Nat.cast_nonneg a) hε.le)
      have hexp : 1 + (a : ℝ) * ε * Real.log 2 ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
        rw [Real.rpow_def_of_pos (pos_ofNat 2)]
        have := Real.add_one_le_exp (Real.log 2 * ((a : ℝ) * ε))
        linarith
      have hlin : (a : ℝ) + 1 ≤ K * (1 + (a : ℝ) * ε * Real.log 2) := by
        have hK_ge : 1 / (ε * Real.log 2) ≤ K := le_max_right _ _
        have h1 : (1 : ℝ) ≤ K * 1 := by linarith
        have h2 : (a : ℝ) ≤ K * ((a : ℝ) * ε * Real.log 2) := by
          have hmul := mul_le_mul_of_nonneg_right hK_ge
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg a) hε.le) hlog2_pos.le)
          have hcancel : 1 / (ε * Real.log 2) * ((a : ℝ) * ε * Real.log 2) = (a : ℝ) := by
            rw [show (a : ℝ) * ε * Real.log 2 = (a : ℝ) * (ε * Real.log 2) by ring,
              one_div_mul_eq_div, mul_div_cancel_right₀ _ (mul_ne_zero hε.ne' hlog2_pos.ne')]
          linarith
        linarith
      push_cast
      calc (a : ℝ) + 1 ≤ K * (1 + (a : ℝ) * ε * Real.log 2) := hlin
        _ ≤ K * (2 : ℝ) ^ ((a : ℝ) * ε) := mul_le_mul_of_nonneg_left hexp hK_pos.le
        _ ≤ K * ((p : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left hge2 hK_pos.le
    · rw [one_mul]
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hp_gt : (2 : ℝ) ^ (1 / ε) < (p : ℝ) := by
          have h1 : P₀ < p := not_le.mp hpP
          have h2 : (2 : ℝ) ^ (1 / ε) ≤ (P₀ : ℝ) := Nat.le_ceil _
          have h3 : (P₀ : ℝ) < (p : ℝ) := by exact_mod_cast h1
          linarith
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (nn_ofNat 2) _) hp_gt.le hε.le
        rw [← Real.rpow_mul (nn_ofNat 2), one_div_mul_cancel hε.ne',
          Real.rpow_one] at hpow
        exact hpow
      have ha_le : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      calc ((a + 1 : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast ha_le
        _ = (2 : ℝ) ^ a := by rw [Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (nn_ofNat 2) h2le a
  rw [Nat.card_divisors hQ0, Nat.cast_prod]
  calc ∏ p ∈ Q.primeFactors, ((Q.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ Q.primeFactors,
          ((if p ≤ P₀ then K else 1) * ((p ^ Q.factorization p : ℕ) : ℝ) ^ ε) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp =>
          hpp p (Q.factorization p) (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ Q.primeFactors, if p ≤ P₀ then K else 1) *
          ∏ p ∈ Q.primeFactors, ((p ^ Q.factorization p : ℕ) : ℝ) ^ ε :=
        Finset.prod_mul_distrib
    _ ≤ K ^ P₀ * (Q : ℝ) ^ ε := by
        have h1 : (∏ p ∈ Q.primeFactors, if p ≤ P₀ then K else 1) ≤ K ^ P₀ := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          refine pow_le_pow_right₀ hK1 ?_
          calc (Q.primeFactors.filter (· ≤ P₀)).card
              ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card fun p hp => by
                simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc] at hp ⊢
                exact ⟨hp.1.1.one_le, hp.2⟩
            _ = P₀ := by rw [Nat.card_Icc]; omega
        have h2 : ∏ p ∈ Q.primeFactors, ((p ^ Q.factorization p : ℕ) : ℝ) ^ ε = (Q : ℝ) ^ ε := by
          have hmul_pow := Real.finsetProd_rpow Q.primeFactors
            (fun p => ((p ^ Q.factorization p : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) ε
          rw [hmul_pow]
          congr 1
          have hfac := Nat.prod_factorization_pow_eq_self hQ0
          have hcast := congrArg (fun n : ℕ => (n : ℝ)) hfac
          simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod] using hcast
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg Q) _)

/-- Elementary lower bound on Euler's totient ratio: for every `Q ≥ 1`,
`1 / (4 * log (2 * Q)) ≤ φ(Q) / Q`. -/
theorem totient_div_ge_inv_four_log {Q : ℕ} (hQ : 1 ≤ Q) :
    (1 : ℝ) / (4 * Real.log (2 * (Q : ℝ))) ≤ (Nat.totient Q : ℝ) / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hφ_pos : (0 : ℝ) < (Nat.totient Q : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hQ)
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hlog_pos : 0 < Real.log (2 * (Q : ℝ)) := Real.log_pos (by linarith)
  have htot_eq : (Nat.totient Q : ℝ) = (Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hq := Nat.totient_eq_mul_prod_factors Q
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    simpa only [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast, one_div] using hr
  have hprod_pos : 0 < ∏ p ∈ Q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (pos_ofNat 2) hp2
    linarith
  have hsub : Q.primeFactors ⊆ (Finset.Icc 2 Q).filter Nat.Prime := by
    intro p hp
    have h1 := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1.1.two_le, Nat.le_of_dvd hQ h1.2.1⟩, h1.1⟩
  have hinv_le : (∏ p ∈ Q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ ≤ 4 * Real.log (2 * (Q : ℝ)) := by
    rw [← Finset.prod_inv_distrib]
    have hle_prod : ∏ p ∈ Q.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
        ∏ p ∈ (Finset.Icc 2 Q).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      rw [← Finset.prod_sdiff hsub]
      have hge1 : (1 : ℝ) ≤ ∏ p ∈ ((Finset.Icc 2 Q).filter Nat.Prime) \ Q.primeFactors,
          (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        have haux : ∀ s : Finset ℕ, (∀ p ∈ s, (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹) →
            (1 : ℝ) ≤ ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := fun s =>
          Finset.induction_on s (fun _ => by rw [Finset.prod_empty]) fun a t hat ih hall => by
            rw [Finset.prod_insert hat]
            have ha := hall a (Finset.mem_insert_self a t)
            have ht := ih fun p hp => hall p (Finset.mem_insert_of_mem hp)
            nlinarith
        refine haux _ fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
        have h1 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (pos_ofNat 2) hp2
          linarith
        exact (one_le_inv₀ h1).mpr (by linarith [div_pos zero_lt_one (show (0 : ℝ) < (p : ℝ) by linarith)])
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (pos_ofNat 2) hp2
        exact inv_nonneg.mpr (by linarith)) hge1
    exact hle_prod.trans (prod_one_sub_prime_inv_inv_le hQ)
  have hratio : (Nat.totient Q : ℝ) / (Q : ℝ) = ∏ p ∈ Q.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [htot_eq, mul_div_cancel_left₀ _ hQ_pos.ne']
  rw [hratio, one_div]
  have h := inv_anti₀ (inv_pos.mpr hprod_pos) hinv_le
  rwa [inv_inv] at h

end DualityAndElementary

/-! ## Section 2: Lemma 5.4 — Gram Matrix on Large-Value Set `E` under `QRH σ₀` -/

section Lemma54

/-- Normalized twisted Dirichlet polynomial `N_tilde(χ, τ)` on `(N₀, N₀']`. -/
noncomputable def N_tilde {Q : ℕ} (N₀ N₀' : ℕ) (β_seq : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (τ : ℝ) : ℂ :=
  (1 / (N₀ : ℂ)) * ∑ n ∈ Finset.Ioc N₀ N₀',
    β_seq n * χ n * (n : ℂ) ^ (Complex.I * (τ : ℂ))

/-- Helper: `χ n * conj (χ n) = if Nat.Coprime n Q then 1 else 0`. -/
private lemma char_mul_conj_self {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (n : ℕ) :
    χ n * starRingEnd ℂ (χ n) = if Nat.Coprime n Q then 1 else 0 := by
  split_ifs with hcop
  · have hu : IsUnit (n : ZMod Q) := (ZMod.isUnit_iff_coprime n Q).mpr hcop
    have hnorm : ‖χ (n : ZMod Q)‖ = 1 := by
      have h1 : ‖χ (n : ZMod Q)‖ ≤ 1 := χ.norm_le_one _
      have h2 : ‖χ ((n : ZMod Q)⁻¹)‖ ≤ 1 := χ.norm_le_one _
      have hprod : ‖χ (n : ZMod Q)‖ * ‖χ ((n : ZMod Q)⁻¹)‖ = 1 := by
        rw [← norm_mul, ← map_mul, mul_comm,
          (ZMod.inv_mul_eq_one_of_isUnit hu (n : ZMod Q)).mpr rfl, map_one, norm_one]
      nlinarith [norm_nonneg (χ (n : ZMod Q)), norm_nonneg (χ ((n : ZMod Q)⁻¹))]
    rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
  · have hnu : ¬ IsUnit (n : ZMod Q) := (ZMod.isUnit_iff_coprime n Q).not.mpr hcop
    rw [MulChar.map_nonunit χ hnu, zero_mul]

/-- Helper: `χ₁ n * conj (χ₂ n) = (χ₁ * χ₂⁻¹) n`. -/
private lemma char_mul_conj_eq_mul_inv {Q : ℕ} [NeZero Q]
    (χ₁ χ₂ : DirichletCharacter ℂ Q) (n : ℕ) :
    χ₁ n * starRingEnd ℂ (χ₂ n) = (χ₁ * χ₂⁻¹) n := by
  by_cases hu : IsUnit (n : ZMod Q)
  · rw [MulChar.mul_apply, ← RCLike.star_def, MulChar.star_apply']
  · rw [MulChar.map_nonunit χ₁ hu, MulChar.map_nonunit (χ₁ * χ₂⁻¹) hu, zero_mul]

/-- Helper: for `n ≥ 1`, `n^(I*τ₁) * conj(n^(I*τ₂)) = n^(I*(τ₁ - τ₂))`. -/
private lemma natCast_cpow_I_mul_conj {n : ℕ} (hn : 1 ≤ n) (τ₁ τ₂ : ℝ) :
    (n : ℂ) ^ (Complex.I * (τ₁ : ℂ)) * starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (τ₂ : ℂ))) =
      (n : ℂ) ^ (Complex.I * ((τ₁ - τ₂ : ℝ) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0,
    Complex.cpow_def_of_ne_zero hn0, hlog, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  ring

/-- Helper: same-character Gram entry bound via Möbius expansion of `1_{(n, Q) = 1}`
and `norm_sum_rpow_it_le`. -/
private lemma same_char_gram_entry_le {Q N₀ N₀' : ℕ} [NeZero Q]
    (_hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    ‖∑ n ∈ Finset.Ioc N₀ N₀',
      (if Nat.Coprime n Q then (1 : ℂ) else 0) * (n : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
      (4 * (N₀ : ℝ) / |Δ|) * (1 + Real.log (Q : ℝ)) +
        (Q.divisors.card : ℝ) * (4 + 2 * |Δ|) := by
  have hQ1 : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  -- Expand `1_{(n, Q) = 1} = ∑_{e ∣ Q, e ∣ n} μ(e)`.
  have hmob : ∀ n ∈ Finset.Ioc N₀ N₀',
      (if Nat.Coprime n Q then (1 : ℂ) else 0) =
        ∑ e ∈ Q.divisors, if e ∣ n then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0 := by
    intro n hn
    have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hg_pos : 0 < Nat.gcd n Q := Nat.gcd_pos_of_pos_left Q hn_pos
    have hsum := sum_divisors_moebius hg_pos
    have hfilt : Q.divisors.filter (· ∣ n) = (Nat.gcd n Q).divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨heQ, _⟩, hen⟩; exact ⟨⟨hen, heQ⟩, hg_pos.ne'⟩
      · rintro ⟨⟨hen, heQ⟩, _⟩; exact ⟨⟨heQ, (NeZero.ne Q)⟩, hen⟩
    rw [← Finset.sum_filter, hfilt]
    have hcast : ∑ e ∈ (Nat.gcd n Q).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) =
        ((∑ e ∈ (Nat.gcd n Q).divisors, ArithmeticFunction.moebius e : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hsum]
    simp only [Nat.coprime_iff_gcd_eq_one]
    split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
  have hswap :
      ∑ n ∈ Finset.Ioc N₀ N₀',
        (if Nat.Coprime n Q then (1 : ℂ) else 0) * (n : ℂ) ^ (Complex.I * (Δ : ℂ)) =
      ∑ e ∈ Q.divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * (e : ℂ) ^ (Complex.I * (Δ : ℂ)) *
          ∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (k : ℂ) ^ (Complex.I * (Δ : ℂ)) := by
    have h1 :
        ∑ n ∈ Finset.Ioc N₀ N₀',
          (if Nat.Coprime n Q then (1 : ℂ) else 0) * (n : ℂ) ^ (Complex.I * (Δ : ℂ)) =
        ∑ n ∈ Finset.Ioc N₀ N₀', ∑ e ∈ Q.divisors,
          (if e ∣ n then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * (n : ℂ) ^ (Complex.I * (Δ : ℂ))
           else 0) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hmob n hn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp only [zero_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hQ1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun n => n / e) (fun k => e * k) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      obtain ⟨⟨h1, h2⟩, hdvd⟩ := hn
      refine ⟨?_, Nat.div_le_div_right h2⟩
      exact (Nat.lt_div_iff_mul_lt' hdvd _).mpr (by
        have hmul := Nat.div_mul_le_self N₀ e
        rw [mul_comm] at hmul
        omega)
    · intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_filter] at hk ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right e k⟩
      · have := (Nat.div_lt_iff_lt_mul he_pos).mp hk.1
        linarith
      · exact (Nat.le_div_iff_mul_le he_pos).mp hk.2 |> fun h => by linarith
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro k _
      exact Nat.mul_div_cancel_left k he_pos
    · intro n hn
      have hdvd : e ∣ n := (Finset.mem_filter.mp hn).2
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' hdvd
      have hcpow : (n : ℂ) ^ (Complex.I * (Δ : ℂ)) =
          (e : ℂ) ^ (Complex.I * (Δ : ℂ)) * ((n / e : ℕ) : ℂ) ^ (Complex.I * (Δ : ℂ)) := by
        conv_lhs => rw [← hmul]
        have ha : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
        have hb : (0 : ℝ) ≤ ((n / e : ℕ) : ℝ) := Nat.cast_nonneg _
        simpa only [Nat.cast_mul, Complex.ofReal_natCast] using Complex.mul_cpow_ofReal_nonneg ha hb (Complex.I * (Δ : ℂ))
      rw [hcpow]; ring
  rw [hswap]
  have hterm_e : ∀ e ∈ Q.divisors,
      ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * (e : ℂ) ^ (Complex.I * (Δ : ℂ)) *
        ∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
      4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) + (4 + 2 * |Δ|) := by
    intro e he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hQ1
    have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hpref : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * (e : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos he_pos]
      have hre : (Complex.I * (Δ : ℂ)).re = 0 := re_I_mul_ofReal Δ
      rw [hre, Real.rpow_zero, mul_one]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
    rw [norm_mul]
    have hinner : ‖∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
        4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) + (4 + 2 * |Δ|) := by
      by_cases hlt : N₀ / e < N₀' / e
      · by_cases hzero : N₀ / e = 0
        · have hN₀_lt_e : N₀ < e := (Nat.div_eq_zero_iff_lt he_pos).mp hzero
          have hN₀'_div : N₀' / e ≤ 1 := by
            have : N₀' < 2 * e := by omega
            exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul he_pos).mpr (by omega))
          have hcard : (Finset.Ioc (N₀ / e) (N₀' / e)).card ≤ 1 := by
            rw [Nat.card_Ioc]; omega
          calc ‖∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖
              ≤ ∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), ‖(k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (1 : ℝ) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
                rw [Complex.norm_natCast_cpow_of_pos hk_pos]
                have hre : (Complex.I * (Δ : ℂ)).re = 0 := re_I_mul_ofReal Δ
                rw [hre, Real.rpow_zero]
            _ = ((Finset.Ioc (N₀ / e) (N₀' / e)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 1 := by exact_mod_cast hcard
            _ ≤ 4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) + (4 + 2 * |Δ|) := by
                have : 0 ≤ 4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) :=
                  div_nonneg (mul_nonneg (nn_ofNat 4) (Nat.cast_nonneg N₀))
                    (mul_nonneg (Nat.cast_nonneg e) (abs_nonneg Δ))
                linarith
        · have h1 : 1 ≤ N₀ / e := Nat.pos_of_ne_zero hzero
          have hbd := norm_sum_rpow_it_le h1 (le_of_lt hlt) hΔ
          have hdiv_le : ((N₀' / e : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) / (e : ℝ) := by
            calc ((N₀' / e : ℕ) : ℝ) ≤ (N₀' : ℝ) / (e : ℝ) := Nat.cast_div_le
              _ ≤ (2 * (N₀ : ℝ)) / (e : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hN₀') he_posR.le
          have hterm1 : 2 * ((N₀' / e : ℕ) : ℝ) / |Δ| ≤ 4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) := by
            calc 2 * ((N₀' / e : ℕ) : ℝ) / |Δ|
                ≤ 2 * (2 * (N₀ : ℝ) / (e : ℝ)) / |Δ| :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (nn_ofNat 2)) (abs_nonneg Δ)
              _ = 4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) := by ring
          linarith
      · have hemp : Finset.Ioc (N₀ / e) (N₀' / e) = ∅ := Finset.Ioc_eq_empty hlt
        rw [hemp, Finset.sum_empty, norm_zero]
        exact add_nonneg (div_nonneg (mul_nonneg (nn_ofNat 4) (Nat.cast_nonneg N₀))
          (mul_nonneg (Nat.cast_nonneg e) (abs_nonneg Δ))) (by linarith [abs_nonneg Δ])
    exact (mul_le_mul hpref hinner (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hharm : ∑ e ∈ Q.divisors, (1 : ℝ) / (e : ℝ) ≤ 1 + Real.log (Q : ℝ) := by
    calc ∑ e ∈ Q.divisors, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ Finset.Icc 1 Q, (1 : ℝ) / (e : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => div_nonneg zero_le_one (Nat.cast_nonneg e))
          intro e he
          have hd := (Nat.mem_divisors.mp he).1
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hQ1, Nat.le_of_dvd hQ1 hd⟩
      _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log hQ1
  calc ‖∑ e ∈ Q.divisors,
          ((ArithmeticFunction.moebius e : ℤ) : ℂ) * (e : ℂ) ^ (Complex.I * (Δ : ℂ)) *
            ∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖
      ≤ ∑ e ∈ Q.divisors,
          ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * (e : ℂ) ^ (Complex.I * (Δ : ℂ)) *
            ∑ k ∈ Finset.Ioc (N₀ / e) (N₀' / e), (k : ℂ) ^ (Complex.I * (Δ : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ e ∈ Q.divisors, (4 * (N₀ : ℝ) / ((e : ℝ) * |Δ|) + (4 + 2 * |Δ|)) :=
        Finset.sum_le_sum hterm_e
    _ = (4 * (N₀ : ℝ) / |Δ|) * (∑ e ∈ Q.divisors, (1 : ℝ) / (e : ℝ)) +
          (Q.divisors.card : ℝ) * (4 + 2 * |Δ|) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ (4 * (N₀ : ℝ) / |Δ|) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * (4 + 2 * |Δ|) :=
        add_le_add (mul_le_mul_of_nonneg_left hharm
          (div_nonneg (mul_nonneg (nn_ofNat 4) (Nat.cast_nonneg N₀)) (abs_nonneg Δ))) le_rfl

/-- Same-character Gram row sum bound extracted from `major_arc_gram_parity`. -/
private lemma major_arc_gram_same_char_sum
    {Q N₀ N₀' : ℕ} [NeZero Q] (hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀)
    {T : ℝ} (hT : 1 ≤ T)
    (E₀ : Finset (DirichletCharacter ℂ Q × ℤ))
    (hE₀_par : ∀ p₁ ∈ E₀, ∀ p₂ ∈ E₀, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2|)
    (τ_pt : DirichletCharacter ℂ Q × ℤ → ℝ)
    (hτ : ∀ p ∈ E₀, τ_pt p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T)
    {r : DirichletCharacter ℂ Q × ℤ} (hr : r ∈ E₀) :
    ∑ r' ∈ (E₀.erase r).filter (fun r' => r'.1 = r.1),
      ‖∑ n ∈ Finset.Ioc N₀ N₀',
        (r.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r : ℂ))) *
          starRingEnd ℂ (r'.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))‖ ≤
      64 * (N₀ : ℝ) * (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
        48 * (Q.divisors.card : ℝ) * T ^ 2 := by
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
  have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  let E_same := (E₀.erase r).filter (fun r' => r'.1 = r.1)
  have hsep : ∀ r' ∈ E_same,
      ((r.2 - r'.2).natAbs : ℝ) / 2 ≤ |τ_pt r - τ_pt r'| ∧
      1 ≤ |τ_pt r - τ_pt r'| ∧
      |τ_pt r - τ_pt r'| ≤ 2 * T ∧
      1 ≤ (r.2 - r'.2).natAbs ∧
      (r.2 - r'.2).natAbs ≤ ⌊2 * T + 1⌋₊ := by
    intro r' hr'
    simp only [E_same, Finset.mem_filter, Finset.mem_erase] at hr'
    rcases hr' with ⟨⟨hne, hr'E⟩, hχeq⟩
    have hj_ne : r.2 ≠ r'.2 := fun hj => hne (Prod.ext hχeq hj.symm)
    have hgapZ : (2 : ℤ) ≤ |r.2 - r'.2| := hE₀_par r hr r' hr'E hχeq.symm hj_ne
    have hnat2 : 2 ≤ (r.2 - r'.2).natAbs := by
      have : (2 : ℤ) ≤ ((r.2 - r'.2).natAbs : ℤ) := by rwa [Int.natCast_natAbs]
      exact_mod_cast this
    have hm1 := hτ r hr
    have hm2 := hτ r' hr'E
    have hgapR : ((r.2 - r'.2).natAbs : ℝ) = |(r.2 : ℝ) - (r'.2 : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    have hdiff_lo : ((r.2 - r'.2).natAbs : ℝ) - 1 ≤ |τ_pt r - τ_pt r'| := by
      rw [hgapR]
      rcases le_or_gt (r.2 : ℝ) (r'.2 : ℝ) with hle | hgt
      · rw [abs_of_nonpos (by linarith)]
        have h1 : (r'.2 : ℝ) - (r.2 : ℝ) - 1 ≤ τ_pt r' - τ_pt r := by linarith [hm1.1.2, hm2.1.1]
        have h2 : τ_pt r' - τ_pt r ≤ |τ_pt r - τ_pt r'| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith [h1, h2]
      · rw [abs_of_pos (by linarith)]
        have h1 : (r.2 : ℝ) - (r'.2 : ℝ) - 1 ≤ τ_pt r - τ_pt r' := by linarith [hm2.1.2, hm1.1.1]
        exact h1.trans (le_abs_self _)
    have hhalf : ((r.2 - r'.2).natAbs : ℝ) / 2 ≤ ((r.2 - r'.2).natAbs : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((r.2 - r'.2).natAbs : ℝ) := by exact_mod_cast hnat2
      linarith
    have h1le : 1 ≤ |τ_pt r - τ_pt r'| := by
      have : (2 : ℝ) ≤ ((r.2 - r'.2).natAbs : ℝ) := by exact_mod_cast hnat2
      linarith
    have h2T : |τ_pt r - τ_pt r'| ≤ 2 * T := by
      rw [abs_le]
      constructor <;> linarith [hm1.2.1, hm1.2.2, hm2.2.1, hm2.2.2]
    have hle_fl : (r.2 - r'.2).natAbs ≤ ⌊2 * T + 1⌋₊ := by
      apply Nat.le_floor
      rw [hgapR, abs_le]
      constructor <;> linarith [hm1.1.1, hm1.1.2, hm1.2.1, hm1.2.2,
        hm2.1.1, hm2.1.2, hm2.2.1, hm2.2.2]
    exact ⟨hhalf.trans hdiff_lo, h1le, h2T, by omega, hle_fl⟩
  have hterm_same : ∀ r' ∈ E_same,
      ‖∑ n ∈ Finset.Ioc N₀ N₀',
        (r.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r : ℂ))) *
          starRingEnd ℂ (r'.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))‖ ≤
        (4 * (N₀ : ℝ) / |τ_pt r - τ_pt r'|) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * (4 + 4 * T) := by
    intro r' hr'
    have hχeq : r'.1 = r.1 := (Finset.mem_filter.mp hr').2
    have ⟨_, h1le, h2T, _, _⟩ := hsep r' hr'
    have hΔne : τ_pt r - τ_pt r' ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1le; linarith
    have hsum_eq :
        ∑ n ∈ Finset.Ioc N₀ N₀',
          (r.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r : ℂ))) *
            starRingEnd ℂ (r'.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ))) =
        ∑ n ∈ Finset.Ioc N₀ N₀',
          (if Nat.Coprime n Q then (1 : ℂ) else 0) *
            (n : ℂ) ^ (Complex.I * ((τ_pt r - τ_pt r' : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      rw [hχeq, map_mul,
        show r.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r : ℂ)) *
            (starRingEnd ℂ (r.1 n) * starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))) =
          (r.1 n * starRingEnd ℂ (r.1 n)) *
            ((n : ℂ) ^ (Complex.I * (τ_pt r : ℂ)) *
              starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))) by ring,
        char_mul_conj_self, natCast_cpow_I_mul_conj hn1]
    rw [hsum_eq]
    have hbd := same_char_gram_entry_le (Q := Q) hN₀ hN₀' hΔne
    have hQcard_nn : (0 : ℝ) ≤ (Q.divisors.card : ℝ) := Nat.cast_nonneg _
    have hTbd : (Q.divisors.card : ℝ) * (4 + 2 * |τ_pt r - τ_pt r'|) ≤
        (Q.divisors.card : ℝ) * (4 + 4 * T) :=
      mul_le_mul_of_nonneg_left (by linarith) hQcard_nn
    linarith
  have hinv_sum : ∑ r' ∈ E_same, 1 / |τ_pt r - τ_pt r'| ≤ 16 * (1 + Real.log (2 * T)) := by
    set K_T : ℕ := ⌊2 * T + 1⌋₊
    have hKT1 : 1 ≤ K_T := Nat.le_floor (by push_cast; linarith)
    have hmaps : ∀ r' ∈ E_same, (r.2 - r'.2).natAbs ∈ Finset.Icc 1 K_T := fun r' hr' =>
      Finset.mem_Icc.mpr ⟨(hsep r' hr').2.2.2.1, (hsep r' hr').2.2.2.2⟩
    have hfiber_card : ∀ m ∈ Finset.Icc 1 K_T,
        (E_same.filter (fun r' => (r.2 - r'.2).natAbs = m)).card ≤ 2 := by
      intro m _
      have hsub : E_same.filter (fun r' => (r.2 - r'.2).natAbs = m) ⊆
          ({(r.1, r.2 - (m : ℤ)), (r.1, r.2 + (m : ℤ))} : Finset _) := by
        intro r' hr'
        simp only [Finset.mem_filter, E_same, Finset.mem_insert, Finset.mem_singleton] at hr' ⊢
        have hχ : r'.1 = r.1 := hr'.1.2
        have habs : (r.2 - r'.2).natAbs = m := hr'.2
        have hcases : r.2 - r'.2 = (m : ℤ) ∨ r.2 - r'.2 = -(m : ℤ) := by
          have := Int.natAbs_eq (r.2 - r'.2)
          omega
        rcases hcases with h1 | h2
        · left; exact Prod.ext hχ (by omega)
        · right; exact Prod.ext hχ (by omega)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hterm_inv : ∀ r' ∈ E_same,
        1 / |τ_pt r - τ_pt r'| ≤ 2 / ((r.2 - r'.2).natAbs : ℝ) := by
      intro r' hr'
      have ⟨hlo, _, _, hm1, _⟩ := hsep r' hr'
      have hm_pos : (0 : ℝ) < ((r.2 - r'.2).natAbs : ℝ) := by exact_mod_cast hm1
      calc 1 / |τ_pt r - τ_pt r'|
          ≤ 1 / (((r.2 - r'.2).natAbs : ℝ) / 2) :=
            one_div_le_one_div_of_le (half_pos hm_pos) hlo
        _ = 2 / ((r.2 - r'.2).natAbs : ℝ) := by ring
    have hlog_KT : 1 + Real.log (K_T : ℝ) ≤ 2 * (1 + Real.log (2 * T)) := by
      have hKT_le : (K_T : ℝ) ≤ 3 * T := by
        have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * T + 1)
        linarith
      have hKT_pos : (0 : ℝ) < (K_T : ℝ) := by exact_mod_cast hKT1
      have h1 : Real.log (K_T : ℝ) ≤ Real.log (3 * T) := Real.log_le_log hKT_pos hKT_le
      have h2 : Real.log (3 * T) = Real.log (2 * T) + Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_mul (by linarith) (div_ne_zero (ne_zero_ofNat 3) (ne_zero_ofNat 2))]; congr 1; ring
      have h3 : Real.log (3 / 2 : ℝ) ≤ 1 :=
        (Real.log_le_sub_one_of_pos (div_pos (pos_ofNat 3) (pos_ofNat 2))).trans (by linarith)
      linarith
    calc ∑ r' ∈ E_same, 1 / |τ_pt r - τ_pt r'|
        ≤ ∑ r' ∈ E_same, 2 / ((r.2 - r'.2).natAbs : ℝ) := Finset.sum_le_sum hterm_inv
      _ = ∑ m ∈ Finset.Icc 1 K_T,
            ∑ r' ∈ E_same.filter (fun r' => (r.2 - r'.2).natAbs = m),
              2 / ((r.2 - r'.2).natAbs : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ m ∈ Finset.Icc 1 K_T,
            ((E_same.filter (fun r' => (r.2 - r'.2).natAbs = m)).card : ℝ) * (2 / (m : ℝ)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have hcongr : ∀ r' ∈ E_same.filter (fun r' => (r.2 - r'.2).natAbs = m),
              (2 : ℝ) / ((r.2 - r'.2).natAbs : ℝ) = 2 / (m : ℝ) := fun r' hr' => by
            rw [(Finset.mem_filter.mp hr').2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Icc 1 K_T, 2 * (2 / (m : ℝ)) := by
          refine Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card m hm)
              (div_nonneg (nn_ofNat 2) (Nat.cast_nonneg m))
      _ = 4 * ∑ m ∈ Finset.Icc 1 K_T, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ 4 * (1 + Real.log (K_T : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hKT1) (nn_ofNat 4)
      _ ≤ 4 * (2 * (1 + Real.log (2 * T))) := by linarith
      _ ≤ 16 * (1 + Real.log (2 * T)) := by linarith
  have hcard_same : (E_same.card : ℝ) ≤ 6 * T := by
    have hsub : E_same.image Prod.snd ⊆ Finset.Icc (⌊-T⌋ - 1) ⌈T⌉ := by
      intro j hj
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hj
      have hr'E := (Finset.mem_erase.mp (Finset.mem_filter.mp hr').1).2
      have hm := hτ r' hr'E
      rw [Finset.mem_Icc]
      have hlo : (⌊-T⌋ - 1 : ℤ) ≤ r'.2 := by
        have h1 : (⌊-T⌋ : ℝ) ≤ -T := Int.floor_le (-T)
        have h2 : -T ≤ (r'.2 : ℝ) + 1 := hm.2.1.trans hm.1.2
        have h3 : ((⌊-T⌋ - 1 : ℤ) : ℝ) ≤ (r'.2 : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      have hhi : r'.2 ≤ ⌈T⌉ := by
        have h1 : (r'.2 : ℝ) ≤ T := hm.1.1.trans hm.2.2
        have h2 : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
        exact_mod_cast (h1.trans h2)
      exact ⟨hlo, hhi⟩
    have hinj : Set.InjOn Prod.snd (E_same : Set (DirichletCharacter ℂ Q × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      exact Prod.ext (h1.trans h2.symm) heq
    have hcard_nat : E_same.card ≤ (Finset.Icc (⌊-T⌋ - 1) ⌈T⌉).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hIcc_le : ((Finset.Icc (⌊-T⌋ - 1) ⌈T⌉).card : ℝ) ≤ 6 * T := by
      rw [Int.card_Icc]
      have hdiff_nn : 0 ≤ ⌈T⌉ + 1 - (⌊-T⌋ - 1) := by
        have h1 : (⌊-T⌋ : ℝ) ≤ -T := Int.floor_le (-T)
        have h2 : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
        have h3 : (⌊-T⌋ : ℝ) ≤ (⌈T⌉ : ℝ) := by linarith
        have h4 : ⌊-T⌋ ≤ ⌈T⌉ := by exact_mod_cast h3
        omega
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hdiff_nn]
      have hfl_gt : -T - 1 < (⌊-T⌋ : ℝ) := Int.sub_one_lt_floor (-T)
      have hcl_lt : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
      push_cast
      linarith
    exact (by exact_mod_cast hcard_nat : (E_same.card : ℝ) ≤ _).trans hIcc_le
  calc ∑ r' ∈ E_same,
        ‖∑ n ∈ Finset.Ioc N₀ N₀',
          (r.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r : ℂ))) *
            starRingEnd ℂ (r'.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))‖
      ≤ ∑ r' ∈ E_same,
          ((4 * (N₀ : ℝ) / |τ_pt r - τ_pt r'|) * (1 + Real.log (Q : ℝ)) +
            (Q.divisors.card : ℝ) * (4 + 4 * T)) := Finset.sum_le_sum hterm_same
    _ = 4 * (N₀ : ℝ) * (1 + Real.log (Q : ℝ)) * (∑ r' ∈ E_same, 1 / |τ_pt r - τ_pt r'|) +
          (E_same.card : ℝ) * ((Q.divisors.card : ℝ) * (4 + 4 * T)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun r' _ => by ring
    _ ≤ 4 * (N₀ : ℝ) * (1 + Real.log (Q : ℝ)) * (16 * (1 + Real.log (2 * T))) +
          (6 * T) * ((Q.divisors.card : ℝ) * (4 + 4 * T)) :=
        add_le_add (mul_le_mul_of_nonneg_left hinv_sum
          (mul_nonneg (mul_nonneg (nn_ofNat 4) (Nat.cast_nonneg N₀)) (by linarith)))
          (mul_le_mul_of_nonneg_right hcard_same
            (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
    _ ≤ 64 * (N₀ : ℝ) * (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
          48 * (Q.divisors.card : ℝ) * T ^ 2 := by
        have hQnn : (0 : ℝ) ≤ (Q.divisors.card : ℝ) := Nat.cast_nonneg _
        have hTsq : (6 * T) * (4 + 4 * T) ≤ 48 * T ^ 2 := by nlinarith
        nlinarith

/-- Parity-separated helper for Lemma 5.4 (`major_arc_gram_bound`). -/
private lemma major_arc_gram_parity {σ₀ ε : ℝ} (_hQRH : QRH σ₀) (hε : 0 < ε)
    {C_char : ℝ} (hC_char_pos : 0 < C_char)
    (hC_char : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 →
      ∀ (Δ : ℝ) (N₀ N₀' : ℕ), 1 ≤ N₀ → N₀ < N₀' → N₀' ≤ 2 * N₀ →
        ‖∑ n ∈ Finset.Ioc N₀ N₀', χ n * (n : ℂ) ^ (Complex.I * (Δ : ℂ))‖ ≤
          C_char * (N₀ : ℝ) ^ ((1 + σ₀) / 2) * ((Q : ℝ) * ((N₀ : ℝ) + |Δ| + 3)) ^ ε)
    {Q N₀ N₀' : ℕ} [NeZero Q] (hN₀ : 1 ≤ N₀) (hN₀_lt : N₀ < N₀') (hN₀' : N₀' ≤ 2 * N₀)
    {T B_β : ℝ} (hT : 1 ≤ T) (_hB : 0 ≤ B_β)
    (β_seq : ℕ → ℂ) (hβ : ∀ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ≤ B_β)
    (E₀ : Finset (DirichletCharacter ℂ Q × ℤ))
    (hE₀_par : ∀ p₁ ∈ E₀, ∀ p₂ ∈ E₀, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2|)
    (τ_pt : DirichletCharacter ℂ Q × ℤ → ℝ)
    (hτ : ∀ p ∈ E₀, τ_pt p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T) :
    ∑ p ∈ E₀, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 ≤
      (max 65 C_char) * B_β ^ 2 *
        ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
          (E₀.card : ℝ) * (N₀ : ℝ) ^ ((1 + σ₀) / 2 - 1) *
            ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) := by
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQ1
  have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  let σ₁ : ℝ := (1 + σ₀) / 2
  let x : (DirichletCharacter ℂ Q × ℤ) → ℕ → ℂ := fun p n =>
    p.1 n * (n : ℂ) ^ (Complex.I * (τ_pt p : ℂ))
  -- Factor `1 / N₀^2` out of `∑ p ∈ E₀, ‖N_tilde ...‖^2`.
  have hfactor : ∑ p ∈ E₀, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 =
      (1 / (N₀ : ℝ) ^ 2) * ∑ p ∈ E₀, ‖∑ n ∈ Finset.Ioc N₀ N₀', β_seq n * x p n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold N_tilde
    have hsum : ∑ n ∈ Finset.Ioc N₀ N₀', β_seq n * p.1 n * (n : ℂ) ^ (Complex.I * (τ_pt p : ℂ)) =
        ∑ n ∈ Finset.Ioc N₀ N₀', β_seq n * x p n :=
      Finset.sum_congr rfl fun n _ => by dsimp only [x]; ring
    rw [hsum, norm_mul, one_div, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, one_div]
  rw [hfactor]
  set G_max : ℝ :=
    (N₀ : ℝ) +
      64 * (N₀ : ℝ) * (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
      48 * (Q.divisors.card : ℝ) * T ^ 2 +
      (E₀.card : ℝ) * C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε
  have hG0 : 0 ≤ G_max :=
    add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg N₀)
      (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 64) (Nat.cast_nonneg N₀)) (by linarith)) (by linarith)))
      (mul_nonneg (mul_nonneg (nn_ofNat 48) (Nat.cast_nonneg _)) (sq_nonneg T)))
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_char_pos.le)
        (Real.rpow_nonneg (Nat.cast_nonneg N₀) _))
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg Q) (by linarith [Nat.cast_nonneg (α := ℝ) N₀])) _))
  -- Bound each Gram row sum by `G_max`.
  have hrow : ∀ r ∈ E₀,
      ∑ r' ∈ E₀, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖ ≤ G_max := by
    intro r hr
    let E_same := (E₀.erase r).filter (fun r' => r'.1 = r.1)
    let E_diff := (E₀.erase r).filter (fun r' => r'.1 ≠ r.1)
    have hsplit : ∑ r' ∈ E₀, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖ =
        ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r n)‖ +
          (∑ r' ∈ E_same, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖) +
          (∑ r' ∈ E_diff, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖) := by
      rw [← Finset.add_sum_erase E₀ _ hr,
        ← Finset.sum_filter_add_sum_filter_not (E₀.erase r) (fun r' => r'.1 = r.1)]
      ring
    rw [hsplit]
    -- Part 1: Diagonal `r' = r`.
    have hdiag : ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r n)‖ ≤ (N₀ : ℝ) := by
      calc ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r n)‖
          ≤ ∑ n ∈ Finset.Ioc N₀ N₀', ‖x r n * starRingEnd ℂ (x r n)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ioc N₀ N₀', (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [norm_mul, Complex.norm_conj]
            have hx1 : ‖x r n‖ ≤ 1 := by
              dsimp only [x]
              rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos]
              have hre : (Complex.I * (τ_pt r : ℂ)).re = 0 := re_I_mul_ofReal (τ_pt r)
              rw [hre, Real.rpow_zero, mul_one]
              exact r.1.norm_le_one n
            nlinarith [norm_nonneg (x r n)]
        _ = ((N₀' - N₀ : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
        _ ≤ (N₀ : ℝ) := by exact_mod_cast (show N₀' - N₀ ≤ N₀ by omega)
    -- Part 2: Same character `r' ∈ E_same`.
    have hsame : ∑ r' ∈ E_same, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖ ≤
        64 * (N₀ : ℝ) * (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
          48 * (Q.divisors.card : ℝ) * T ^ 2 :=
      major_arc_gram_same_char_sum hN₀ hN₀' hT E₀ hE₀_par τ_pt hτ hr
    -- Part 3: Different character `r' ∈ E_diff`.
    have hdiff : ∑ r' ∈ E_diff, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖ ≤
        (E₀.card : ℝ) * C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε := by
      have hterm_diff : ∀ r' ∈ E_diff,
          ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖ ≤
            C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε := by
        intro r' hr'
        simp only [E_diff, Finset.mem_filter, Finset.mem_erase] at hr'
        rcases hr' with ⟨⟨_, hr'E⟩, hχne⟩
        set ψ : DirichletCharacter ℂ Q := r.1 * (r'.1)⁻¹
        have hψ_ne : ψ ≠ 1 := by
          intro h1
          apply hχne
          have hmul : r.1 * (r'.1)⁻¹ * r'.1 = 1 * r'.1 := congrArg (· * r'.1) h1
          rw [mul_assoc, inv_mul_cancel, mul_one, one_mul] at hmul
          exact hmul.symm
        have hsum_eq :
            ∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n) =
            ∑ n ∈ Finset.Ioc N₀ N₀',
              ψ n * (n : ℂ) ^ (Complex.I * ((τ_pt r - τ_pt r' : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          dsimp only [x, ψ]
          rw [map_mul,
            show r.1 n * (n : ℂ) ^ (Complex.I * (τ_pt r : ℂ)) *
                (starRingEnd ℂ (r'.1 n) * starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))) =
              (r.1 n * starRingEnd ℂ (r'.1 n)) *
                ((n : ℂ) ^ (Complex.I * (τ_pt r : ℂ)) *
                  starRingEnd ℂ ((n : ℂ) ^ (Complex.I * (τ_pt r' : ℂ)))) by ring,
            char_mul_conj_eq_mul_inv, natCast_cpow_I_mul_conj hn1]
        rw [hsum_eq]
        have hbd := hC_char Q ψ hψ_ne (τ_pt r - τ_pt r') N₀ N₀' hN₀ hN₀_lt hN₀'
        have hm1 := (hτ r hr).2
        have hm2 := (hτ r' hr'E).2
        have hΔle : |τ_pt r - τ_pt r'| ≤ 2 * T := by
          rw [abs_le]; constructor <;> linarith [hm1.1, hm1.2, hm2.1, hm2.2]
        refine hbd.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg Q)
              (by linarith [Nat.cast_nonneg (α := ℝ) N₀, abs_nonneg (τ_pt r - τ_pt r')]))
            (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)) hε.le)
          (mul_nonneg hC_char_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N₀) _)))
      have hcard_le : (E_diff.card : ℝ) ≤ (E₀.card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          ((Finset.filter_subset _ _).trans (Finset.erase_subset r E₀))
      calc ∑ r' ∈ E_diff, ‖∑ n ∈ Finset.Ioc N₀ N₀', x r n * starRingEnd ℂ (x r' n)‖
          ≤ ∑ _r' ∈ E_diff,
              (C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) :=
            Finset.sum_le_sum hterm_diff
        _ = (E_diff.card : ℝ) *
              (C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (E₀.card : ℝ) *
              (C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) :=
            mul_le_mul_of_nonneg_right hcard_le
              (mul_nonneg (mul_nonneg hC_char_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N₀) _))
                (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg Q) (by linarith [Nat.cast_nonneg (α := ℝ) N₀])) _))
        _ = (E₀.card : ℝ) * C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε := by
            ring
    dsimp only [G_max]
    linarith [hdiag, hsame, hdiff]
  -- Apply `duality_gram_bound` and bound `∑ ‖β_seq n‖^2 ≤ N₀ * B_β^2`.
  have hdual := duality_gram_bound E₀ (Finset.Ioc N₀ N₀') β_seq x hG0 hrow
  have hL2 : ∑ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ^ 2 ≤ (N₀ : ℝ) * B_β ^ 2 := by
    calc ∑ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ^ 2
        ≤ ∑ _n ∈ Finset.Ioc N₀ N₀', B_β ^ 2 :=
          Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hβ n hn) 2
      _ = ((N₀' - N₀ : ℕ) : ℝ) * B_β ^ 2 := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (N₀ : ℝ) * B_β ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show N₀' - N₀ ≤ N₀ by omega)) (sq_nonneg _)
  have hG_div : G_max / (N₀ : ℝ) ≤
      (max 65 C_char) *
        ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
          (E₀.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) := by
    have hpow_div : (N₀ : ℝ) ^ σ₁ / (N₀ : ℝ) = (N₀ : ℝ) ^ (σ₁ - 1) := by
      rw [Real.rpow_sub hN₀_pos, Real.rpow_one]
    have h1le : (1 : ℝ) ≤ (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) := by
      nlinarith
    have h65 : (65 : ℝ) ≤ max 65 C_char := le_max_left _ _
    have hCc : C_char ≤ max 65 C_char := le_max_right _ _
    dsimp only [G_max]
    rw [add_div, add_div, add_div, div_self hN₀_pos.ne',
      show 64 * (N₀ : ℝ) * (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) / (N₀ : ℝ) =
        64 * ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ))) by
        rw [show 64 * (N₀ : ℝ) * (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) =
            64 * ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ))) * (N₀ : ℝ) by ring,
          mul_div_cancel_right₀ _ hN₀_pos.ne'],
      show 48 * (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) =
        48 * ((Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ)) by ring,
      show (E₀.card : ℝ) * C_char * (N₀ : ℝ) ^ σ₁ * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε / (N₀ : ℝ) =
        C_char * ((E₀.card : ℝ) * ((N₀ : ℝ) ^ σ₁ / (N₀ : ℝ)) *
          ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) by ring,
      hpow_div]
    have ht1 : (0 : ℝ) ≤ (1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    have ht2 : (0 : ℝ) ≤ (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg T)) (Nat.cast_nonneg N₀)
    have ht3 : (0 : ℝ) ≤ (E₀.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) *
        ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N₀) _))
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg Q) (by linarith [Nat.cast_nonneg (α := ℝ) N₀])) _)
    nlinarith
  calc (1 / (N₀ : ℝ) ^ 2) * ∑ p ∈ E₀, ‖∑ n ∈ Finset.Ioc N₀ N₀', β_seq n * x p n‖ ^ 2
      ≤ (1 / (N₀ : ℝ) ^ 2) * (G_max * ∑ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdual (div_nonneg zero_le_one (sq_nonneg _))
    _ ≤ (1 / (N₀ : ℝ) ^ 2) * (G_max * ((N₀ : ℝ) * B_β ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 hG0) (div_nonneg zero_le_one (sq_nonneg _))
    _ = B_β ^ 2 * (G_max / (N₀ : ℝ)) := by
        rw [sq, show (1 / ((N₀ : ℝ) * (N₀ : ℝ))) * (G_max * ((N₀ : ℝ) * B_β ^ 2)) =
            B_β ^ 2 * (G_max * (N₀ : ℝ) / ((N₀ : ℝ) * (N₀ : ℝ))) by ring,
          mul_div_mul_right _ _ hN₀_pos.ne']
    _ ≤ B_β ^ 2 * ((max 65 C_char) *
          ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
            (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
            (E₀.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε)) :=
        mul_le_mul_of_nonneg_left hG_div (sq_nonneg _)
    _ = (max 65 C_char) * B_β ^ 2 *
          ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
            (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
            (E₀.card : ℝ) * (N₀ : ℝ) ^ ((1 + σ₀) / 2 - 1) *
              ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) := by ring

/-- **Lemma 5.4 (Gram Matrix on Large-Value Set `E` under `QRH σ₀`)**. -/
theorem major_arc_gram_bound {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q N₀ N₀' : ℕ) [NeZero Q],
      1 ≤ N₀ → N₀ < N₀' → N₀' ≤ 2 * N₀ →
      ∀ {T B_β : ℝ}, 1 ≤ T → 0 ≤ B_β →
      ∀ (β_seq : ℕ → ℂ), (∀ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ≤ B_β) →
      ∀ (E : Finset (DirichletCharacter ℂ Q × ℤ))
        (τ_pt : DirichletCharacter ℂ Q × ℤ → ℝ),
        (∀ p ∈ E, τ_pt p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T) →
        ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 ≤
          C * B_β ^ 2 *
            ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
              (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
              (E.card : ℝ) * (N₀ : ℝ) ^ ((1 + σ₀) / 2 - 1) *
                ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) := by
  obtain ⟨C_char, hC_char_pos, hC_char⟩ := qrh_char_sum_interval hQRH hε
  refine ⟨2 * max 65 C_char, mul_pos (pos_ofNat 2) (lt_of_lt_of_le (pos_ofNat 65) (le_max_left 65 C_char)),
    fun Q N₀ N₀' _ hN₀ hN₀_lt hN₀' T B_β hT hB β_seq hβ E τ_pt hτ => ?_⟩
  set E_even := E.filter (fun p => Even p.2)
  set E_odd := E.filter (fun p => ¬ Even p.2)
  have hsplit : ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 =
      (∑ p ∈ E_even, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2) +
        (∑ p ∈ E_odd, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not E (fun p => Even p.2) _).symm
  have hpar_even : ∀ p₁ ∈ E_even, ∀ p₂ ∈ E_even, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2| := by
    intro p₁ hp₁ p₂ hp₂ _ hne
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hp₂).2
    rw [le_abs]; omega
  have hpar_odd : ∀ p₁ ∈ E_odd, ∀ p₂ ∈ E_odd, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2| := by
    intro p₁ hp₁ p₂ hp₂ _ hne
    obtain ⟨k₁, hk₁⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hp₁).2
    obtain ⟨k₂, hk₂⟩ := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hp₂).2
    rw [le_abs]; omega
  have heven := major_arc_gram_parity hQRH hε hC_char_pos hC_char hN₀ hN₀_lt hN₀' hT hB β_seq hβ
    E_even hpar_even τ_pt (fun p hp => hτ p (Finset.mem_filter.mp hp).1)
  have hodd := major_arc_gram_parity hQRH hε hC_char_pos hC_char hN₀ hN₀_lt hN₀' hT hB β_seq hβ
    E_odd hpar_odd τ_pt (fun p hp => hτ p (Finset.mem_filter.mp hp).1)
  have hcard_e : (E_even.card : ℝ) ≤ (E.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hcard_o : (E_odd.card : ℝ) ≤ (E.card : ℝ) :=
    by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hN₀_pow_nn : (0 : ℝ) ≤ (N₀ : ℝ) ^ ((1 + σ₀) / 2 - 1) :=
    Real.rpow_nonneg (Nat.cast_nonneg N₀) _
  have hQ_pow_nn : (0 : ℝ) ≤ ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg Q) (by linarith [Nat.cast_nonneg (α := ℝ) N₀])) _
  have hmaxB_nn : (0 : ℝ) ≤ max 65 C_char * B_β ^ 2 :=
    mul_nonneg (le_trans (nn_ofNat 65) (le_max_left 65 C_char)) (sq_nonneg B_β)
  have h1 : ∑ p ∈ E_even, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 ≤
      (max 65 C_char) * B_β ^ 2 *
        ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
          (E.card : ℝ) * (N₀ : ℝ) ^ ((1 + σ₀) / 2 - 1) *
            ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) :=
    heven.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_e hN₀_pow_nn) hQ_pow_nn))
      hmaxB_nn)
  have h2 : ∑ p ∈ E_odd, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 ≤
      (max 65 C_char) * B_β ^ 2 *
        ((1 + Real.log (2 * T)) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * T ^ 2 / (N₀ : ℝ) +
          (E.card : ℝ) * (N₀ : ℝ) ^ ((1 + σ₀) / 2 - 1) *
            ((Q : ℝ) * ((N₀ : ℝ) + 2 * T + 3)) ^ ε) :=
    hodd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_o hN₀_pow_nn) hQ_pow_nn))
      hmaxB_nn)
  rw [hsplit]
  linarith

end Lemma54

/-! ## Section 3: Lemma 5.5 — `z`-Rough Möbius Cancellation under `QRH σ₀` -/

section Lemma55

/-- Normalized `z`-rough Möbius Dirichlet polynomial `M_tilde(χ, τ_eff)` on `(M, M']`
with coprimality indicator `(d, N) = 1`. -/
noncomputable def M_tilde {Q : ℕ} (M M' z N : ℕ)
    (χ : DirichletCharacter ℂ Q) (τ_eff : ℝ) : ℂ :=
  (1 / (M : ℂ)) * ∑ d ∈ Finset.Ioc M M',
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
      (if Nat.Coprime d N then (1 : ℂ) else 0) * χ d * (d : ℂ) ^ (Complex.I * (τ_eff : ℂ))

/-- Externally twisted variant of `M_tilde` with an extra character `ξ_ext : DirichletCharacter ℂ q_ext`. -/
noncomputable def M_tilde_twisted {Q q_ext : ℕ} (M M' z N : ℕ)
    (ξ_ext : DirichletCharacter ℂ q_ext) (χ : DirichletCharacter ℂ Q) (τ_eff : ℝ) : ℂ :=
  (1 / (M : ℂ)) * ∑ d ∈ Finset.Ioc M M',
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
      (if Nat.Coprime d N then (1 : ℂ) else 0) * ξ_ext d * χ d *
      (d : ℂ) ^ (Complex.I * (τ_eff : ℂ))

/-- When `q_ext ≤ z` and every prime factor of `Q` divides `N`, `M_tilde_twisted` coincides
with `M_tilde` for the lifted character mod `q_ext * Q`. -/
lemma M_tilde_twisted_eq_M_tilde {Q q_ext : ℕ} [NeZero Q] [NeZero q_ext]
    {M M' z N : ℕ} (hq_le_z : q_ext ≤ z) (hQ_rad : ∀ p, p.Prime → p ∣ Q → p ∣ N)
    (ξ_ext : DirichletCharacter ℂ q_ext) (χ : DirichletCharacter ℂ Q) (τ_eff : ℝ) :
    let χ_comb : DirichletCharacter ℂ (q_ext * Q) :=
      DirichletCharacter.changeLevel (dvd_mul_right q_ext Q) ξ_ext *
        DirichletCharacter.changeLevel (dvd_mul_left Q q_ext) χ
    M_tilde_twisted M M' z N ξ_ext χ τ_eff = M_tilde M M' z N χ_comb τ_eff := by
  intro χ_comb
  unfold M_tilde_twisted M_tilde
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hrough : isRough z d
  · by_cases hcopN : Nat.Coprime d N
    · have hcop_q : Nat.Coprime d q_ext := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd d q_ext).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hpq : p ∣ q_ext := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hgt : z < p := hrough.2 p hp hpd
        have hle : p ≤ q_ext := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q_ext)) hpq
        omega
      have hcop_Q : Nat.Coprime d Q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd d Q).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hpQ : p ∣ Q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hpN : p ∣ N := hQ_rad p hp hpQ
        have hpg : p ∣ Nat.gcd d N := Nat.dvd_gcd hpd hpN
        rw [hcopN.gcd_eq_one] at hpg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
      have hcop_prod : Nat.Coprime d (q_ext * Q) := hcop_q.mul_right hcop_Q
      have hcopZ : IsCoprime (d : ℤ) ((q_ext * Q : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]; exact hcop_prod
      have h1 : (DirichletCharacter.changeLevel (dvd_mul_right q_ext Q) ξ_ext)
          (d : ZMod (q_ext * Q)) = ξ_ext (d : ZMod q_ext) := by
        simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ_ext (dvd_mul_right q_ext Q) hcopZ
      have h2 : (DirichletCharacter.changeLevel (dvd_mul_left Q q_ext) χ)
          (d : ZMod (q_ext * Q)) = χ (d : ZMod Q) := by
        simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_left Q q_ext) hcopZ
      dsimp only [χ_comb]
      rw [MulChar.mul_apply, h1, h2]
      ring
    · simp only [ite_eq_right hcopN, mul_zero, zero_mul]
  · simp only [roughInd, ite_eq_right hrough, Complex.ofReal_zero, mul_zero, zero_mul]

/-- **Lemma 5.5 (`z`-Rough Möbius Cancellation under `QRH σ₀`)**. -/
theorem major_arc_M_tilde_bound {σ₀ ε : ℝ} (hQRH : QRH σ₀) (hε : 0 < ε) :
    ∃ C > 0, ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ_eff : ℝ)
      (z N M M' : ℕ), 3 ≤ z → 1 ≤ N → 2 ≤ M → M ≤ M' → M' ≤ 2 * M →
      ‖M_tilde M M' z N χ τ_eff‖ ≤
        C * ((N.primeFactors.card : ℝ) / (z : ℝ) +
          (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
            ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := qrh_rough_moebius_twisted_sum hQRH hε
  refine ⟨max C₀ 2, lt_of_lt_of_le (pos_ofNat 2) (le_max_right C₀ 2),
    fun Q _ χ τ_eff z N M M' hz hN hM hMM' hM'2M => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  let f : ℕ → ℂ := fun d =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) * χ d *
      (d : ℂ) ^ (Complex.I * (τ_eff : ℂ))
  set S_bad := (Finset.Ioc M M').filter (fun d => ¬ Nat.Coprime d N ∧ isRough z d)
  have hsplit :
      (∑ d ∈ Finset.Ioc M M',
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
          (if Nat.Coprime d N then (1 : ℂ) else 0) * χ d * (d : ℂ) ^ (Complex.I * (τ_eff : ℂ))) =
      (∑ d ∈ Finset.Ioc M M', f d) - ∑ d ∈ S_bad, f d := by
    have h1 : ∀ d ∈ Finset.Ioc M M',
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
          (if Nat.Coprime d N then (1 : ℂ) else 0) * χ d * (d : ℂ) ^ (Complex.I * (τ_eff : ℂ)) =
        f d - if ¬ Nat.Coprime d N ∧ isRough z d then f d else 0 := by
      intro d _
      by_cases hcop : Nat.Coprime d N
      · simp only [f, ite_eq_left hcop, ite_eq_right (show ¬ (¬ Nat.Coprime d N ∧ isRough z d) from fun h => h.1 hcop),
          mul_one, sub_zero]
      · by_cases hr : isRough z d
        · simp only [f, ite_eq_right hcop, ite_eq_left (⟨hcop, hr⟩ : ¬ Nat.Coprime d N ∧ isRough z d),
            mul_zero, zero_mul, sub_self]
        · simp only [f, roughInd, ite_eq_right hcop, ite_eq_right hr,
            ite_eq_right (show ¬ (¬ Nat.Coprime d N ∧ isRough z d) from fun h => hr h.2),
            Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hmain := hC₀ Q χ τ_eff z M M' hz hM hMM' hM'2M
  -- Bound the bad sum (`¬ Coprime d N ∧ isRough z d`): each such `d` has a prime factor `p ∣ N, p > z`.
  have hbad_le : ‖∑ d ∈ S_bad, f d‖ ≤ 2 * (M : ℝ) * ((N.primeFactors.card : ℝ) / (z : ℝ)) := by
    have hcov : S_bad ⊆ (N.primeFactors.filter (z < ·)).biUnion
        (fun p => (Finset.Ioc M M').filter (p ∣ ·)) := by
      intro d hd
      simp only [S_bad, Finset.mem_filter] at hd
      obtain ⟨hdI, hncop, hrough⟩ := hd
      have hgcd_ne : Nat.gcd d N ≠ 1 := by rwa [Nat.coprime_iff_gcd_eq_one] at hncop
      let p := (Nat.gcd d N).minFac
      have hp : p.Prime := Nat.minFac_prime hgcd_ne
      have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d N)
      have hpN : p ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d N)
      have hpz : z < p := hrough.2 p hp hpd
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, (by omega : N ≠ 0)⟩, hpz⟩,
        Finset.mem_filter.mpr ⟨hdI, hpd⟩⟩
    have hfiber : ∀ p ∈ N.primeFactors.filter (z < ·),
        (((Finset.Ioc M M').filter (p ∣ ·)).card : ℝ) ≤ 2 * (M : ℝ) / (z : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hpz : z < p := (Finset.mem_filter.mp hp).2
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hinj : Set.InjOn (fun d => d / p) (((Finset.Ioc M M').filter (p ∣ ·) : Finset ℕ) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        have h1 : p ∣ d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2
        have h2 : p ∣ d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hmap : ((Finset.Ioc M M').filter (p ∣ ·)).image (fun d => d / p) ⊆
          Finset.Icc 1 (2 * M / p) := by
        intro k hk
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hd
        have hd_pos : 0 < d := by omega
        exact Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hd_pos hd.2) hp_prime.pos,
            Nat.div_le_div_right (hd.1.2.trans hM'2M)⟩
      have hcard_nat : ((Finset.Ioc M M').filter (p ∣ ·)).card ≤ 2 * M / p := by
        calc ((Finset.Ioc M M').filter (p ∣ ·)).card
            = (((Finset.Ioc M M').filter (p ∣ ·)).image (fun d => d / p)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (2 * M / p)).card := Finset.card_le_card hmap
          _ = 2 * M / p := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc (((Finset.Ioc M M').filter (p ∣ ·)).card : ℝ)
          ≤ ((2 * M / p : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ((2 * M : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
        _ ≤ 2 * (M : ℝ) / (z : ℝ) := by
            push_cast
            exact div_le_div_of_nonneg_left (mul_nonneg (nn_ofNat 2) (Nat.cast_nonneg M)) hz_pos (by exact_mod_cast hpz.le)
    have hcard_bad : (S_bad.card : ℝ) ≤ (N.primeFactors.card : ℝ) * (2 * (M : ℝ) / (z : ℝ)) := by
      have h1 : (S_bad.card : ℝ) ≤
          ∑ p ∈ N.primeFactors.filter (z < ·), (((Finset.Ioc M M').filter (p ∣ ·)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      calc (S_bad.card : ℝ)
          ≤ ∑ p ∈ N.primeFactors.filter (z < ·), (((Finset.Ioc M M').filter (p ∣ ·)).card : ℝ) := h1
        _ ≤ ∑ _p ∈ N.primeFactors.filter (z < ·), (2 * (M : ℝ) / (z : ℝ)) :=
            Finset.sum_le_sum hfiber
        _ = ((N.primeFactors.filter (z < ·)).card : ℝ) * (2 * (M : ℝ) / (z : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N.primeFactors.card : ℝ) * (2 * (M : ℝ) / (z : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
              (div_nonneg (mul_nonneg (nn_ofNat 2) (Nat.cast_nonneg M)) (Nat.cast_nonneg z))
    calc ‖∑ d ∈ S_bad, f d‖
        ≤ ∑ d ∈ S_bad, ‖f d‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ S_bad, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := (Finset.mem_filter.mp hd).2.2.1
          dsimp only [f]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hd_pos]
          have hre : (Complex.I * (τ_eff : ℂ)).re = 0 := re_I_mul_ofReal τ_eff
          rw [hre, Real.rpow_zero, mul_one]
          have hμ : (|(ArithmeticFunction.moebius d : ℤ)| : ℝ) ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hr : |roughInd z d| ≤ 1 := abs_roughInd_le_one z d
          have hχ : ‖χ d‖ ≤ 1 := χ.norm_le_one d
          calc (|(ArithmeticFunction.moebius d : ℤ)| : ℝ) * |roughInd z d| * ‖χ d‖
              ≤ 1 * 1 * 1 := mul3_le (by exact_mod_cast abs_nonneg _) (abs_nonneg _) (norm_nonneg _) hμ hr hχ
            _ = 1 := by rw [one_mul, one_mul]
      _ = (S_bad.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (N.primeFactors.card : ℝ) * (2 * (M : ℝ) / (z : ℝ)) := hcard_bad
      _ = 2 * (M : ℝ) * ((N.primeFactors.card : ℝ) / (z : ℝ)) := by ring
  unfold M_tilde
  rw [hsplit, norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  have hC1 : C₀ ≤ max C₀ 2 := le_max_left _ _
  have hC2 : (2 : ℝ) ≤ max C₀ 2 := le_max_right _ _
  calc ‖(∑ d ∈ Finset.Ioc M M', f d) - ∑ d ∈ S_bad, f d‖ / (M : ℝ)
      ≤ (‖∑ d ∈ Finset.Ioc M M', f d‖ + ‖∑ d ∈ S_bad, f d‖) / (M : ℝ) :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) hM_pos.le
    _ ≤ (C₀ * (M : ℝ) *
            ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
              Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
                ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) +
          2 * (M : ℝ) * ((N.primeFactors.card : ℝ) / (z : ℝ))) / (M : ℝ) :=
        div_le_div_of_nonneg_right (add_le_add hmain hbad_le) hM_pos.le
    _ = C₀ * ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
            ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) +
        2 * ((N.primeFactors.card : ℝ) / (z : ℝ)) := by
        rw [add_div,
          show C₀ * (M : ℝ) *
              ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
                Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
                  ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) =
            C₀ * ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
                Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
                  ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) * (M : ℝ) by ring,
          show 2 * (M : ℝ) * ((N.primeFactors.card : ℝ) / (z : ℝ)) =
            (2 * ((N.primeFactors.card : ℝ) / (z : ℝ))) * (M : ℝ) by ring,
          mul_div_cancel_right₀ _ hM_pos.ne', mul_div_cancel_right₀ _ hM_pos.ne']
    _ ≤ max C₀ 2 *
          ((Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
            Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
              ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) +
        max C₀ 2 * ((N.primeFactors.card : ℝ) / (z : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1
          (add_nonneg (mul_nonneg (pow_nonneg hlog2z_nn 3) (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg hlog2z_nn (Real.rpow_nonneg (Nat.cast_nonneg M) _))
              (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg Q)
                (by linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg τ_eff])) _))))
          (mul_le_mul_of_nonneg_right hC2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg z)))
    _ = max C₀ 2 * ((N.primeFactors.card : ℝ) / (z : ℝ) +
          (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
            ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε) := by ring

end Lemma55

/-! ## Section 4: Combined `J`-Integral Bound (`major_arc_J_bound`, Eq. `(5.1)` of `rev1`) -/

section MajorArcJBound

/-- Asymptotic helper: for any `c > 0`, `θ > 0`, `p ∈ ℝ`, `C ∈ ℝ`, eventually
`C * (log N) ^ p * exp (-c * (log N) ^ θ) ≤ 1`. -/
lemma eventually_log_rpow_mul_exp_neg_rpow_le {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (p C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      C * (Real.log (N : ℝ)) ^ p * Real.exp (-c * (Real.log (N : ℝ)) ^ θ) ≤ 1 := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp hlog_top
  have hbase : Tendsto (fun u : ℝ => u ^ (p / θ) * Real.exp (-c * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / θ) c hc
  have hcomp : Tendsto (fun N : ℕ =>
      C * (((Real.log (N : ℝ)) ^ θ) ^ (p / θ) * Real.exp (-c * (Real.log (N : ℝ)) ^ θ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hbase.comp hu_top).const_mul C
  filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
      hcomp.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with N hlog1 hlt
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hpow : ((Real.log (N : ℝ)) ^ θ) ^ (p / θ) = (Real.log (N : ℝ)) ^ p := by
    rw [← Real.rpow_mul hlog_pos.le, mul_div_cancel₀ p hθ.ne']
  have heq : C * (Real.log (N : ℝ)) ^ p * Real.exp (-c * (Real.log (N : ℝ)) ^ θ) =
      C * (((Real.log (N : ℝ)) ^ θ) ^ (p / θ) * Real.exp (-c * (Real.log (N : ℝ)) ^ θ)) := by
    rw [hpow]
    ring
  rw [heq]
  exact hlt.le

/-- Asymptotic helper: for any `δ > 0`, `p ∈ ℝ`, `C ∈ ℝ`, eventually
`C * (log N) ^ p * N ^ (-δ) ≤ 1`. -/
lemma eventually_log_rpow_mul_rpow_neg_le {δ : ℝ} (hδ : 0 < δ) (p C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log (N : ℝ)) ^ p * (N : ℝ) ^ (-δ) ≤ 1 := by
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
      eventually_log_rpow_mul_exp_neg_rpow_le hδ zero_lt_one p C] with N hN hle
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hrpow : (N : ℝ) ^ (-δ) = Real.exp (-δ * (Real.log (N : ℝ)) ^ (1 : ℝ)) := by
    rw [Real.rpow_def_of_pos hN_pos, Real.rpow_one, mul_comm]
  rw [hrpow]
  exact hle

/-- Elementary bound `ω(N) ≤ 2 * log N` for all `N ≥ 1`. -/
lemma primeFactors_card_le_two_mul_log {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hpow_le : 2 ^ N.primeFactors.card ≤ N := by
    have h1 : 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := (Finset.prod_const 2).symm
    have h2 : ∏ _p ∈ N.primeFactors, 2 ≤ ∏ p ∈ N.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h3 : ∏ p ∈ N.primeFactors, p ∣ N := Nat.prod_primeFactors_dvd N
    have h4 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by omega) h3
    omega
  have hpowR : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast hpow_le
  have hlog_le : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (pow_pos (pos_ofNat 2) N.primeFactors.card) hpowR
    rwa [Real.log_pow] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]

/-- Continuity of `P_tilde` in the frequency `t`. -/
lemma continuous_P_tilde {Q : ℕ} (P_scale : ℕ) (P_set : Finset ℕ) (θ_char : ℕ → ℂ)
    (hP_pos : ∀ p ∈ P_set, 1 ≤ p) (χ : DirichletCharacter ℂ Q) :
    Continuous (P_tilde P_scale P_set θ_char χ) := by
  have heq : P_tilde P_scale P_set θ_char χ = fun t : ℝ =>
      (1 / (P_scale : ℂ)) *
        ∑ p ∈ P_set, θ_char p * χ p *
          Complex.exp (Complex.I * ((Real.log (p : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
    ext t
    unfold P_tilde
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 := hP_pos p hp
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hp0]
    have hlog : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
    rw [hlog]
    congr 2
    ring
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Continuity of `M_tilde_twisted` in the frequency `τ`. -/
lemma continuous_M_tilde_twisted {Q q_ext : ℕ} (M M' z N : ℕ)
    (ξ_ext : DirichletCharacter ℂ q_ext) (χ : DirichletCharacter ℂ Q) :
    Continuous (M_tilde_twisted M M' z N ξ_ext χ) := by
  have heq : M_tilde_twisted M M' z N ξ_ext χ = fun τ : ℝ =>
      (1 / (M : ℂ)) * ∑ d ∈ Finset.Ioc M M',
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
          (if Nat.Coprime d N then (1 : ℂ) else 0) * ξ_ext d * χ d *
          Complex.exp (Complex.I * ((Real.log (d : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    ext τ
    unfold M_tilde_twisted
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hd0]
    have hlog : Complex.log (d : ℂ) = ((Real.log (d : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg d)]
    rw [hlog]
    congr 2
    ring
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun d _ => ?_)
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Continuity of `N_tilde` in the frequency `τ`. -/
lemma continuous_N_tilde {Q : ℕ} (N₀ N₀' : ℕ) (β_seq : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) :
    Continuous (N_tilde N₀ N₀' β_seq χ) := by
  have heq : N_tilde N₀ N₀' β_seq χ = fun τ : ℝ =>
      (1 / (N₀ : ℂ)) * ∑ n ∈ Finset.Ioc N₀ N₀',
        β_seq n * χ n *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    ext τ
    unfold N_tilde
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hn0]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]
    congr 2
    ring
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun n _ => ?_)
  exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

/-- Trivial uniform bound `‖P_tilde P_scale P_set θ_char χ t‖ ≤ 1`. -/
lemma norm_P_tilde_le_one {Q : ℕ} {P_scale : ℕ} (hP_scale : 1 ≤ P_scale)
    {P_set : Finset ℕ} (hP : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) :
    ‖P_tilde P_scale P_set θ_char χ t‖ ≤ 1 := by
  have hP_pos : (0 : ℝ) < (P_scale : ℝ) := by exact_mod_cast hP_scale
  have hcard : P_set.card ≤ P_scale := by
    have hsub : P_set ⊆ Finset.Ico P_scale (2 * P_scale) := fun p hp =>
      Finset.mem_Ico.mpr (hP p hp).2
    calc P_set.card ≤ (Finset.Ico P_scale (2 * P_scale)).card := Finset.card_le_card hsub
      _ = 2 * P_scale - P_scale := Nat.card_Ico _ _
      _ = P_scale := by omega
  unfold P_tilde
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one hP_pos]
  calc ‖∑ p ∈ P_set, θ_char p * χ p * (p : ℂ) ^ (Complex.I * (t : ℂ))‖
      ≤ ∑ p ∈ P_set, ‖θ_char p * χ p * (p : ℂ) ^ (Complex.I * (t : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P_set, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : 0 < p := (hP p hp).1.pos
        rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hp_pos]
        have hre : (Complex.I * (t : ℂ)).re = 0 := re_I_mul_ofReal t
        rw [hre, Real.rpow_zero, mul_one]
        calc ‖θ_char p‖ * ‖χ p‖ ≤ 1 * 1 := mul_le_mul (hθ p) (χ.norm_le_one p) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (P_set.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (P_scale : ℝ) := by exact_mod_cast hcard

/-- Exact convolution identity expressing `M_tilde_twisted χ (τ - v) * N_tilde χ τ` as
`MN (M * N₀) c_seq χ τ` with divisor-bounded coefficients `‖c_seq k‖ ≤ B_β * d(k)`. -/
lemma M_tilde_twisted_mul_N_tilde_eq_MN {Q q_ext : ℕ}
    {M M' N₀ N₀' z N : ℕ} (hM : 1 ≤ M) (hM'2M : M' ≤ 2 * M)
    (hN₀ : 1 ≤ N₀) (hN₀'2N₀ : N₀' ≤ 2 * N₀)
    (ξ_ext : DirichletCharacter ℂ q_ext) (v : ℝ)
    {B_β : ℝ} (hB : 0 ≤ B_β) (β_seq : ℕ → ℂ)
    (hβ : ∀ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ≤ B_β) :
    ∃ c_seq : ℕ → ℂ,
      (∀ k ∈ Finset.Ioc (M * N₀) (4 * (M * N₀)), ‖c_seq k‖ ≤ B_β * (k.divisors.card : ℝ)) ∧
      (∀ (χ : DirichletCharacter ℂ Q) (τ : ℝ),
        M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_seq χ τ =
          MN (M * N₀) c_seq χ τ) := by
  let a_M : ℕ → ℂ := fun d =>
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
      (if Nat.Coprime d N then (1 : ℂ) else 0) * ξ_ext d *
      (d : ℂ) ^ (-Complex.I * (v : ℂ))
  let c_seq : ℕ → ℂ := fun k =>
    ∑ d ∈ (Finset.Ioc M M').filter (fun d => d ∣ k ∧ k / d ∈ Finset.Ioc N₀ N₀'),
      a_M d * β_seq (k / d)
  have haM_le : ∀ d ∈ Finset.Ioc M M', ‖a_M d‖ ≤ 1 := by
    intro d hd
    have hd_pos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
    dsimp only [a_M]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hd_pos]
    have hre : (-Complex.I * (v : ℂ)).re = 0 := re_neg_I_mul_ofReal v
    rw [hre, Real.rpow_zero, mul_one]
    have hμ : (|(ArithmeticFunction.moebius d : ℤ)| : ℝ) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hr : |roughInd z d| ≤ 1 := abs_roughInd_le_one z d
    have hcop : ‖if Nat.Coprime d N then (1 : ℂ) else 0‖ ≤ 1 := by
      split_ifs
      · rw [norm_one]
      · rw [norm_zero]; exact zero_le_one
    have hξ : ‖ξ_ext d‖ ≤ 1 := ξ_ext.norm_le_one d
    calc (|(ArithmeticFunction.moebius d : ℤ)| : ℝ) * |roughInd z d| *
            ‖if Nat.Coprime d N then (1 : ℂ) else 0‖ * ‖ξ_ext d‖
        ≤ 1 * 1 * 1 * 1 := mul4_le (by exact_mod_cast abs_nonneg _) (abs_nonneg _) (norm_nonneg _) (norm_nonneg _) hμ hr hcop hξ
      _ = 1 := by rw [one_mul, one_mul, one_mul]
  refine ⟨c_seq, ?_, ?_⟩
  · intro k hk
    have hk_pos : 0 < k := by
      have h1 := (Finset.mem_Ioc.mp hk).1
      have h2 : 0 < M * N₀ := Nat.mul_pos hM hN₀
      omega
    set S := (Finset.Ioc M M').filter (fun d => d ∣ k ∧ k / d ∈ Finset.Ioc N₀ N₀')
    have hsub : S ⊆ k.divisors := fun d hd => by
      have hd' := Finset.mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨hd'.2.1, hk_pos.ne'⟩
    calc ‖c_seq k‖
        ≤ ∑ d ∈ S, ‖a_M d * β_seq (k / d)‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ S, B_β := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd' := Finset.mem_filter.mp hd
          rw [norm_mul]
          calc ‖a_M d‖ * ‖β_seq (k / d)‖
              ≤ 1 * B_β := mul_le_mul (haM_le d hd'.1) (hβ _ hd'.2.2) (norm_nonneg _) zero_le_one
            _ = B_β := one_mul B_β
      _ = (S.card : ℝ) * B_β := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k.divisors.card : ℝ) * B_β :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hB
      _ = B_β * (k.divisors.card : ℝ) := mul_comm _ _
  · intro χ τ
    unfold M_tilde_twisted N_tilde MN
    have hpref : (1 / (M : ℂ)) * (1 / (N₀ : ℂ)) = 1 / ((M * N₀ : ℕ) : ℂ) := by
      push_cast; ring
    rw [mul_mul_mul_comm, hpref]
    congr 1
    rw [Finset.sum_mul_sum]
    have hprod_sum :
        (∑ d ∈ Finset.Ioc M M', ∑ n ∈ Finset.Ioc N₀ N₀',
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
            (if Nat.Coprime d N then (1 : ℂ) else 0) * ξ_ext d * χ d *
            (d : ℂ) ^ (Complex.I * ((τ - v : ℝ) : ℂ))) *
          (β_seq n * χ n * (n : ℂ) ^ (Complex.I * (τ : ℂ)))) =
        ∑ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N₀ N₀',
          (a_M p.1 * β_seq p.2) * χ ((p.1 * p.2 : ℕ) : ZMod Q) *
            ((p.1 * p.2 : ℕ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun n hn => ?_
      have hd_pos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hdn0 : ((d * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hd_pos hn_pos).ne'
      have hcpow_d : (d : ℂ) ^ (Complex.I * ((τ - v : ℝ) : ℂ)) =
          (d : ℂ) ^ (-Complex.I * (v : ℂ)) * (d : ℂ) ^ (Complex.I * (τ : ℂ)) := by
        rw [← Complex.cpow_add _ _ hd0]
        congr 1; push_cast; ring
      have hcpow_dn : (d : ℂ) ^ (Complex.I * (τ : ℂ)) * (n : ℂ) ^ (Complex.I * (τ : ℂ)) =
          ((d * n : ℕ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hd0, Complex.cpow_def_of_ne_zero hn0,
          Complex.cpow_def_of_ne_zero hdn0, ← Complex.exp_add]
        congr 1
        have hld : Complex.log (d : ℂ) = ((Real.log (d : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg d)]
        have hln : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        have hldn : Complex.log ((d * n : ℕ) : ℂ) = ((Real.log ((d * n : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
        rw [hld, hln, hldn, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hd_pos.ne') (Nat.cast_ne_zero.mpr hn_pos.ne')]
        push_cast; ring
      have hχ : χ (d : ZMod Q) * χ (n : ZMod Q) = χ ((d * n : ℕ) : ZMod Q) := by
        rw [Nat.cast_mul, map_mul]
      dsimp only [a_M]
      rw [hcpow_d]
      calc (((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
              (if Nat.Coprime d N then (1 : ℂ) else 0) * ξ_ext d * χ d *
              ((d : ℂ) ^ (-Complex.I * (v : ℂ)) * (d : ℂ) ^ (Complex.I * (τ : ℂ)))) *
            (β_seq n * χ n * (n : ℂ) ^ (Complex.I * (τ : ℂ)))
          = ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) *
              (if Nat.Coprime d N then (1 : ℂ) else 0) * ξ_ext d *
              (d : ℂ) ^ (-Complex.I * (v : ℂ))) * β_seq n) * (χ d * χ n) *
            ((d : ℂ) ^ (Complex.I * (τ : ℂ)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))) := by ring
        _ = _ := by rw [hχ, hcpow_dn]
    rw [hprod_sum]
    have hmaps : ∀ p ∈ Finset.Ioc M M' ×ˢ Finset.Ioc N₀ N₀',
        p.1 * p.2 ∈ Finset.Ioc (M * N₀) (4 * (M * N₀)) := by
      intro p hp
      rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
      rw [Finset.mem_Ioc]
      refine ⟨Nat.mul_lt_mul_of_lt_of_lt hp.1.1 hp.2.1, ?_⟩
      calc p.1 * p.2 ≤ M' * N₀' := Nat.mul_le_mul hp.1.2 hp.2.2
        _ ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul hM'2M hN₀'2N₀
        _ = 4 * (M * N₀) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only [c_seq]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_nbij' (fun p => p.1) (fun d => (d, k / d)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      have hp1_pos : 0 < p.1 := by have := (Finset.mem_Ioc.mp hp.1.1).1; omega
      refine ⟨hp.1.1, ⟨p.2, hp.2.symm⟩, ?_⟩
      rw [← hp.2, Nat.mul_div_cancel_left _ hp1_pos]
      exact hp.1.2
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_product] at hd ⊢
      exact ⟨⟨hd.1, hd.2.2⟩, Nat.mul_div_cancel' hd.2.1⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have hp1_pos : 0 < p.1 := by have := (Finset.mem_Ioc.mp hp.1.1).1; omega
      ext
      · rfl
      · dsimp only; rw [← hp.2, Nat.mul_div_cancel_left _ hp1_pos]
    · intro d _; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      have hp1_pos : 0 < p.1 := by have := (Finset.mem_Ioc.mp hp.1.1).1; omega
      have hdiv : k / p.1 = p.2 := by rw [← hp.2, Nat.mul_div_cancel_left _ hp1_pos]
      rw [hdiv, hp.2]

/-- Discretization helper for the large-value region in `major_arc_J_bound`. -/
private lemma major_arc_J_bound_large_disc {Q q_ext M M' N₀ N₀' z N P_scale : ℕ}
    {P_set : Finset ℕ} (hP_scale1 : 1 ≤ P_scale)
    (hP_set : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1)
    (ξ_ext : DirichletCharacter ℂ q_ext) (β_seq : ℕ → ℂ)
    {T_int u v δ_s B_M : ℝ} (hT_nn : 0 ≤ T_int) (_hBM_nn : 0 ≤ B_M)
    (hM_unif : ∀ (χ : DirichletCharacter ℂ Q), ∀ τ ∈ Set.Icc (-T_int) T_int,
      ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v)‖ ≤ B_M) :
    let J_lo : ℤ := ⌊-T_int⌋
    let J_hi : ℤ := ⌈T_int⌉
    let E : Finset (DirichletCharacter ℂ Q × ℤ) :=
      (Finset.univ ×ˢ Finset.Ico J_lo J_hi).filter fun p =>
        ∃ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int,
          δ_s < ‖P_tilde P_scale P_set θ_char p.1 (τ + u)‖
    ∃ τ_pt : DirichletCharacter ℂ Q × ℤ → ℝ,
      (∀ p ∈ E, τ_pt p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int) ∧
      ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ in (-T_int)..T_int,
          (if δ_s < ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ then
            ‖P_tilde P_scale P_set θ_char χ (τ + u) *
              M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
              N_tilde N₀ N₀' β_seq χ τ‖ ^ 2
          else 0) ≤
        B_M ^ 2 * ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 := by
  intro J_lo J_hi E
  have hT_neg_le : -T_int ≤ T_int := by linarith
  have hJ_lo_le : (J_lo : ℝ) ≤ -T_int := Int.floor_le (-T_int)
  have hT_le_J_hi : T_int ≤ (J_hi : ℝ) := Int.le_ceil T_int
  have hJ_le : J_lo ≤ J_hi := by exact_mod_cast (show (J_lo : ℝ) ≤ (J_hi : ℝ) by linarith)
  have hP_cont : ∀ χ : DirichletCharacter ℂ Q, Continuous (P_tilde P_scale P_set θ_char χ) :=
    fun χ => continuous_P_tilde P_scale P_set θ_char (fun p hp => (hP_set p hp).1.one_le) χ
  let full : DirichletCharacter ℂ Q → ℝ → ℝ := fun χ τ =>
    ‖P_tilde P_scale P_set θ_char χ (τ + u) *
      M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
      N_tilde N₀ N₀' β_seq χ τ‖ ^ 2
  have hfull_cont : ∀ χ : DirichletCharacter ℂ Q, Continuous (full χ) := fun χ => by
    dsimp only [full]
    exact ((((hP_cont χ).comp (continuous_id.add continuous_const)).mul
      ((continuous_M_tilde_twisted M M' z N ξ_ext χ).comp (continuous_id.sub continuous_const))).mul
      (continuous_N_tilde N₀ N₀' β_seq χ)).norm.pow 2
  have hex_max : ∀ p ∈ E, ∃ τ₀ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int,
      ∀ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int,
        ‖N_tilde N₀ N₀' β_seq p.1 τ‖ ^ 2 ≤ ‖N_tilde N₀ N₀' β_seq p.1 τ₀‖ ^ 2 := by
    intro p hp
    obtain ⟨τw, hτw, _⟩ := (Finset.mem_filter.mp hp).2
    have hK_comp : IsCompact (Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int) :=
      isCompact_Icc.inter isCompact_Icc
    have hK_ne : (Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int).Nonempty := ⟨τw, hτw⟩
    have hcont_N : ContinuousOn (fun τ => ‖N_tilde N₀ N₀' β_seq p.1 τ‖ ^ 2)
        (Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int) :=
      ((continuous_N_tilde N₀ N₀' β_seq p.1).norm.pow 2).continuousOn
    obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_N
    exact ⟨τ₀, hτ₀_mem, fun τ hτ => hτ₀_max hτ⟩
  let τ_pt : DirichletCharacter ℂ Q × ℤ → ℝ := fun p =>
    if hp : p ∈ E then (hex_max p hp).choose else 0
  have hτ_pt_mem : ∀ p ∈ E, τ_pt p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int := by
    intro p hp
    dsimp only [τ_pt]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact (hex_max p hp).choose_spec.1
  have hτ_pt_max : ∀ p ∈ E, ∀ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int,
      ‖N_tilde N₀ N₀' β_seq p.1 τ‖ ^ 2 ≤ ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 := by
    intro p hp τ hτ
    dsimp only [τ_pt]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact (hex_max p hp).choose_spec.2 τ hτ
  refine ⟨τ_pt, hτ_pt_mem, ?_⟩
  have hE_sum : ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 =
      ∑ χ : DirichletCharacter ℂ Q,
        ∑ j ∈ (Finset.Ico J_lo J_hi).filter (fun j => (χ, j) ∈ E),
          ‖N_tilde N₀ N₀' β_seq χ (τ_pt (χ, j))‖ ^ 2 := by
    symm
    rw [← Finset.sum_sigma (Finset.univ : Finset (DirichletCharacter ℂ Q))
      (fun χ => (Finset.Ico J_lo J_hi).filter (fun j => (χ, j) ∈ E))
      (fun s => ‖N_tilde N₀ N₀' β_seq s.1 (τ_pt (s.1, s.2))‖ ^ 2)]
    refine Finset.sum_nbij' (fun s => (s.1, s.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro s hs; exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_product] at hp'
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp'.2, hp⟩⟩
    · intro s _; rfl
    · intro p _; rfl
    · intro s _; rfl
  rw [hE_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ => ?_
  let fL : ℝ → ℝ := fun τ => if δ_s < ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ then full χ τ else 0
  let g : ℝ → ℝ := fun τ => if τ ∈ Set.Icc (-T_int) T_int then fL τ else 0
  have hg_meas : Measurable g := by
    have hP_shift_meas : Measurable (fun τ : ℝ => P_tilde P_scale P_set θ_char χ (τ + u)) :=
      ((hP_cont χ).comp (continuous_id.add continuous_const)).measurable
    have hfl_meas : Measurable fL :=
      Measurable.ite (measurableSet_lt measurable_const hP_shift_meas.norm)
        (hfull_cont χ).measurable measurable_const
    exact Measurable.ite measurableSet_Icc hfl_meas measurable_const
  have hg_int_any : ∀ a b : ℝ, a ≤ b → IntervalIntegrable g volume a b := by
    intro a b hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine ((hfull_cont χ).integrableOn_Ioc).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only [g, fL]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · rw [norm_zero]; exact sq_nonneg _
    · rw [norm_zero]; exact sq_nonneg _
  have hext : ∫ τ in (-T_int)..T_int, fL τ = ∫ τ in (J_lo : ℝ)..(J_hi : ℝ), g τ := by
    have h1 : ∫ τ in (-T_int)..T_int, fL τ = ∫ τ in (-T_int)..T_int, g τ := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le hT_neg_le] at hτ
      dsimp only [g]
      rw [ite_eq_left hτ]
    have hleft : ∫ τ in (J_lo : ℝ)..(-T_int), g τ = 0 := by
      rw [intervalIntegral.integral_of_le hJ_lo_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
      have hnot : τ ∉ Set.Icc (-T_int) T_int := fun h => not_le_of_gt hτ.2 h.1
      dsimp only [g]
      rw [ite_eq_right hnot]
    have hright : ∫ τ in T_int..(J_hi : ℝ), g τ = 0 := by
      rw [intervalIntegral.integral_of_le hT_le_J_hi]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
      have hnot : τ ∉ Set.Icc (-T_int) T_int := fun h => not_le_of_gt hτ.1 h.2
      dsimp only [g]
      rw [ite_eq_right hnot]
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_int_any (J_lo : ℝ) (-T_int) hJ_lo_le) (hg_int_any (-T_int) T_int hT_neg_le)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_int_any (J_lo : ℝ) T_int (hJ_lo_le.trans hT_neg_le))
      (hg_int_any T_int (J_hi : ℝ) hT_le_J_hi)
    rw [h1, ← hadd2, ← hadd1, hleft, hright, zero_add, add_zero]
  set K_len : ℕ := (J_hi - J_lo).toNat
  have hJ_hi_eq : (J_lo : ℝ) + (K_len : ℝ) = (J_hi : ℝ) := by
    have hdiff_nn : 0 ≤ J_hi - J_lo := sub_nonneg.mpr hJ_le
    have hnat : ((K_len : ℕ) : ℤ) = J_hi - J_lo := Int.toNat_of_nonneg hdiff_nn
    have hreal : (K_len : ℝ) = (J_hi : ℝ) - (J_lo : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum_adj : ∫ τ in (J_lo : ℝ)..(J_hi : ℝ), g τ =
      ∑ j ∈ Finset.Ico J_lo J_hi, ∫ τ in (j : ℝ)..((j : ℝ) + 1), g τ := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := g) (a := fun k : ℕ => (J_lo : ℝ) + (k : ℝ)) (n := K_len)
      (fun k _ => hg_int_any _ _ (by push_cast; linarith))
    rw [Nat.cast_zero, add_zero, hJ_hi_eq] at hadj
    rw [← hadj]
    refine Finset.sum_nbij' (fun k : ℕ => J_lo + (k : ℤ)) (fun j : ℤ => (j - J_lo).toNat)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico]
      have h1 : (k : ℤ) < J_hi - J_lo := by omega
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · intro k _; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro k _
      have ha_eq : (J_lo : ℝ) + (k : ℝ) = ((J_lo + (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have hb_eq : (J_lo : ℝ) + ((k + 1 : ℕ) : ℝ) = ((J_lo + (k : ℤ) : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [ha_eq, hb_eq]
  have hdrop : ∑ j ∈ Finset.Ico J_lo J_hi, ∫ τ in (j : ℝ)..((j : ℝ) + 1), g τ =
      ∑ j ∈ (Finset.Ico J_lo J_hi).filter (fun j => (χ, j) ∈ E),
        ∫ τ in (j : ℝ)..((j : ℝ) + 1), g τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with hmem
    · rfl
    · rw [intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
      dsimp only [g, fL]
      split_ifs with h1 h2
      · exfalso
        apply hmem
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
        exact ⟨τ, ⟨⟨hτ.1.le, hτ.2⟩, h1⟩, h2⟩
      · rfl
      · rfl
  change ∫ τ in (-T_int)..T_int, fL τ ≤ _
  rw [hext, hsum_adj, hdrop, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjE : (χ, j) ∈ E := (Finset.mem_filter.mp hj).2
  have hpt_le : ∀ τ ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
      g τ ≤ B_M ^ 2 * ‖N_tilde N₀ N₀' β_seq χ (τ_pt (χ, j))‖ ^ 2 := by
    intro τ hτI
    dsimp only [g, fL]
    split_ifs with h1 h2
    · dsimp only [full]
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      have hP1 : ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_P_tilde_le_one hP_scale1 hP_set hθ χ (τ + u)) 2).trans
          one_sq_le_oneR
      have hM1 : ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v)‖ ^ 2 ≤ B_M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM_unif χ τ h1) 2
      have hN1 : ‖N_tilde N₀ N₀' β_seq χ τ‖ ^ 2 ≤ ‖N_tilde N₀ N₀' β_seq χ (τ_pt (χ, j))‖ ^ 2 :=
        hτ_pt_max (χ, j) hjE τ ⟨hτI, h1⟩
      calc ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ ^ 2 *
            ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v)‖ ^ 2 *
            ‖N_tilde N₀ N₀' β_seq χ τ‖ ^ 2
          ≤ 1 * B_M ^ 2 * ‖N_tilde N₀ N₀' β_seq χ (τ_pt (χ, j))‖ ^ 2 :=
            mul3_le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hP1 hM1 hN1
        _ = B_M ^ 2 * ‖N_tilde N₀ N₀' β_seq χ (τ_pt (χ, j))‖ ^ 2 := by ring
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmono := intervalIntegral.integral_mono_on (a := (j : ℝ)) (b := (j : ℝ) + 1) (by linarith)
    (hg_int_any _ _ (by linarith)) (continuous_const.intervalIntegrable _ _) hpt_le
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul] using hmono

/-- Cardinality bound helper for the shifted large-value set `E` in `major_arc_J_bound`. -/
private lemma major_arc_J_bound_large_card {Q N P_scale : ℕ} [NeZero Q]
    {P_set : Finset ℕ} (hP_scale2 : 2 ≤ P_scale) (hP_scale_hi : P_scale ≤ N)
    (hP_set : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1)
    {α A₀ H_s T_int T_max u L : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hH_s_pos : 0 < H_s) (hL_def : L = Real.log (N : ℝ)) (hL2 : 2 ≤ L)
    (_hN_pos : (0 : ℝ) < (N : ℝ)) (hQ_le_N2 : (Q : ℝ) ≤ (N : ℝ) ^ 2)
    (h4T_le_N : 4 * L ^ (A₀ + 4) + 3 ≤ (N : ℝ)) (hlog4N : Real.log (4 * (N : ℝ)) + 1 ≤ 2 * L)
    (hP_scale_lo : Real.exp (L ^ α) ≤ 2 * (P_scale : ℝ))
    (hTmax_def : T_max = 2 * L ^ (A₀ + 4))
    (hT_le : T_int ≤ T_max) (hu : |u| ≤ T_max) :
    let J_lo : ℤ := ⌊-T_int⌋
    let J_hi : ℤ := ⌈T_int⌉
    let E : Finset (DirichletCharacter ℂ Q × ℤ) :=
      (Finset.univ ×ˢ Finset.Ico J_lo J_hi).filter fun p =>
        ∃ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int,
          L ^ (-H_s) < ‖P_tilde P_scale P_set θ_char p.1 (τ + u)‖
    (E.card : ℝ) ≤
      3200 * (11 * L ^ 2) *
        Real.exp ((3 * L ^ (1 - α) + 2) * Real.log (10 * L ^ (1 - α + 2 * H_s))) := by
  intro J_lo J_hi E
  have hL_pos : 0 < L := by linarith
  set δ_s : ℝ := L ^ (-H_s)
  have hδ_pos : 0 < δ_s := Real.rpow_pos_of_pos hL_pos _
  set T_tot : ℝ := 2 * T_max + 2
  have hT_tot1 : 1 ≤ T_tot := by
    have : 0 ≤ L ^ (A₀ + 4) := Real.rpow_nonneg hL_pos.le _
    dsimp only [T_tot]; linarith
  set E_P : Finset (DirichletCharacter ℂ Q × ℤ) :=
    (Finset.univ ×ˢ Finset.Icc (⌊-T_tot⌋ - 1) (⌈T_tot⌉ + 1)).filter fun p =>
      ∃ t ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_tot) T_tot,
        δ_s < ‖P_tilde P_scale P_set θ_char p.1 t‖
  have hE_sub : E ⊆ E_P.image (fun p => (p.1, p.2 - ⌊u⌋)) ∪
      E_P.image (fun p => (p.1, p.2 - ⌊u⌋ - 1)) := by
    intro p hp
    obtain ⟨τ, ⟨hτI, hτT⟩, hPgt⟩ := (Finset.mem_filter.mp hp).2
    set t : ℝ := τ + u
    set m : ℤ := ⌊t⌋
    have ht_T : t ∈ Set.Icc (-T_tot) T_tot := by
      have hτ_abs : |τ| ≤ T_max := (abs_le.mpr hτT).trans hT_le
      have ht_abs : |t| ≤ T_tot := by
        dsimp only [t, T_tot]
        linarith [abs_add_le τ u, hτ_abs, hu]
      exact abs_le.mp ht_abs
    have hm_lo : ⌊-T_tot⌋ - 1 ≤ m := by
      have : ⌊-T_tot⌋ ≤ ⌊t⌋ := Int.floor_mono ht_T.1
      omega
    have hm_hi : m ≤ ⌈T_tot⌉ + 1 := by
      have h1 : (m : ℝ) ≤ t := Int.floor_le t
      have h2 : t ≤ (⌈T_tot⌉ : ℝ) := ht_T.2.trans (Int.le_ceil T_tot)
      have h3 : m ≤ ⌈T_tot⌉ := by exact_mod_cast (h1.trans h2)
      omega
    have hm_mem : (p.1, m) ∈ E_P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩⟩,
        t, ⟨⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩, ht_T⟩, hPgt⟩
    have hm_ge : p.2 + ⌊u⌋ ≤ m := by
      apply Int.le_floor.mpr
      push_cast
      linarith [hτI.1, Int.floor_le u]
    have hm_le : m ≤ p.2 + ⌊u⌋ + 1 := by
      have hlt : t < ((p.2 + ⌊u⌋ + 2 : ℤ) : ℝ) := by
        push_cast
        linarith [hτI.2, Int.lt_floor_add_one u]
      have hmlt : m < p.2 + ⌊u⌋ + 2 := Int.floor_lt.mpr hlt
      omega
    have hcases : p.2 = m - ⌊u⌋ ∨ p.2 = m - ⌊u⌋ - 1 := by omega
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hcases with h1 | h2
    · left; exact ⟨(p.1, m), hm_mem, Prod.ext rfl h1.symm⟩
    · right; exact ⟨(p.1, m), hm_mem, Prod.ext rfl h2.symm⟩
  have hcard_le_2 : E.card ≤ 2 * E_P.card := by
    calc E.card ≤ (E_P.image (fun p => (p.1, p.2 - ⌊u⌋)) ∪
          E_P.image (fun p => (p.1, p.2 - ⌊u⌋ - 1))).card := Finset.card_le_card hE_sub
      _ ≤ (E_P.image (fun p => (p.1, p.2 - ⌊u⌋))).card +
          (E_P.image (fun p => (p.1, p.2 - ⌊u⌋ - 1))).card := Finset.card_union_le _ _
      _ ≤ E_P.card + E_P.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * E_P.card := (two_mul _).symm
  have h2P_gt1 : (1 : ℝ) < 2 * (P_scale : ℝ) := by
    have : (2 : ℝ) ≤ (P_scale : ℝ) := by exact_mod_cast hP_scale2
    linarith
  have hlog2P_pos : 0 < Real.log (2 * (P_scale : ℝ)) := Real.log_pos h2P_gt1
  set ℓ : ℕ := ⌈Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) / Real.log (2 * (P_scale : ℝ))⌉₊ + 1
  have hℓ1 : 1 ≤ ℓ := Nat.le_add_left 1 _
  have hφ_pos : (0 : ℝ) < (Nat.totient Q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q)))
  have hbal : (Nat.totient Q : ℝ) * (T_tot + 1) ≤ (2 * (P_scale : ℝ)) ^ ℓ := by
    have hceil : Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) / Real.log (2 * (P_scale : ℝ)) ≤ (ℓ : ℝ) := by
      have := Nat.le_ceil (Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) / Real.log (2 * (P_scale : ℝ)))
      dsimp only [ℓ]; push_cast; linarith
    have hlog_le : Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) ≤ Real.log ((2 * (P_scale : ℝ)) ^ ℓ) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog2P_pos).mp hceil
    have hexp := Real.exp_le_exp.mpr hlog_le
    have hφ_pos : (0 : ℝ) < (Nat.totient Q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q)))
    rwa [Real.exp_log (mul_pos hφ_pos (by linarith)), Real.exp_log (pow_pos (by linarith) ℓ)] at hexp
  have h53 := major_arc_large_value_set_card (Q := Q) hT_tot1 hδ_pos hP_scale2 hℓ1 hbal hP_set hθ E_P
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hφT_le : (Nat.totient Q : ℝ) * (T_tot + 1) ≤ (N : ℝ) ^ 3 := by
    have hφ_le_Q : (Nat.totient Q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
    have hTtot_le : T_tot + 1 ≤ (N : ℝ) := by dsimp only [T_tot]; linarith [hTmax_def, h4T_le_N]
    calc (Nat.totient Q : ℝ) * (T_tot + 1) ≤ (N : ℝ) ^ 2 * (N : ℝ) :=
          mul_le_mul (hφ_le_Q.trans hQ_le_N2) hTtot_le (by linarith) (sq_nonneg _)
      _ = (N : ℝ) ^ 3 := by ring
  have hlog_num : Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) ≤ 3 * L := by
    have hφ_pos : (0 : ℝ) < (Nat.totient Q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q)))
    have h1 := Real.log_le_log (mul_pos hφ_pos (by linarith)) hφT_le
    rw [Real.log_pow, ← hL_def] at h1; push_cast at h1; exact h1
  have hlog_den : L ^ α ≤ Real.log (2 * (P_scale : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hP_scale_lo
    rwa [Real.log_exp] at h1
  have hℓ_le : (ℓ : ℝ) ≤ 3 * L ^ (1 - α) + 2 := by
    have hratio : Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) / Real.log (2 * (P_scale : ℝ)) ≤
        3 * L ^ (1 - α) := by
      have h1 : Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) / Real.log (2 * (P_scale : ℝ)) ≤
          (3 * L) / (L ^ α) := by
        rcases le_or_gt (Real.log ((Nat.totient Q : ℝ) * (T_tot + 1))) 0 with hle0 | hgt0
        · exact (div_nonpos_of_nonpos_of_nonneg hle0 hlog2P_pos.le).trans
            (div_nonneg (mul_nonneg (nn_ofNat 3) hL_pos.le) (Real.rpow_nonneg hL_pos.le _))
        · exact div_le_div₀ (mul_nonneg (nn_ofNat 3) hL_pos.le) hlog_num (Real.rpow_pos_of_pos hL_pos α) hlog_den
      have h2 : (3 * L) / L ^ α = 3 * L ^ (1 - α) := by
        rw [Real.rpow_sub hL_pos, Real.rpow_one]; ring
      linarith
    dsimp only [ℓ]; push_cast
    rcases le_or_gt (Real.log ((Nat.totient Q : ℝ) * (T_tot + 1)) / Real.log (2 * (P_scale : ℝ))) 0 with hle0 | hgt0
    · rw [Nat.ceil_eq_zero.mpr hle0]; push_cast; linarith [Real.rpow_nonneg hL_pos.le (1 - α)]
    · have hceil_lt := Nat.ceil_lt_add_one hgt0.le
      linarith
  have hL1mα_ge1 : (1 : ℝ) ≤ L ^ (1 - α) := Real.one_le_rpow (by linarith) (by linarith)
  have hbase_le : 2 * (ℓ : ℝ) / δ_s ^ 2 ≤ 10 * L ^ (1 - α + 2 * H_s) := by
    have h2ℓ : 2 * (ℓ : ℝ) ≤ 10 * L ^ (1 - α) := by linarith
    have hδ2 : δ_s ^ 2 = L ^ (-2 * H_s) := by
      dsimp only [δ_s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    have hneg_eq : -(-2 * H_s) = 2 * H_s := by ring
    rw [hδ2, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, hneg_eq]
    calc 2 * (ℓ : ℝ) * L ^ (2 * H_s)
        ≤ (10 * L ^ (1 - α)) * L ^ (2 * H_s) :=
          mul_le_mul_of_nonneg_right h2ℓ (Real.rpow_nonneg hL_pos.le _)
      _ = 10 * (L ^ (1 - α) * L ^ (2 * H_s)) := by ring
      _ = 10 * L ^ (1 - α + 2 * H_s) := by rw [← Real.rpow_add hL_pos]
  have hbase_pos : 0 < 2 * (ℓ : ℝ) / δ_s ^ 2 :=
    div_pos (mul_pos (pos_ofNat 2) (by exact_mod_cast hℓ1)) (sq_pos_of_pos hδ_pos)
  have hbase_ge1 : 1 ≤ 2 * (ℓ : ℝ) / δ_s ^ 2 := by
    have hδ_le1 : δ_s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hδ2_le1 : δ_s ^ 2 ≤ 1 := (pow_le_pow_left₀ hδ_pos.le hδ_le1 2).trans one_sq_le_oneR
    rw [one_le_div (pow_pos hδ_pos 2)]
    have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    linarith
  have hpow_le : (2 * (ℓ : ℝ) / δ_s ^ 2) ^ ℓ ≤
      Real.exp ((3 * L ^ (1 - α) + 2) * Real.log (10 * L ^ (1 - α + 2 * H_s))) := by
    have h1 : (2 * (ℓ : ℝ) / δ_s ^ 2) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log (2 * (ℓ : ℝ) / δ_s ^ 2)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
    rw [h1]
    apply Real.exp_le_exp.mpr
    have hlog_nn : 0 ≤ Real.log (2 * (ℓ : ℝ) / δ_s ^ 2) := Real.log_nonneg hbase_ge1
    have hlog_b := Real.log_le_log hbase_pos hbase_le
    exact mul_le_mul hℓ_le hlog_b hlog_nn (add_nonneg (mul_nonneg (nn_ofNat 3) (Real.rpow_nonneg hL_pos.le _)) (nn_ofNat 2))
  have hlin_le : 1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ)) ≤ 11 * L ^ 2 := by
    have hlog2P_le : Real.log (2 * (P_scale : ℝ)) ≤ 2 * L := by
      have h1 : 2 * (P_scale : ℝ) ≤ 4 * (N : ℝ) := by
        have hP_le : (P_scale : ℝ) ≤ (N : ℝ) := by exact_mod_cast hP_scale_hi
        linarith
      have h2 := Real.log_le_log (mul_pos (pos_ofNat 2) (by exact_mod_cast (show 0 < P_scale by omega))) h1
      linarith [hlog4N]
    have hℓ_le_5L : (ℓ : ℝ) ≤ 5 * L := by
      have hL1mα_le : L ^ (1 - α) ≤ L := by
        calc L ^ (1 - α) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = L := Real.rpow_one L
      linarith
    have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
    calc 1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))
        ≤ 1 + (5 * L) * (2 * L) :=
          add_le_add le_rfl (mul_le_mul hℓ_le_5L hlog2P_le hlog2P_pos.le (by linarith))
      _ = 1 + 10 * L ^ 2 := by ring
      _ ≤ 11 * L ^ 2 := by linarith
  calc (E.card : ℝ)
      ≤ 2 * (E_P.card : ℝ) := by exact_mod_cast hcard_le_2
    _ ≤ 2 * (1600 * (2 * (ℓ : ℝ) / δ_s ^ 2) ^ ℓ * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ)))) :=
        mul_le_mul_of_nonneg_left h53 (nn_ofNat 2)
    _ = 3200 * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) * (2 * (ℓ : ℝ) / δ_s ^ 2) ^ ℓ := by ring
    _ ≤ 3200 * (11 * L ^ 2) *
          Real.exp ((3 * L ^ (1 - α) + 2) * Real.log (10 * L ^ (1 - α + 2 * H_s))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlin_le (nn_ofNat 3200)) hpow_le
          (pow_nonneg hbase_pos.le _) (mul_nonneg (nn_ofNat 3200) (mul_nonneg (nn_ofNat 11) (sq_nonneg L)))

/-- Uniform `M_tilde_twisted` bound helper for `major_arc_J_bound` (via Lemma 5.5). -/
private lemma major_arc_J_bound_M_unif {σ₀ ζ δ₁ A₀ ε C_M K_M L T_int T_max v : ℝ}
    (hζ_lt : ζ < 1) (hδ₁_pos : 0 < δ₁) (hσ₁_lt : (1 + σ₀) / 2 < 1)
    (hε_def : ε = δ₁ * (1 - (1 + σ₀) / 2) / 16) (hC_M_pos : 0 < C_M)
    (hC_M : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (τ_eff : ℝ)
      (z N M M' : ℕ), 3 ≤ z → 1 ≤ N → 2 ≤ M → M ≤ M' → M' ≤ 2 * M →
      ‖M_tilde M M' z N χ τ_eff‖ ≤
        C_M * ((N.primeFactors.card : ℝ) / (z : ℝ) +
          (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - (1 + σ₀) / 2)) *
            ((Q : ℝ) * ((M : ℝ) + |τ_eff| + 3)) ^ ε))
    {N Q q_ext M M' N₀ : ℕ} [NeZero Q] [NeZero q_ext]
    (hN3 : 3 ≤ N) (hL_def : L = Real.log (N : ℝ)) (hL2 : 2 ≤ L)
    (hQ_le_N2 : (Q : ℝ) ≤ (N : ℝ) ^ 2) (hQ_rad : ∀ p : ℕ, p.Prime → p ∣ Q → p ∣ N)
    (hqext_le_N : (q_ext : ℝ) ≤ (N : ℝ)) (hqext_le_expζ : (q_ext : ℝ) + 1 ≤ Real.exp (L ^ ζ))
    (hexpζ_ge4 : 4 ≤ Real.exp (L ^ ζ))
    (hM2 : 2 ≤ M) (hN₀2 : 2 ≤ N₀) (hM_lo : (N : ℝ) ^ δ₁ ≤ (M : ℝ))
    (hMM' : M ≤ M') (hM'2M : M' ≤ 2 * M) (hMN_le : M * N₀ ≤ N)
    (hTmax_def : T_max = 2 * L ^ (A₀ + 4))
    (h4T_le_N : 4 * L ^ (A₀ + 4) + 3 ≤ (N : ℝ)) (hL10_le_N : L ^ (10 : ℕ) ≤ (N : ℝ))
    (hT_le : T_int ≤ T_max) (hv : |v| ≤ L ^ 10)
    (hBM_le : C_M * (4 * L * Real.exp (-(L ^ ζ)) +
        8 * L ^ 3 * Real.exp (-(δ₁ / 4) * L ^ (1 - ζ)) +
        2 * (3 : ℝ) ^ ε * L * (N : ℝ) ^ (-(δ₁ * (1 - (1 + σ₀) / 2) / 2))) ≤ L ^ (-K_M))
    (ξ_ext : DirichletCharacter ℂ q_ext) (χ : DirichletCharacter ℂ Q)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-T_int) T_int) :
    ‖M_tilde_twisted M M' ⌊Real.exp (L ^ ζ)⌋₊ N ξ_ext χ (τ - v)‖ ≤ L ^ (-K_M) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  set z : ℕ := ⌊Real.exp (L ^ ζ)⌋₊
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1mσ₁_pos : 0 < 1 - σ₁ := by linarith
  have hε_pos : 0 < ε := by rw [hε_def]; exact div_pos (mul_pos hδ₁_pos h1mσ₁_pos) (pos_ofNat 16)
  have hz3 : 3 ≤ z := Nat.le_floor (by push_cast; linarith)
  have hq_ext_le_z : q_ext ≤ z := by
    have hlt := Nat.lt_floor_add_one (Real.exp (L ^ ζ))
    exact_mod_cast (show (q_ext : ℝ) ≤ (z : ℝ) by linarith)
  rw [M_tilde_twisted_eq_M_tilde hq_ext_le_z hQ_rad ξ_ext χ (τ - v)]
  set χ_comb : DirichletCharacter ℂ (q_ext * Q) :=
    DirichletCharacter.changeLevel (dvd_mul_right q_ext Q) ξ_ext *
      DirichletCharacter.changeLevel (dvd_mul_left Q q_ext) χ
  have h55 := hC_M (q_ext * Q) χ_comb (τ - v) z N M M' hz3 (by omega) hM2 hMM' hM'2M
  have hz_ge_half : Real.exp (L ^ ζ) / 2 ≤ (z : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (L ^ ζ))
    linarith
  have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ ζ) := Nat.floor_le (Real.exp_pos _).le
  have hterm1 : (N.primeFactors.card : ℝ) / (z : ℝ) ≤ 4 * L * Real.exp (-(L ^ ζ)) := by
    have hpf : (N.primeFactors.card : ℝ) ≤ 2 * L := by
      rw [hL_def]; exact primeFactors_card_le_two_mul_log (by omega)
    calc (N.primeFactors.card : ℝ) / (z : ℝ)
        ≤ (2 * L) / (Real.exp (L ^ ζ) / 2) :=
          div_le_div₀ (mul_nonneg (nn_ofNat 2) hL_pos.le) hpf (half_pos (Real.exp_pos _)) hz_ge_half
      _ = 4 * L * Real.exp (-(L ^ ζ)) := by
          rw [div_div_eq_mul_div, Real.exp_neg, div_eq_mul_inv]; ring
  have hlog2z_le : Real.log (2 * (z : ℝ)) ≤ 2 * L := by
    have h1 : 2 * (z : ℝ) ≤ 2 * Real.exp (L ^ ζ) := by linarith
    have h2 : Real.log (2 * (z : ℝ)) ≤ Real.log (2 * Real.exp (L ^ ζ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < 2 * z by omega)) h1
    rw [Real.log_mul (ne_zero_ofNat 2) (Real.exp_pos _).ne', Real.log_exp] at h2
    have hLζ : L ^ ζ ≤ L := by
      calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hζ_lt.le
        _ = L := Real.rpow_one L
    have hlog2_le : Real.log 2 ≤ L := by linarith [Real.log_le_sub_one_of_pos (pos_ofNat 2)]
    linarith
  have hlog2z_nn : 0 ≤ Real.log (2 * (z : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * z by omega))
  have hterm2 : (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) ≤
      8 * L ^ 3 * Real.exp (-(δ₁ / 4) * L ^ (1 - ζ)) := by
    have hlogM_ge : δ₁ * L ≤ Real.log (M : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hN_pos δ₁) hM_lo
      rwa [Real.log_rpow hN_pos, ← hL_def] at this
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlogz_le : Real.log (z : ℝ) ≤ L ^ ζ := by
      have := Real.log_le_log (by exact_mod_cast (show 0 < z by omega)) hz_le_exp
      rwa [Real.log_exp] at this
    have hexp_arg : -(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ)) ≤ -(δ₁ / 4) * L ^ (1 - ζ) := by
      rw [neg_div, neg_mul, neg_le_neg_iff]
      have h1 : δ₁ * L / (4 * L ^ ζ) ≤ Real.log (M : ℝ) / (4 * Real.log (z : ℝ)) :=
        div_le_div₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))) hlogM_ge
          (mul_pos (pos_ofNat 4) hlogz_pos)
          (mul_le_mul_of_nonneg_left hlogz_le (nn_ofNat 4))
      have h2 : (δ₁ / 4) * L ^ (1 - ζ) = δ₁ * L / (4 * L ^ ζ) := by
        rw [Real.rpow_sub hL_pos, Real.rpow_one]; ring
      linarith
    calc (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ)))
        ≤ (2 * L) ^ 3 * Real.exp (-(δ₁ / 4) * L ^ (1 - ζ)) :=
          mul_le_mul (pow_le_pow_left₀ hlog2z_nn hlog2z_le 3) (Real.exp_le_exp.mpr hexp_arg)
            (Real.exp_pos _).le (pow_nonneg (mul_nonneg (nn_ofNat 2) hL_pos.le) 3)
      _ = 8 * L ^ 3 * Real.exp (-(δ₁ / 4) * L ^ (1 - ζ)) := by ring
  have hterm3 : Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
        (((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3)) ^ ε ≤
      2 * (3 : ℝ) ^ ε * L * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2)) := by
    have hM_rpow : (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) ≤
        (N : ℝ) ^ (-(3 / 4 : ℝ) * δ₁ * (1 - σ₁)) := by
      calc (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁))
          ≤ ((N : ℝ) ^ δ₁) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN_pos δ₁) hM_lo
              (mul_nonpos_of_nonpos_of_nonneg nonpos_neg_three_quarters h1mσ₁_pos.le)
        _ = (N : ℝ) ^ (-(3 / 4 : ℝ) * δ₁ * (1 - σ₁)) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hbase_le : ((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3) ≤ 3 * (N : ℝ) ^ 4 := by
      have hqQ : ((q_ext * Q : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
        push_cast
        calc (q_ext : ℝ) * (Q : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ 2 :=
              mul_le_mul hqext_le_N hQ_le_N2 (Nat.cast_nonneg _) hN_pos.le
          _ = (N : ℝ) ^ 3 := by ring
      have hfac : (M : ℝ) + |τ - v| + 3 ≤ 3 * (N : ℝ) := by
        have h2M : 2 * M ≤ N := by
          have h1 : M * 2 ≤ M * N₀ := Nat.mul_le_mul_left M hN₀2
          linarith [h1, hMN_le]
        have hM_half : (M : ℝ) ≤ (N : ℝ) / 2 := by
          have : (2 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2M
          linarith
        have hτv_tight : |τ - v| + 3 ≤ 2 * (N : ℝ) := by
          have hτ_abs : |τ| ≤ T_max := (abs_le.mpr hτ).trans hT_le
          have hv_le : |v| ≤ (N : ℝ) := hv.trans hL10_le_N
          have hT3 : T_max + 3 ≤ (N : ℝ) := by
            rw [hTmax_def]; linarith [h4T_le_N, Real.rpow_nonneg hL_pos.le (A₀ + 4)]
          linarith [abs_sub τ v]
        linarith
      calc ((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3)
          ≤ (N : ℝ) ^ 3 * (3 * (N : ℝ)) :=
            mul_le_mul hqQ hfac (by linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg (τ - v)]) (pow_nonneg hN_pos.le 3)
        _ = 3 * (N : ℝ) ^ 4 := by ring
    have hε_rpow : (((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3)) ^ ε ≤
        (3 : ℝ) ^ ε * (N : ℝ) ^ (4 * ε) := by
      calc (((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3)) ^ ε
          ≤ (3 * (N : ℝ) ^ 4) ^ ε :=
            Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _)
              (by linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg (τ - v)])) hbase_le hε_pos.le
        _ = (3 : ℝ) ^ ε * ((N : ℝ) ^ (4 : ℕ)) ^ ε := Real.mul_rpow (nn_ofNat 3) (pow_nonneg hN_pos.le 4)
        _ = (3 : ℝ) ^ ε * (N : ℝ) ^ (4 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
    have hcomb_N : (N : ℝ) ^ (-(3 / 4 : ℝ) * δ₁ * (1 - σ₁)) * (N : ℝ) ^ (4 * ε) =
        (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; rw [hε_def]; ring
    calc Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            (((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3)) ^ ε
        ≤ (2 * L) * (N : ℝ) ^ (-(3 / 4 : ℝ) * δ₁ * (1 - σ₁)) *
            ((3 : ℝ) ^ ε * (N : ℝ) ^ (4 * ε)) :=
          mul3_le hlog2z_nn (Real.rpow_nonneg (Nat.cast_nonneg M) _)
            (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (by linarith [Nat.cast_nonneg (α := ℝ) M, abs_nonneg (τ - v)])) _)
            hlog2z_le hM_rpow hε_rpow
      _ = 2 * (3 : ℝ) ^ ε * L * ((N : ℝ) ^ (-(3 / 4 : ℝ) * δ₁ * (1 - σ₁)) * (N : ℝ) ^ (4 * ε)) := by ring
      _ = 2 * (3 : ℝ) ^ ε * L * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2)) := by rw [hcomb_N]
  calc ‖M_tilde M M' z N χ_comb (τ - v)‖
      ≤ C_M * ((N.primeFactors.card : ℝ) / (z : ℝ) +
          (Real.log (2 * (z : ℝ))) ^ 3 * Real.exp (-(Real.log (M : ℝ)) / (4 * Real.log (z : ℝ))) +
          Real.log (2 * (z : ℝ)) * (M : ℝ) ^ (-(3 / 4 : ℝ) * (1 - σ₁)) *
            (((q_ext * Q : ℕ) : ℝ) * ((M : ℝ) + |τ - v| + 3)) ^ ε) := h55
    _ ≤ C_M * (4 * L * Real.exp (-(L ^ ζ)) +
          8 * L ^ 3 * Real.exp (-(δ₁ / 4) * L ^ (1 - ζ)) +
          2 * (3 : ℝ) ^ ε * L * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hterm1 hterm2) hterm3) hC_M_pos.le
    _ ≤ L ^ (-K_M) := hBM_le

/-- Algebraic combination for the large-value branch of `major_arc_J_bound`. -/
private lemma major_arc_J_bound_large_combine
    {Q N M N₀ N₀' : ℕ} [NeZero Q]
    {L T_max A₀ C_β H K_M δ₁ σ₁ ε C_gram C_div : ℝ}
    (hL_def : L = Real.log (N : ℝ)) (hL2 : 2 ≤ L)
    (hTmax_def : T_max = 2 * L ^ (A₀ + 4))
    (hA₀_pos : 0 < A₀) (_hC_β : 0 ≤ C_β)
    (hKM_def : K_M = (H + 2 * C_β + 5) / 2)
    (hδ₁_pos : 0 < δ₁) (hσ₁_lt : σ₁ < 1)
    (hε_def : ε = δ₁ * (1 - σ₁) / 16)
    (hC_gram_pos : 0 < C_gram) (hC_div_pos : 0 < C_div)
    (hC_div : ∀ Q' : ℕ, 1 ≤ Q' → (Q'.divisors.card : ℝ) ≤ C_div * (Q' : ℝ) ^ (δ₁ / 4))
    (hN3 : 3 ≤ N) (hNQ : N ≤ Q) (hQ_le_N2 : (Q : ℝ) ≤ (N : ℝ) ^ 2)
    (hM2 : 2 ≤ M) (hN₀2 : 2 ≤ N₀) (hN₀_lo : (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ))
    (hMN_le : M * N₀ ≤ N)
    (h4T_le_N : 4 * L ^ (A₀ + 4) + 3 ≤ (N : ℝ))
    (hlog2N2 : Real.log (2 * (N : ℝ) ^ 2) ≤ 3 * L)
    (hlog2T : Real.log (2 * (2 * L ^ (A₀ + 4))) + 1 ≤ L)
    (hlarge_const : 288 * C_gram * L ^ (-2 : ℝ) ≤ 1)
    (hdiv_le1 : C_div * (2 * L ^ (A₀ + 4)) ^ 2 * (N : ℝ) ^ (-(δ₁ / 2)) ≤ 1)
    (hthird_le1 : (3 : ℝ) ^ ε * (N : ℝ) ^ (-(9 / 16 : ℝ) * δ₁ * (1 - σ₁)) ≤ 1)
    {β_seq : ℕ → ℂ} {E : Finset (DirichletCharacter ℂ Q × ℤ)}
    {τ_pt : DirichletCharacter ℂ Q × ℤ → ℝ} {S_large : ℝ}
    (hdisc : S_large ≤ (L ^ (-K_M)) ^ 2 * ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2)
    (hE_card_le : (E.card : ℝ) ≤ (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4))
    (h54 : ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 ≤
      C_gram * (L ^ C_β) ^ 2 *
        ((1 + Real.log (2 * T_max)) * (1 + Real.log (Q : ℝ)) +
          (Q.divisors.card : ℝ) * T_max ^ 2 / (N₀ : ℝ) +
          (E.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)) ^ ε)) :
    S_large ≤ (1 / 2) * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) := by
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1mσ₁_pos : 0 < 1 - σ₁ := by linarith
  have hε_pos : 0 < ε := by rw [hε_def]; exact div_pos (mul_pos hδ₁_pos h1mσ₁_pos) (pos_ofNat 16)
  have hTmax_ge1 : 1 ≤ T_max := by
    rw [hTmax_def]
    have : (1 : ℝ) ≤ L ^ (A₀ + 4) := Real.one_le_rpow (by linarith) (by linarith)
    linarith
  have hg1 : (1 + Real.log (2 * T_max)) * (1 + Real.log (Q : ℝ)) ≤ 3 * L ^ 2 := by
    have h1 : 1 + Real.log (2 * T_max) ≤ L := by rw [hTmax_def]; linarith [hlog2T]
    have h1_nn : 0 ≤ 1 + Real.log (2 * T_max) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T_max by linarith)
      linarith
    have h2 : 1 + Real.log (Q : ℝ) ≤ 3 * L := by
      have hlogQ : Real.log (Q : ℝ) ≤ 2 * L := by
        have := Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) hQ_le_N2
        rw [Real.log_pow, ← hL_def] at this
        push_cast at this; linarith
      linarith
    have h2_nn : 0 ≤ 1 + Real.log (Q : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast (show 1 ≤ Q by omega))
      linarith
    calc (1 + Real.log (2 * T_max)) * (1 + Real.log (Q : ℝ))
        ≤ L * (3 * L) := mul_le_mul h1 h2 h2_nn hL_pos.le
      _ = 3 * L ^ 2 := by ring
  have hg2 : (Q.divisors.card : ℝ) * T_max ^ 2 / (N₀ : ℝ) ≤ 1 := by
    have hQd : (Q.divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ (δ₁ / 2) := by
      have h1 := hC_div Q (by omega)
      have h2 : (Q : ℝ) ^ (δ₁ / 4) ≤ (N : ℝ) ^ (δ₁ / 2) := by
        calc (Q : ℝ) ^ (δ₁ / 4) ≤ ((N : ℝ) ^ (2 : ℕ)) ^ (δ₁ / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le_N2 (by linarith)
          _ = (N : ℝ) ^ (δ₁ / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_div_pos.le)
    have hN₀_inv : 1 / (N₀ : ℝ) ≤ (N : ℝ) ^ (-δ₁) := by
      rw [Real.rpow_neg hN_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos δ₁) hN₀_lo
    have hcomb : (N : ℝ) ^ (δ₁ / 2) * (N : ℝ) ^ (-δ₁) = (N : ℝ) ^ (-(δ₁ / 2)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    calc (Q.divisors.card : ℝ) * T_max ^ 2 / (N₀ : ℝ)
        = (Q.divisors.card : ℝ) * T_max ^ 2 * (1 / (N₀ : ℝ)) := by ring
      _ ≤ (C_div * (N : ℝ) ^ (δ₁ / 2)) * T_max ^ 2 * (N : ℝ) ^ (-δ₁) :=
          mul3_le (Nat.cast_nonneg _) (sq_nonneg _) (div_nonneg zero_le_one (Nat.cast_nonneg N₀)) hQd le_rfl hN₀_inv
      _ = C_div * T_max ^ 2 * ((N : ℝ) ^ (δ₁ / 2) * (N : ℝ) ^ (-δ₁)) := by ring
      _ = C_div * (2 * L ^ (A₀ + 4)) ^ 2 * (N : ℝ) ^ (-(δ₁ / 2)) := by rw [hcomb, hTmax_def]
      _ ≤ 1 := hdiv_le1
  have hg3 : (E.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)) ^ ε ≤ 1 := by
    have hN₀_pow : (N₀ : ℝ) ^ (σ₁ - 1) ≤ (N : ℝ) ^ (-δ₁ * (1 - σ₁)) := by
      calc (N₀ : ℝ) ^ (σ₁ - 1) ≤ ((N : ℝ) ^ δ₁) ^ (σ₁ - 1) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN_pos δ₁) hN₀_lo (by linarith)
        _ = (N : ℝ) ^ (-δ₁ * (1 - σ₁)) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hN₀_le_N : (N₀ : ℝ) ≤ (N : ℝ) := by
      have : N₀ ≤ N := (Nat.le_mul_of_pos_left N₀ (by omega : 0 < M)).trans hMN_le
      exact_mod_cast this
    have harg_le : (Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3) ≤ 3 * (N : ℝ) ^ 3 := by
      have hfac : (N₀ : ℝ) + 2 * T_max + 3 ≤ 3 * (N : ℝ) := by
        rw [hTmax_def]; linarith [hN₀_le_N, h4T_le_N]
      calc (Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)
          ≤ (N : ℝ) ^ 2 * (3 * (N : ℝ)) :=
            mul_le_mul hQ_le_N2 hfac (by linarith [Nat.cast_nonneg (α := ℝ) N₀]) (sq_nonneg _)
        _ = 3 * (N : ℝ) ^ 3 := by ring
    have hε_le : ((Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)) ^ ε ≤ (3 : ℝ) ^ ε * (N : ℝ) ^ (3 * ε) := by
      calc ((Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)) ^ ε
          ≤ (3 * (N : ℝ) ^ 3) ^ ε :=
            Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg Q) (by linarith [Nat.cast_nonneg (α := ℝ) N₀]))
              harg_le hε_pos.le
        _ = (3 : ℝ) ^ ε * ((N : ℝ) ^ (3 : ℕ)) ^ ε := Real.mul_rpow (nn_ofNat 3) (pow_nonneg hN_pos.le 3)
        _ = (3 : ℝ) ^ ε * (N : ℝ) ^ (3 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, Nat.cast_ofNat]
    have hcomb_N : (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) * (N : ℝ) ^ (-δ₁ * (1 - σ₁)) * (N : ℝ) ^ (3 * ε) =
        (N : ℝ) ^ (-(9 / 16 : ℝ) * δ₁ * (1 - σ₁)) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; rw [hε_def]; ring
    calc (E.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)) ^ ε
        ≤ (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) * (N : ℝ) ^ (-δ₁ * (1 - σ₁)) *
            ((3 : ℝ) ^ ε * (N : ℝ) ^ (3 * ε)) :=
          mul3_le (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N₀) _)
            (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg Q) (by linarith [Nat.cast_nonneg (α := ℝ) N₀])) _)
            hE_card_le hN₀_pow hε_le
      _ = (3 : ℝ) ^ ε * ((N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) * (N : ℝ) ^ (-δ₁ * (1 - σ₁)) * (N : ℝ) ^ (3 * ε)) := by
            ring
      _ = (3 : ℝ) ^ ε * (N : ℝ) ^ (-(9 / 16 : ℝ) * δ₁ * (1 - σ₁)) := by rw [hcomb_N]
      _ ≤ 1 := hthird_le1
  have hsum_gram_le : ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 ≤
      4 * C_gram * L ^ (2 * C_β + 2) := by
    have h3terms : (1 + Real.log (2 * T_max)) * (1 + Real.log (Q : ℝ)) +
        (Q.divisors.card : ℝ) * T_max ^ 2 / (N₀ : ℝ) +
        (E.card : ℝ) * (N₀ : ℝ) ^ (σ₁ - 1) * ((Q : ℝ) * ((N₀ : ℝ) + 2 * T_max + 3)) ^ ε ≤
        4 * L ^ 2 := by
      have hL2_ge4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith only [hL2]
      linarith only [hg1, hg2, hg3, hL2_ge4]
    have hpow_comb : (L ^ C_β) ^ 2 * (4 * L ^ 2) = 4 * L ^ (2 * C_β + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
        rpow_twoR L]
      calc L ^ (C_β * (2 : ℕ)) * (4 * L ^ (2 : ℝ))
          = 4 * (L ^ (C_β * (2 : ℕ)) * L ^ (2 : ℝ)) := by ring
        _ = 4 * L ^ (C_β * (2 : ℕ) + 2) := by rw [← Real.rpow_add hL_pos]
        _ = 4 * L ^ (2 * C_β + 2) := by congr 2; push_cast; ring
    calc ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2
        ≤ C_gram * (L ^ C_β) ^ 2 * (4 * L ^ 2) :=
          h54.trans (mul_le_mul_of_nonneg_left h3terms (mul_nonneg hC_gram_pos.le (sq_nonneg _)))
      _ = 4 * C_gram * L ^ (2 * C_β + 2) := by rw [mul_assoc, hpow_comb]; ring
  have hφX_ge : 1 / (12 * L) ≤ (Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ) := by
    have h1 := totient_div_ge_inv_four_log (show 1 ≤ Q by omega)
    have hlog2Q : Real.log (2 * (Q : ℝ)) ≤ 3 * L := by
      have h2Q : 2 * (Q : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by linarith
      exact (Real.log_le_log (by exact_mod_cast (show 0 < 2 * Q by omega)) h2Q).trans hlog2N2
    have hlog2Q_pos : 0 < Real.log (2 * (Q : ℝ)) :=
      Real.log_pos (by exact_mod_cast (show 1 < 2 * Q by omega))
    have hMNQ : ((M * N₀ : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hMN_le.trans hNQ)
    have hMN_pos : (0 : ℝ) < ((M * N₀ : ℕ) : ℝ) :=
      by exact_mod_cast (Nat.mul_pos (by omega : 0 < M) (by omega : 0 < N₀))
    calc 1 / (12 * L) = 1 / (4 * (3 * L)) := by ring
      _ ≤ 1 / (4 * Real.log (2 * (Q : ℝ))) :=
          one_div_le_one_div_of_le (mul_pos (pos_ofNat 4) hlog2Q_pos) (by linarith)
      _ ≤ (Nat.totient Q : ℝ) / (Q : ℝ) := h1
      _ ≤ (Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMN_pos hMNQ
  have hpow_final : (L ^ (-K_M)) ^ 2 * (4 * C_gram * L ^ (2 * C_β + 2)) =
      (96 * C_gram * L ^ (-2 : ℝ)) * ((1 / 2) * (1 / (12 * L)) * L ^ (-H)) := by
    have hKM2 : (L ^ (-K_M)) ^ 2 = L ^ (-2 * K_M) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    rw [hKM2]
    have hL_eq : L ^ (-2 * K_M) * L ^ (2 * C_β + 2) = L ^ (-2 : ℝ) * L⁻¹ * L ^ (-H) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_neg_one L, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1; rw [hKM_def]; ring
    calc L ^ (-2 * K_M) * (4 * C_gram * L ^ (2 * C_β + 2))
        = 4 * C_gram * (L ^ (-2 * K_M) * L ^ (2 * C_β + 2)) := by ring
      _ = 4 * C_gram * (L ^ (-2 : ℝ) * L⁻¹ * L ^ (-H)) := by rw [hL_eq]
      _ = (96 * C_gram * L ^ (-2 : ℝ)) * ((1 / 2) * (1 / (12 * L)) * L ^ (-H)) := by
          simp only [one_div, mul_inv]; ring
  have h96_le1 : 96 * C_gram * L ^ (-2 : ℝ) ≤ 1 := by
    have hnn : 0 ≤ C_gram * L ^ (-2 : ℝ) := mul_nonneg hC_gram_pos.le (Real.rpow_nonneg hL_pos.le _)
    linarith [hlarge_const]
  calc S_large
      ≤ (L ^ (-K_M)) ^ 2 * ∑ p ∈ E, ‖N_tilde N₀ N₀' β_seq p.1 (τ_pt p)‖ ^ 2 := hdisc
    _ ≤ (L ^ (-K_M)) ^ 2 * (4 * C_gram * L ^ (2 * C_β + 2)) :=
        mul_le_mul_of_nonneg_left hsum_gram_le (sq_nonneg _)
    _ = (96 * C_gram * L ^ (-2 : ℝ)) * ((1 / 2) * (1 / (12 * L)) * L ^ (-H)) := hpow_final
    _ ≤ 1 * ((1 / 2) * (1 / (12 * L)) * L ^ (-H)) :=
        mul_le_mul_of_nonneg_right h96_le1
          (mul_nonneg (mul_nonneg nn_half (div_nonneg zero_le_one (mul_nonneg (nn_ofNat 12) hL_pos.le)))
            (Real.rpow_nonneg hL_pos.le _))
    _ = (1 / 2) * (1 / (12 * L)) * L ^ (-H) := one_mul _
    _ ≤ (1 / 2) * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφX_ge nn_half) (Real.rpow_nonneg hL_pos.le _)

/-- Eventual threshold bundle for `major_arc_J_bound`. -/
private lemma major_arc_J_bound_thresholds
    {α ζ δ₁ A₀ σ₁ ε C_gram C_M C_div H_s K_M : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1)
    (hδ₁_pos : 0 < δ₁) (hA₀_pos : 0 < A₀) (hσ₁_lt : σ₁ < 1)
    {q₁ : ℕ} (hq₁ : 1 ≤ q₁) :
    ∃ N₀_thr : ℕ, ∀ N : ℕ, N₀_thr ≤ N →
      (3 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
        (Real.log (N : ℝ)) ^ A₀ ≤ (N : ℝ) ∧
        (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ ≤ (N : ℝ) ∧
        (2 : ℝ) ≤ (N : ℝ) ^ δ₁ ∧
        4 * (Real.log (N : ℝ)) ^ (A₀ + 4) + 3 ≤ (N : ℝ) ∧
        (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ∧
        2 * (Real.log (N : ℝ)) ^ (A₀ + 4) ≤ (N : ℝ) ∧
        Real.log (4 * (N : ℝ)) + 1 ≤ 2 * Real.log (N : ℝ) ∧
        Real.log (2 * (N : ℝ) ^ 2) ≤ 3 * Real.log (N : ℝ) ∧
        Real.log (2 * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4))) + 1 ≤ Real.log (N : ℝ) ∧
        (4 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) ∧
        (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) ∧
        640 * (Real.log (N : ℝ)) ^ (-3 : ℝ) ≤ 1 / 2 ∧
        288 * C_gram * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ 1) ∧
      (C_div * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4)) ^ 2 * (N : ℝ) ^ (-(δ₁ / 2)) ≤ 1 ∧
        (3200 : ℝ) * (11 * (Real.log (N : ℝ)) ^ 2) *
          Real.exp ((3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) *
            Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s))) ≤
          (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) ∧
        (3 : ℝ) ^ ε * (N : ℝ) ^ (-(9 / 16 : ℝ) * δ₁ * (1 - σ₁)) ≤ 1) ∧
      C_M * (4 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ ζ)) +
        8 * (Real.log (N : ℝ)) ^ 3 * Real.exp (-(δ₁ / 4) * (Real.log (N : ℝ)) ^ (1 - ζ)) +
        2 * (3 : ℝ) ^ ε * Real.log (N : ℝ) * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2))) ≤
      (Real.log (N : ℝ)) ^ (-K_M) := by
  have h1mσ₁_pos : 0 < 1 - σ₁ := by linarith
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_base : ∀ᶠ N : ℕ in atTop,
      3 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ A₀ ≤ (N : ℝ) ∧
      (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ ≤ (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ₁ ∧
      4 * (Real.log (N : ℝ)) ^ (A₀ + 4) + 3 ≤ (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) ∧
      2 * (Real.log (N : ℝ)) ^ (A₀ + 4) ≤ (N : ℝ) ∧
      Real.log (4 * (N : ℝ)) + 1 ≤ 2 * Real.log (N : ℝ) ∧
      Real.log (2 * (N : ℝ) ^ 2) ≤ 3 * Real.log (N : ℝ) ∧
      Real.log (2 * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4))) + 1 ≤ Real.log (N : ℝ) ∧
      (4 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) ∧
      (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) ∧
      640 * (Real.log (N : ℝ)) ^ (-3 : ℝ) ≤ 1 / 2 ∧
      288 * C_gram * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ 1 := by
    have h1 := Filter.eventually_ge_atTop (3 : ℕ)
    have h2 := hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    have hpow_le_N : ∀ (B c : ℝ), ∀ᶠ N : ℕ in atTop, c * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) := by
      intro B c
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        eventually_log_rpow_mul_rpow_neg_le zero_lt_one B c] with N hN h
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [Real.rpow_neg hN_pos.le, Real.rpow_one] at h
      exact ((mul_inv_le_iff₀ hN_pos).mp h).trans (by linarith)
    have h3 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ A₀ ≤ (N : ℝ) := by
      filter_upwards [hpow_le_N A₀ 1] with N h; simpa only [one_mul] using h
    have h4 := hpow_le_N A₀ (q₁ : ℝ)
    have h5 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ δ₁ :=
      ((tendsto_rpow_atTop hδ₁_pos).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop 2)
    have h6 : ∀ᶠ N : ℕ in atTop, 4 * (Real.log (N : ℝ)) ^ (A₀ + 4) + 3 ≤ (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (6 : ℕ), hpow_le_N (A₀ + 4) 8] with N hN h
      have hN6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h7 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (10 : ℕ) ≤ (N : ℝ) := by
      filter_upwards [hpow_le_N 10 1] with N h
      rw [one_mul, ← Nat.cast_ofNat (n := 10), Real.rpow_natCast] at h
      exact h
    have h8 : ∀ᶠ N : ℕ in atTop, Real.log (4 * (N : ℝ)) + 1 ≤ 2 * Real.log (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        hlog_top.eventually (Filter.eventually_ge_atTop (Real.log 4 + 1))] with N hN hL
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [Real.log_mul (ne_zero_ofNat 4) hN_pos.ne']; linarith
    have h9 : ∀ᶠ N : ℕ in atTop, Real.log (2 * (N : ℝ) ^ 2) ≤ 3 * Real.log (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
        hlog_top.eventually (Filter.eventually_ge_atTop (Real.log 2))] with N hN hL
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [Real.log_mul (ne_zero_ofNat 2) (pow_pos hN_pos 2).ne', Real.log_pow]; push_cast; linarith
    have h10 : ∀ᶠ N : ℕ in atTop,
        Real.log (2 * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4))) + 1 ≤ Real.log (N : ℝ) := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
        eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one zero_lt_one (A₀ + 4) (4 * Real.exp 1)]
        with N hL h
      have hL_pos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.rpow_one, neg_mul, one_mul, Real.exp_neg] at h
      have hle : 4 * Real.exp 1 * (Real.log (N : ℝ)) ^ (A₀ + 4) ≤ Real.exp (Real.log (N : ℝ)) := by
        simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos (Real.log (N : ℝ)))).mp h
      have hpos_lhs : 0 < 2 * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4)) :=
        mul_pos (pos_ofNat 2) (mul_pos (pos_ofNat 2) (Real.rpow_pos_of_pos (by linarith) _))
      have hlog_lhs := Real.log_le_log
        (mul_pos (mul_pos (pos_ofNat 4) (Real.exp_pos 1)) (Real.rpow_pos_of_pos (by linarith) _)) hle
      rw [Real.log_exp] at hlog_lhs
      have hsplit : Real.log (4 * Real.exp 1 * (Real.log (N : ℝ)) ^ (A₀ + 4)) =
          Real.log (2 * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4))) + 1 := by
        rw [show 4 * Real.exp 1 * (Real.log (N : ℝ)) ^ (A₀ + 4) =
            (2 * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4))) * Real.exp 1 by ring,
          Real.log_mul hpos_lhs.ne' (Real.exp_pos 1).ne', Real.log_exp]
      linarith
    have h11 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) :=
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ_pos).comp hlog_top)).eventually
        (Filter.eventually_ge_atTop 4)
    have h12 : ∀ᶠ N : ℕ in atTop,
        (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
        eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one hζ_pos A₀ (2 * (q₁ : ℝ))] with N hL h
      have hL1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀ := Real.one_le_rpow (by linarith) hA₀_pos.le
      have hq1_le : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
      have hmul : (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ + 1 ≤ 2 * (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ := by
        nlinarith
      rw [neg_mul, one_mul, Real.exp_neg] at h
      have hle : 2 * (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀ ≤ Real.exp ((Real.log (N : ℝ)) ^ ζ) := by
        simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos _)).mp h
      linarith
    have h13 : ∀ᶠ N : ℕ in atTop, 640 * (Real.log (N : ℝ)) ^ (-3 : ℝ) ≤ 1 / 2 := by
      have ht : Tendsto (fun N : ℕ => 640 * (Real.log (N : ℝ)) ^ (-(3 : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop (pos_ofNat 3)).comp hlog_top).const_mul 640
      filter_upwards [ht.eventually (Iio_mem_nhds pos_half)] with N hN; exact hN.le
    have h14 : ∀ᶠ N : ℕ in atTop, 288 * C_gram * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ 1 := by
      have ht : Tendsto (fun N : ℕ => 288 * C_gram * (Real.log (N : ℝ)) ^ (-(2 : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop (pos_ofNat 2)).comp hlog_top).const_mul (288 * C_gram)
      filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with N hN; exact hN.le
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] with
      N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    refine ⟨h1, h2, h3, h4, h5, h6, h7,
      by linarith [h6, Real.rpow_nonneg (show (0 : ℝ) ≤ Real.log (N : ℝ) by linarith) (A₀ + 4)],
      h8, h9, h10, h11, h12, h13, h14⟩
  have hev_gram : ∀ᶠ N : ℕ in atTop,
      C_div * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4)) ^ 2 * (N : ℝ) ^ (-(δ₁ / 2)) ≤ 1 ∧
      (3200 : ℝ) * (11 * (Real.log (N : ℝ)) ^ 2) *
        Real.exp ((3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) *
          Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s))) ≤
        (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) ∧
      (3 : ℝ) ^ ε * (N : ℝ) ^ (-(9 / 16 : ℝ) * δ₁ * (1 - σ₁)) ≤ 1 := by
    have hdiv_term : ∀ᶠ N : ℕ in atTop,
        C_div * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4)) ^ 2 * (N : ℝ) ^ (-(δ₁ / 2)) ≤ 1 := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
        eventually_log_rpow_mul_rpow_neg_le (half_pos hδ₁_pos)
          (2 * (A₀ + 4)) (4 * C_div)] with N hL h
      have hL_pos : 0 < Real.log (N : ℝ) := by linarith
      have hpow : ((Real.log (N : ℝ)) ^ (A₀ + 4)) ^ 2 = (Real.log (N : ℝ)) ^ (2 * (A₀ + 4)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      have heq : C_div * (2 * (Real.log (N : ℝ)) ^ (A₀ + 4)) ^ 2 * (N : ℝ) ^ (-(δ₁ / 2)) =
          4 * C_div * (Real.log (N : ℝ)) ^ (2 * (A₀ + 4)) * (N : ℝ) ^ (-(δ₁ / 2)) := by
        rw [mul_pow, hpow]; ring
      rw [heq]; exact h
    have hE_term : ∀ᶠ N : ℕ in atTop,
        (3200 : ℝ) * (11 * (Real.log (N : ℝ)) ^ 2) *
          Real.exp ((3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) *
            Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s))) ≤
          (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) := by
      set γ : ℝ := δ₁ * (1 - σ₁) / 4
      have hγ_pos : 0 < γ := div_pos (mul_pos hδ₁_pos (by linarith)) (pos_ofNat 4)
      have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (α / 2)) :=
        isLittleO_log_rpow_atTop (half_pos hα_pos)
      have hlog_le : ∀ᶠ N : ℕ in atTop,
          Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s)) ≤
            (Real.log (N : ℝ)) ^ (α / 2) := by
        have hK : ∀ᶠ x : ℝ in atTop,
            Real.log 10 + (1 - α + 2 * H_s) * Real.log x ≤ x ^ (α / 2) := by
          have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (α / 2)) atTop (𝓝 0) :=
            hlo.tendsto_div_nhds_zero
          have h2 : Tendsto (fun x : ℝ => Real.log 10 / x ^ (α / 2)) atTop (𝓝 0) := by
            refine (((tendsto_rpow_neg_atTop (half_pos hα_pos)).const_mul (Real.log 10)).congr' ?_).trans
              (by rw [mul_zero])
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
            rw [Real.rpow_neg hx.le, ← div_eq_mul_inv]
          have h3 : Tendsto (fun x : ℝ => (Real.log 10 + (1 - α + 2 * H_s) * Real.log x) / x ^ (α / 2))
              atTop (𝓝 0) := by
            simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h2.add (h1.const_mul (1 - α + 2 * H_s))
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
            h3.eventually (Iio_mem_nhds zero_lt_one)] with x hx hlt
          exact ((div_lt_one (Real.rpow_pos_of_pos (by linarith) _)).mp hlt).le
        filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
          hlog_top.eventually hK] with N hL hbound
        have hL_pos : 0 < Real.log (N : ℝ) := by linarith
        rw [Real.log_mul (ne_zero_ofNat 10) (Real.rpow_pos_of_pos hL_pos _).ne', Real.log_rpow hL_pos]
        exact hbound
      have hexp_half : ∀ᶠ N : ℕ in atTop,
          (3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) * (Real.log (N : ℝ)) ^ (α / 2) ≤
            (γ / 2) * Real.log (N : ℝ) := by
        have hdec : Tendsto (fun x : ℝ => (5 : ℝ) * x ^ (-(α / 2))) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_rpow_neg_atTop (half_pos hα_pos)).const_mul 5
        filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
          hlog_top.eventually (hdec.eventually (Iio_mem_nhds (half_pos hγ_pos)))] with N hL hlt
        have hL_pos : 0 < Real.log (N : ℝ) := by linarith
        have h1mα : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 - α) := Real.one_le_rpow hL (by linarith)
        have hsum_le : 3 * (Real.log (N : ℝ)) ^ (1 - α) + 2 ≤ 5 * (Real.log (N : ℝ)) ^ (1 - α) := by linarith
        have hmul_eq : (Real.log (N : ℝ)) ^ (1 - α) * (Real.log (N : ℝ)) ^ (α / 2) =
            (Real.log (N : ℝ)) ^ (-(α / 2)) * Real.log (N : ℝ) := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add_one hL_pos.ne']; congr 1; ring
        calc (3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) * (Real.log (N : ℝ)) ^ (α / 2)
            ≤ (5 * (Real.log (N : ℝ)) ^ (1 - α)) * (Real.log (N : ℝ)) ^ (α / 2) :=
              mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hL_pos.le _)
          _ = (5 * (Real.log (N : ℝ)) ^ (-(α / 2))) * Real.log (N : ℝ) := by
              rw [mul_assoc, hmul_eq]; ring
          _ ≤ (γ / 2) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hlt.le hL_pos.le
      have hpoly_half : ∀ᶠ N : ℕ in atTop,
          (3200 : ℝ) * (11 * (Real.log (N : ℝ)) ^ 2) ≤ (N : ℝ) ^ (γ / 2) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
          eventually_log_rpow_mul_rpow_neg_le (half_pos hγ_pos) 2 35200] with N hN h
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [Real.rpow_neg hN_pos.le, Real.rpow_two] at h
        have h' := (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mp h
        linarith
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hlog_le, hexp_half, hpoly_half] with
        N hN h1 h2 h3
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      have hexp_le : Real.exp ((3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) *
          Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s))) ≤ (N : ℝ) ^ (γ / 2) := by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) (γ / 2)]
        apply Real.exp_le_exp.mpr
        calc (3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) *
              Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s))
            ≤ (3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) * (Real.log (N : ℝ)) ^ (α / 2) :=
              mul_le_mul_of_nonneg_left h1
                (add_nonneg (mul_nonneg (nn_ofNat 3) (Real.rpow_nonneg (by linarith) _)) (nn_ofNat 2))
          _ ≤ (γ / 2) * Real.log (N : ℝ) := h2
      calc (3200 : ℝ) * (11 * (Real.log (N : ℝ)) ^ 2) *
            Real.exp ((3 * (Real.log (N : ℝ)) ^ (1 - α) + 2) *
              Real.log (10 * (Real.log (N : ℝ)) ^ (1 - α + 2 * H_s)))
          ≤ (N : ℝ) ^ (γ / 2) * (N : ℝ) ^ (γ / 2) :=
            mul_le_mul h3 hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ γ := by rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hthird : ∀ᶠ N : ℕ in atTop,
        (3 : ℝ) ^ ε * (N : ℝ) ^ (-(9 / 16 : ℝ) * δ₁ * (1 - σ₁)) ≤ 1 := by
      filter_upwards [eventually_log_rpow_mul_rpow_neg_le
        (mul_pos (mul_pos pos_nine_sixteenths hδ₁_pos) h1mσ₁_pos) 0 ((3 : ℝ) ^ ε)] with N h
      simpa only [Real.rpow_zero, mul_one, neg_mul] using h
    filter_upwards [hdiv_term, hE_term, hthird] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hev_M : ∀ᶠ N : ℕ in atTop,
      C_M * (4 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ ζ)) +
        8 * (Real.log (N : ℝ)) ^ 3 * Real.exp (-(δ₁ / 4) * (Real.log (N : ℝ)) ^ (1 - ζ)) +
        2 * (3 : ℝ) ^ ε * Real.log (N : ℝ) * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2))) ≤
      (Real.log (N : ℝ)) ^ (-K_M) := by
    have ht1 := eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one hζ_pos (1 + K_M) (3 * C_M * 4)
    have ht2 := eventually_log_rpow_mul_exp_neg_rpow_le
      (div_pos hδ₁_pos (pos_ofNat 4)) (by linarith : 0 < 1 - ζ) (3 + K_M) (3 * C_M * 8)
    have ht3 := eventually_log_rpow_mul_rpow_neg_le
      (half_pos (mul_pos hδ₁_pos h1mσ₁_pos)) (1 + K_M) (3 * C_M * (2 * (3 : ℝ) ^ ε))
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)), ht1, ht2, ht3] with
      N hL h1 h2 h3
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hLK_pos : 0 < (Real.log (N : ℝ)) ^ K_M := Real.rpow_pos_of_pos hL_pos K_M
    rw [Real.rpow_neg hL_pos.le K_M, ← one_div, le_div_iff₀ hLK_pos]
    have hp1 : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ K_M = (Real.log (N : ℝ)) ^ (1 + K_M) := by
      rw [Real.rpow_add hL_pos, Real.rpow_one]
    have hp3 : (Real.log (N : ℝ)) ^ 3 * (Real.log (N : ℝ)) ^ K_M = (Real.log (N : ℝ)) ^ (3 + K_M) := by
      rw [Real.rpow_add hL_pos, (rpow_threeR (Real.log (N : ℝ))).symm]
    have h1' : C_M * (4 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ ζ))) *
        (Real.log (N : ℝ)) ^ K_M ≤ 1 / 3 := by
      have : C_M * (4 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ ζ))) *
          (Real.log (N : ℝ)) ^ K_M =
          (1 / 3) * ((3 * C_M * 4) * (Real.log (N : ℝ)) ^ (1 + K_M) *
            Real.exp (-1 * (Real.log (N : ℝ)) ^ ζ)) := by rw [← hp1, neg_mul, one_mul]; ring
      rw [this]; linarith
    have h2' : C_M * (8 * (Real.log (N : ℝ)) ^ 3 * Real.exp (-(δ₁ / 4) * (Real.log (N : ℝ)) ^ (1 - ζ))) *
        (Real.log (N : ℝ)) ^ K_M ≤ 1 / 3 := by
      have : C_M * (8 * (Real.log (N : ℝ)) ^ 3 * Real.exp (-(δ₁ / 4) * (Real.log (N : ℝ)) ^ (1 - ζ))) *
          (Real.log (N : ℝ)) ^ K_M =
          (1 / 3) * ((3 * C_M * 8) * (Real.log (N : ℝ)) ^ (3 + K_M) *
            Real.exp (-(δ₁ / 4) * (Real.log (N : ℝ)) ^ (1 - ζ))) := by rw [← hp3]; ring
      rw [this]; linarith
    have h3' : C_M * (2 * (3 : ℝ) ^ ε * Real.log (N : ℝ) * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2))) *
        (Real.log (N : ℝ)) ^ K_M ≤ 1 / 3 := by
      have : C_M * (2 * (3 : ℝ) ^ ε * Real.log (N : ℝ) * (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2))) *
          (Real.log (N : ℝ)) ^ K_M =
          (1 / 3) * ((3 * C_M * (2 * (3 : ℝ) ^ ε)) * (Real.log (N : ℝ)) ^ (1 + K_M) *
            (N : ℝ) ^ (-(δ₁ * (1 - σ₁) / 2))) := by rw [← hp1]; ring
      rw [this]; linarith
    linarith [h1', h2', h3']
  have hev_all := hev_base.and (hev_gram.and hev_M)
  rw [Filter.eventually_atTop] at hev_all
  exact hev_all

/-- **Combined `J`-Integral Bound (Eq. `(5.1)` of `rev1`)**:
Combines `major_arc_small_values` (Lemma 5.2), `major_arc_large_value_set_card` (Lemma 5.3),
`major_arc_gram_bound` (Lemma 5.4), and `major_arc_M_tilde_bound` (Lemma 5.5) under `QRH σ₀`.
For any fixed `H > 0` and admissible parameters, eventually as `N → ∞`,
`∑ χ, ∫ τ in (-T_int)..T_int, ‖P_tilde χ (τ + u) * M_tilde_twisted χ (τ - v) * N_tilde χ τ‖^2 ≤ (φ(Q) / (M * N₀)) * (log N)^(-H)`. -/
theorem major_arc_J_bound {σ₀ : ℝ} (hQRH : QRH σ₀)
    {α ζ δ₁ A₀ C_β H : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hζ_pos : 0 < ζ) (hζ_lt : ζ < 1)
    (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 4)
    (hA₀_pos : 0 < A₀) (hC_β : 0 ≤ C_β) (hH_pos : 0 < H)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ N_thr : ℕ, 3 ≤ N_thr ∧
      ∀ (N : ℕ), N_thr ≤ N →
        let L : ℝ := Real.log (N : ℝ)
        let z : ℕ := ⌊Real.exp (L ^ ζ)⌋₊
        let T_max : ℝ := 2 * L ^ (A₀ + 4)
        ∀ (Q : ℕ) [NeZero Q], N ≤ Q → (Q : ℝ) ≤ (N : ℝ) * L ^ A₀ →
          (∀ p : ℕ, p.Prime → p ∣ Q → p ∣ N) →
        ∀ (q_ext : ℕ) [NeZero q_ext], (q_ext : ℝ) ≤ (q₁ : ℝ) * L ^ A₀ →
          (ξ_ext : DirichletCharacter ℂ q_ext) →
        ∀ (M M' N₀ N₀' : ℕ),
          (N : ℝ) ^ δ₁ ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
          (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ) → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ →
          M * N₀ ≤ N →
        ∀ (P_scale : ℕ) (P_set : Finset ℕ),
          2 ≤ P_scale → Real.exp (L ^ α) ≤ 2 * (P_scale : ℝ) → P_scale ≤ N →
          (∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale) →
        ∀ (θ_char : ℕ → ℂ), (∀ p, ‖θ_char p‖ ≤ 1) →
        ∀ (β_seq : ℕ → ℂ), (∀ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ≤ L ^ C_β) →
        ∀ (T_int u v : ℝ), 0 ≤ T_int → T_int ≤ T_max → |u| ≤ T_max → |v| ≤ L ^ 10 →
          ∑ χ : DirichletCharacter ℂ Q,
            ∫ τ in (-T_int)..T_int,
              ‖P_tilde P_scale P_set θ_char χ (τ + u) *
                M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
                N_tilde N₀ N₀' β_seq χ τ‖ ^ 2 ≤
            ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have hσ₁_lt : σ₁ < 1 := by dsimp only [σ₁]; linarith [hQRH.2.1]
  have h1mσ₁_pos : 0 < 1 - σ₁ := by linarith
  set ε : ℝ := δ₁ * (1 - σ₁) / 16
  have hε_pos : 0 < ε := div_pos (mul_pos hδ₁_pos h1mσ₁_pos) (pos_ofNat 16)
  obtain ⟨C_gram, hC_gram_pos, hC_gram⟩ := major_arc_gram_bound hQRH hε_pos
  obtain ⟨C_M, hC_M_pos, hC_M⟩ := major_arc_M_tilde_bound hQRH hε_pos
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := divisors_card_le_C_mul_rpow (div_pos hδ₁_pos (pos_ofNat 4))
  set H_s : ℝ := (H + A₀ + 2 * C_β + 10) / 2
  have hH_s_pos : 0 < H_s := by dsimp only [H_s]; linarith
  set K_M : ℝ := (H + 2 * C_β + 5) / 2
  obtain ⟨N₀_thr, hN₀_thr⟩ := major_arc_J_bound_thresholds (ε := ε) (C_gram := C_gram) (C_M := C_M)
    (C_div := C_div) (H_s := H_s) (K_M := K_M) hα_pos hα_lt hζ_pos hζ_lt hδ₁_pos hA₀_pos hσ₁_lt hq₁
  refine ⟨max N₀_thr 3, le_max_right _ _, fun N hN => ?_⟩
  have hN_ge : N₀_thr ≤ N := (le_max_left _ _).trans hN
  obtain ⟨⟨hN3, hL2, hLA_le_N, hq1LA_le_N, hNδ_ge2, h4T_le_N, hL10_le_N, hTmax_le_N,
    hlog4N, hlog2N2, hlog2T, hexpζ_ge4, hq1_le_expζ, hsmall_const, hlarge_const⟩,
    ⟨hdiv_le1, hE_le_Nγ, hthird_le1⟩, hBM_le⟩ := hN₀_thr N hN_ge
  intro L z T_max Q _ hNQ hQ_le hQ_rad q_ext _ hq_ext_le ξ_ext M M' N₀ N₀'
    hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le P_scale P_set
    hP_scale2 hP_scale_lo hP_scale_hi hP_set θ_char hθ β_seq hβ T_int u v
    hT_nn hT_le hu hv
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := hNδ_ge2.trans hM_lo
    exact_mod_cast this
  have hN₀2 : 2 ≤ N₀ := by
    have : (2 : ℝ) ≤ (N₀ : ℝ) := hNδ_ge2.trans hN₀_lo
    exact_mod_cast this
  -- Handle the degenerate case `N₀ = N₀'` (where `N_tilde = 0`).
  by_cases hN₀_eq : N₀ = N₀'
  · subst hN₀_eq
    have hzero : ∀ χ : DirichletCharacter ℂ Q, ∀ τ : ℝ, N_tilde N₀ N₀ β_seq χ τ = 0 := by
      intro χ τ; unfold N_tilde; rw [Finset.Ioc_self, Finset.sum_empty, mul_zero]
    simp_rw [hzero, mul_zero, norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero,
      Finset.sum_const_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hL_pos.le _)
  have hN₀_lt : N₀ < N₀' := lt_of_le_of_ne hN₀N₀' hN₀_eq
  -- Set small-value threshold `δ_s = L ^ (-H_s)` and split the integral into small and large values.
  set δ_s : ℝ := L ^ (-H_s)
  have hδ_pos : 0 < δ_s := Real.rpow_pos_of_pos hL_pos _
  have hT_neg_le : -T_int ≤ T_int := by linarith
  let full : DirichletCharacter ℂ Q → ℝ → ℝ := fun χ τ =>
    ‖P_tilde P_scale P_set θ_char χ (τ + u) *
      M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
      N_tilde N₀ N₀' β_seq χ τ‖ ^ 2
  let f_small : DirichletCharacter ℂ Q → ℝ → ℝ := fun χ τ =>
    if ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ ≤ δ_s then full χ τ else 0
  let f_large : DirichletCharacter ℂ Q → ℝ → ℝ := fun χ τ =>
    if δ_s < ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ then full χ τ else 0
  have hP_cont : ∀ χ : DirichletCharacter ℂ Q, Continuous (P_tilde P_scale P_set θ_char χ) :=
    fun χ => continuous_P_tilde P_scale P_set θ_char (fun p hp => (hP_set p hp).1.one_le) χ
  have hfull_cont : ∀ χ : DirichletCharacter ℂ Q, Continuous (full χ) := fun χ => by
    dsimp only [full]
    exact ((((hP_cont χ).comp (continuous_id.add continuous_const)).mul
      ((continuous_M_tilde_twisted M M' z N ξ_ext χ).comp (continuous_id.sub continuous_const))).mul
      (continuous_N_tilde N₀ N₀' β_seq χ)).norm.pow 2
  have hsplit_int :
      ∑ χ : DirichletCharacter ℂ Q, ∫ τ in (-T_int)..T_int, full χ τ =
        (∑ χ : DirichletCharacter ℂ Q, ∫ τ in (-T_int)..T_int, f_small χ τ) +
        (∑ χ : DirichletCharacter ℂ Q, ∫ τ in (-T_int)..T_int, f_large χ τ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hpt : ∀ τ : ℝ, full χ τ = f_small χ τ + f_large χ τ := by
      intro τ
      dsimp only [f_small, f_large]
      split_ifs with h1 h2 h3
      · exact absurd h2 (not_lt.mpr h1)
      · rw [add_zero]
      · rw [zero_add]
      · exact absurd (not_le.mp h1) h3
    have hP_shift_meas : Measurable (fun τ : ℝ => P_tilde P_scale P_set θ_char χ (τ + u)) :=
      ((hP_cont χ).comp (continuous_id.add continuous_const)).measurable
    have hfs_int : IntervalIntegrable (f_small χ) volume (-T_int) T_int := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_neg_le]
      refine ((hfull_cont χ).integrableOn_Ioc).mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
      · exact (Measurable.ite (measurableSet_le hP_shift_meas.norm measurable_const)
          (hfull_cont χ).measurable measurable_const).aestronglyMeasurable
      · dsimp only [f_small]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        · rw [norm_zero]; exact sq_nonneg _
    have hfl_int : IntervalIntegrable (f_large χ) volume (-T_int) T_int := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_neg_le]
      refine ((hfull_cont χ).integrableOn_Ioc).mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
      · exact (Measurable.ite (measurableSet_lt measurable_const hP_shift_meas.norm)
          (hfull_cont χ).measurable measurable_const).aestronglyMeasurable
      · dsimp only [f_large]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        · rw [norm_zero]; exact sq_nonneg _
    simp_rw [hpt]
    exact intervalIntegral.integral_add hfs_int hfl_int
  -- Step 1: Small-value contribution via `major_arc_small_values` (Lemma 5.2).
  have hsmall_bound :
      ∑ χ : DirichletCharacter ℂ Q, ∫ τ in (-T_int)..T_int, f_small χ τ ≤
        (1 / 2) * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) := by
    obtain ⟨c_seq, hc_bdd, hc_eq⟩ := M_tilde_twisted_mul_N_tilde_eq_MN
      (by omega : 1 ≤ M) hM'2M (by omega : 1 ≤ N₀) hN₀'2N₀ ξ_ext v
      (Real.rpow_nonneg hL_pos.le C_β) β_seq hβ
    have hrewrite : ∀ χ : DirichletCharacter ℂ Q, ∀ τ : ℝ,
        f_small χ τ = if ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ ≤ δ_s then
          ‖P_tilde P_scale P_set θ_char χ (τ + u) * MN (M * N₀) c_seq χ τ‖ ^ 2 else 0 := by
      intro χ τ
      dsimp only [f_small, full]
      rw [mul_assoc, hc_eq χ τ]
    simp_rw [hrewrite]
    have hX1 : 1 ≤ M * N₀ := Nat.mul_pos (by omega) (by omega)
    have hXQ : M * N₀ ≤ Q := hMN_le.trans hNQ
    have h52 := major_arc_small_values (Q := Q) (X := M * N₀) hX1 hXQ hT_nn δ_s (L ^ C_β) u
      c_seq hc_bdd (P_tilde P_scale P_set θ_char) (fun χ => (hP_cont χ).measurable)
    have hlog4X : 1 + Real.log ((4 * (M * N₀) : ℕ) : ℝ) ≤ 2 * L := by
      have h4X_le : ((4 * (M * N₀) : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_left 4 hMN_le)
      have h1 : Real.log ((4 * (M * N₀) : ℕ) : ℝ) ≤ Real.log (4 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < 4 * (M * N₀) by omega)) h4X_le
      linarith [hlog4N]
    have hlog4X_nn : 0 ≤ 1 + Real.log ((4 * (M * N₀) : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((4 * (M * N₀) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4 * (M * N₀) by omega)
      linarith [Real.log_nonneg this]
    have hpow_comb : L ^ (A₀ + 4) * δ_s ^ 2 * (L ^ C_β) ^ 2 * (2 * L) ^ 3 =
        8 * L ^ (-3 : ℝ) * L ^ (-H) := by
      have hδ2 : δ_s ^ 2 = L ^ (-2 * H_s) := by
        dsimp only [δ_s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      have hC2 : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      have h2L3 : (2 * L) ^ 3 = 8 * L ^ (3 : ℝ) := by
        rw [mul_pow, two_pow_threeR,
          rpow_threeR L]
      rw [hδ2, hC2, h2L3]
      calc L ^ (A₀ + 4) * L ^ (-2 * H_s) * L ^ (2 * C_β) * (8 * L ^ (3 : ℝ))
          = 8 * (L ^ (A₀ + 4) * L ^ (-2 * H_s) * L ^ (2 * C_β) * L ^ (3 : ℝ)) := by ring
        _ = 8 * L ^ (A₀ + 4 + (-2 * H_s) + 2 * C_β + 3) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        _ = 8 * L ^ ((-3 : ℝ) + (-H)) := by congr 2; dsimp only [H_s]; ring
        _ = 8 * (L ^ (-3 : ℝ) * L ^ (-H)) := by rw [Real.rpow_add hL_pos]
        _ = 8 * L ^ (-3 : ℝ) * L ^ (-H) := by ring
    have hφX_nn : 0 ≤ (Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc ∑ χ : DirichletCharacter ℂ Q,
            ∫ τ in (-T_int)..T_int,
              (if ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ ≤ δ_s then
                ‖P_tilde P_scale P_set θ_char χ (τ + u) * MN (M * N₀) c_seq χ τ‖ ^ 2
              else 0)
        ≤ 40 * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * T_int * δ_s ^ 2 * (L ^ C_β) ^ 2 *
            (1 + Real.log ((4 * (M * N₀) : ℕ) : ℝ)) ^ 3 := h52
      _ ≤ 40 * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * T_max * δ_s ^ 2 * (L ^ C_β) ^ 2 *
            (2 * L) ^ 3 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT_le (mul_nonneg (nn_ofNat 40) hφX_nn)) (sq_nonneg _)) (sq_nonneg _))
            (pow_le_pow_left₀ hlog4X_nn hlog4X 3) (pow_nonneg hlog4X_nn 3)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 40) hφX_nn) (hT_nn.trans hT_le))
              (sq_nonneg _)) (sq_nonneg _))
      _ = 80 * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) *
            (L ^ (A₀ + 4) * δ_s ^ 2 * (L ^ C_β) ^ 2 * (2 * L) ^ 3) := by dsimp only [T_max]; ring
      _ = (640 * L ^ (-3 : ℝ)) * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) := by
            rw [hpow_comb]; ring
      _ ≤ (1 / 2) * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall_const hφX_nn)
            (Real.rpow_nonneg hL_pos.le _)
  -- Step 2: Uniform bound `‖M_tilde_twisted χ (τ - v)‖ ≤ L ^ (-K_M)` via Lemma 5.5.
  have hQ_le_N2 : (Q : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc (Q : ℝ) ≤ (N : ℝ) * L ^ A₀ := hQ_le
      _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hLA_le_N hN_pos.le
      _ = (N : ℝ) ^ 2 := (sq _).symm
  have hM_unif : ∀ (χ : DirichletCharacter ℂ Q), ∀ τ ∈ Set.Icc (-T_int) T_int,
      ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v)‖ ≤ L ^ (-K_M) := fun χ τ hτ =>
    major_arc_J_bound_M_unif hζ_lt hδ₁_pos hσ₁_lt rfl hC_M_pos hC_M hN3 rfl hL2
      hQ_le_N2 hQ_rad (hq_ext_le.trans hq1LA_le_N) (by linarith [hq_ext_le, hq1_le_expζ])
      hexpζ_ge4 hM2 hN₀2 hM_lo hMM' hM'2M hMN_le rfl h4T_le_N hL10_le_N hT_le hv hBM_le ξ_ext χ hτ
  -- Step 3: Large-value contribution via Lemmas 5.3 and 5.4.
  have hlarge_bound :
      ∑ χ : DirichletCharacter ℂ Q, ∫ τ in (-T_int)..T_int, f_large χ τ ≤
        (1 / 2) * ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H) := by
    obtain ⟨τ_pt, hτ_pt_mem, hdisc⟩ := major_arc_J_bound_large_disc
      (by omega : 1 ≤ P_scale) hP_set hθ ξ_ext β_seq hT_nn (Real.rpow_nonneg hL_pos.le _) hM_unif
    set J_lo : ℤ := ⌊-T_int⌋
    set J_hi : ℤ := ⌈T_int⌉
    set E : Finset (DirichletCharacter ℂ Q × ℤ) :=
      (Finset.univ ×ˢ Finset.Ico J_lo J_hi).filter fun p =>
        ∃ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_int) T_int,
          δ_s < ‖P_tilde P_scale P_set θ_char p.1 (τ + u)‖
    have hE_card_le : (E.card : ℝ) ≤ (N : ℝ) ^ (δ₁ * (1 - σ₁) / 4) :=
      (major_arc_J_bound_large_card hP_scale2 hP_scale_hi hP_set hθ hα_pos hα_lt hH_s_pos
        rfl hL2 hN_pos hQ_le_N2 h4T_le_N hlog4N hP_scale_lo rfl hT_le hu).trans hE_le_Nγ
    -- Step 3c: Apply Lemma 5.4 (`major_arc_gram_bound`) to `E` and combine with Step 3a & Step 3b.
    have hTmax_ge1 : 1 ≤ T_max := by
      dsimp only [T_max]
      have : (1 : ℝ) ≤ L ^ (A₀ + 4) := Real.one_le_rpow (by linarith) (by linarith)
      linarith
    have hτ_in_Tmax : ∀ p ∈ E, τ_pt p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T_max) T_max := by
      intro p hp
      have hm := hτ_pt_mem p hp
      exact ⟨hm.1, ⟨by linarith [hm.2.1, hT_le], hm.2.2.trans hT_le⟩⟩
    have h54 := hC_gram Q N₀ N₀' (by omega) hN₀_lt hN₀'2N₀ hTmax_ge1
      (Real.rpow_nonneg hL_pos.le C_β) β_seq hβ E τ_pt hτ_in_Tmax
    exact major_arc_J_bound_large_combine rfl hL2 rfl hA₀_pos hC_β rfl hδ₁_pos hσ₁_lt rfl
      hC_gram_pos hC_div_pos hC_div hN3 hNQ hQ_le_N2 hM2 hN₀2 hN₀_lo hMN_le h4T_le_N
      hlog2N2 hlog2T hlarge_const hdiv_le1 hthird_le1 hdisc hE_card_le h54
  -- Combine Step 1 and Step 3!
  rw [hsplit_int]
  linarith [hsmall_bound, hlarge_bound]

end MajorArcJBound

/-! ## Section 5: Active Harmonic Weight `V_active`, 1D Fourier & Uniform 1D Mellin Inversion -/

section HarmonicAndMellin

/-- Harmonic prime sum over the `i`-th window `P_i(N)`. -/
noncomputable def V_window {k : ℕ} (cfg : WindowConfig k) (N : ℕ) (i : Fin k) : ℝ :=
  ∑ p ∈ cfg.primeWindow N i, (1 : ℝ) / (p : ℝ)

/-- Active window harmonic product `V_A(N) = ∏_{i} ∑_{p ∈ P_i(N)} 1 / p`. -/
noncomputable def V_active {k : ℕ} (cfg : WindowConfig k) (N : ℕ) : ℝ :=
  ∏ i : Fin k, V_window cfg N i

lemma V_window_nonneg {k : ℕ} (cfg : WindowConfig k) (N : ℕ) (i : Fin k) :
    0 ≤ V_window cfg N i :=
  Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)

lemma V_active_nonneg {k : ℕ} (cfg : WindowConfig k) (N : ℕ) :
    0 ≤ V_active cfg N :=
  Finset.prod_nonneg fun i _ => V_window_nonneg cfg N i

/-- Lower bound on `cfg.lam N i` in terms of `(log N) ^ (cfg.α i)` when `1 ≤ log N`. -/
lemma WindowConfig.lam_ge_log_rpow {k : ℕ} (cfg : WindowConfig k) {N : ℕ}
    (hL : 1 ≤ Real.log (N : ℝ)) (i : Fin k) :
    (Real.log (N : ℝ)) ^ (cfg.α i) ≤ cfg.lam N i := by
  unfold WindowConfig.lam
  split_ifs with hA
  · exact le_rfl
  · have hr1 : 1 ≤ cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
    have hpow1 : 1 ≤ cfg.r_sep ^ (i : ℕ) := one_le_pow₀ hr1
    have hrpow_nn : 0 ≤ (Real.log (N : ℝ)) ^ (cfg.α i) := Real.rpow_nonneg (by linarith) _
    calc (Real.log (N : ℝ)) ^ (cfg.α i) = 1 * (Real.log (N : ℝ)) ^ (cfg.α i) := (one_mul _).symm
      _ ≤ cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ (cfg.α i) :=
          mul_le_mul_of_nonneg_right hpow1 hrpow_nn

/-- Under `QRH σ₀`, each window harmonic sum `V_window cfg N i` converges to `log (cfg.c i)`. -/
lemma tendsto_V_window {σ₀ : ℝ} (hQRH : QRH σ₀) {k : ℕ} (cfg : WindowConfig k) (i : Fin k) :
    Tendsto (fun N : ℕ => V_window cfg N i) atTop (𝓝 (Real.log (cfg.c i))) := by
  set σ₁ : ℝ := (1 + σ₀) / 2
  have h1mσ₁ : 0 < 1 - σ₁ := by dsimp only [σ₁]; linarith [hQRH.2.1]
  obtain ⟨C, hC_pos, hC⟩ := qrh_harmonic_prime_window hQRH
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlam_top : Tendsto (fun N : ℕ => cfg.lam N i) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop (cfg.hα_pos i)).comp hlog_top)
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hL
    exact cfg.lam_ge_log_rpow hL i
  have hA_top : Tendsto (fun N : ℕ => Real.exp (cfg.lam N i)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlam_top
  -- Show the error bound tends to `0`.
  have herr_qrh : Tendsto (fun A : ℝ => C * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2 + 1 / A))
      atTop (𝓝 0) := by
    have hlog_o : (fun A : ℝ => Real.log A) =o[atTop] (fun A : ℝ => A ^ ((1 - σ₁) / 4)) :=
      isLittleO_log_rpow_atTop (div_pos h1mσ₁ (pos_ofNat 4))
    have h1 : Tendsto (fun A : ℝ => 4 * A ^ (-((1 - σ₁) / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (half_pos h1mσ₁)).const_mul 4
    have h2 : Tendsto (fun A : ℝ => (1 : ℝ) / A) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hterm1 : Tendsto (fun A : ℝ => A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with A hA
        exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
          hlog_o.tendsto_div_nhds_zero.eventually (Iio_mem_nhds zero_lt_one)] with A hA hlt
        have hA_pos : 0 < A := by linarith
        have hApow_pos : 0 < A ^ ((1 - σ₁) / 4) := Real.rpow_pos_of_pos hA_pos _
        have hlogA_le : Real.log A ≤ A ^ ((1 - σ₁) / 4) := ((div_lt_one hApow_pos).mp hlt).le
        have hlog2A_le : Real.log (2 * A) ≤ 2 * A ^ ((1 - σ₁) / 4) := by
          have h2A : 2 * A ≤ A ^ 2 := by nlinarith
          have h1' := Real.log_le_log (mul_pos (pos_ofNat 2) hA_pos) h2A
          rw [Real.log_pow] at h1'
          push_cast at h1'
          linarith
        have hlog2A_nn : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
        have hsq : (Real.log (2 * A)) ^ 2 ≤ 4 * A ^ ((1 - σ₁) / 2) := by
          calc (Real.log (2 * A)) ^ 2 ≤ (2 * A ^ ((1 - σ₁) / 4)) ^ 2 :=
                pow_le_pow_left₀ hlog2A_nn hlog2A_le 2
            _ = 4 * (A ^ ((1 - σ₁) / 4)) ^ (2 : ℕ) := by ring
            _ = 4 * A ^ ((1 - σ₁) / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; congr 2; push_cast; ring
        calc A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2
            ≤ A ^ (σ₁ - 1) * (4 * A ^ ((1 - σ₁) / 2)) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hA_pos.le _)
          _ = 4 * (A ^ (σ₁ - 1) * A ^ ((1 - σ₁) / 2)) := by ring
          _ = 4 * A ^ (-((1 - σ₁) / 2)) := by
              rw [← Real.rpow_add hA_pos]; congr 2; ring
    simpa only [add_zero, mul_zero] using (hterm1.add h2).const_mul C
  have herr_bad : Tendsto (fun N : ℕ => 2 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))))
      atTop (𝓝 0) := by
    have hu_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (cfg.α i)) atTop atTop :=
      (tendsto_rpow_atTop (cfg.hα_pos i)).comp hlog_top
    have hbase : Tendsto (fun u : ℝ => u ^ (1 / cfg.α i) * Real.exp (-1 * u)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / cfg.α i) 1 zero_lt_one
    have hcomp : Tendsto (fun N : ℕ =>
        2 * (((Real.log (N : ℝ)) ^ (cfg.α i)) ^ (1 / cfg.α i) *
          Real.exp (-1 * (Real.log (N : ℝ)) ^ (cfg.α i)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (hbase.comp hu_top).const_mul 2
    refine hcomp.congr' ?_
    filter_upwards [hlog_top.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with N hL
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hpow : ((Real.log (N : ℝ)) ^ (cfg.α i)) ^ (1 / cfg.α i) = Real.log (N : ℝ) := by
      rw [← Real.rpow_mul hL_pos.le, mul_one_div_cancel (cfg.hα_pos i).ne', Real.rpow_one]
    rw [hpow, neg_mul, one_mul, mul_assoc]
  have herr_tot : Tendsto (fun N : ℕ =>
      C * ((Real.exp (cfg.lam N i)) ^ (σ₁ - 1) * (Real.log (2 * Real.exp (cfg.lam N i))) ^ 2 +
        1 / Real.exp (cfg.lam N i)) +
      2 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using (herr_qrh.comp hA_top).add herr_bad
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ herr_tot
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ),
      hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hA_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      hlam_top.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with N hN hL hA2 hlam_pos
  set A : ℝ := Real.exp (cfg.lam N i)
  set B : ℝ := Real.exp (cfg.c i * cfg.lam N i)
  have hAB : A < B := Real.exp_strictMono (by nlinarith [cfg.hc i, hlam_pos])
  have hqrh := hC A B hA2 hAB
  have hlog_ratio : Real.log (Real.log B / Real.log A) = Real.log (cfg.c i) := by
    dsimp only [A, B]
    rw [Real.log_exp, Real.log_exp, mul_div_cancel_right₀ _ hlam_pos.ne']
  rw [hlog_ratio] at hqrh
  -- Express `cfg.primeWindow N i` as the non-dividing subset of `(Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime`.
  have hwin_eq : cfg.primeWindow N i =
      ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime).filter (fun p => ¬ p ∣ N) := by
    ext p
    rw [WindowConfig.mem_primeWindow_iff]
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have h1 : ⌊A⌋₊ < p ↔ A < (p : ℝ) := Nat.floor_lt (Real.exp_pos _).le
    have h2 : p ≤ ⌊B⌋₊ ↔ (p : ℝ) ≤ B := Nat.le_floor_iff (Real.exp_pos _).le
    rw [h1, h2]
    tauto
  set P_all := (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime
  have hsplit_sum :
      (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) =
        V_window cfg N i + ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) := by
    unfold V_window
    rw [hwin_eq, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not P_all (· ∣ N) (fun p => (1 : ℝ) / (p : ℝ))).symm
  have hbad_le : ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) := by
    have hsub : P_all.filter (· ∣ N) ⊆ N.primeFactors := fun p hp => by
      simp only [Finset.mem_filter, P_all] at hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
    have hterm_le : ∀ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) ≤ 1 / A := by
      intro p hp
      simp only [Finset.mem_filter, P_all, Finset.mem_Ioc] at hp
      have hAp : A < (p : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hp.1.1.1
      exact one_div_le_one_div_of_le (Real.exp_pos _) hAp.le
    have hinvA : 1 / A ≤ Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) := by
      dsimp only [A]
      rw [one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (neg_le_neg (cfg.lam_ge_log_rpow hL i))
    calc ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ P_all.filter (· ∣ N), (1 / A) := Finset.sum_le_sum hterm_le
      _ = ((P_all.filter (· ∣ N)).card : ℝ) * (1 / A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N.primeFactors.card : ℝ) * (1 / A) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (div_nonneg zero_le_one (Real.exp_pos _).le)
      _ ≤ (2 * Real.log (N : ℝ)) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) :=
          mul_le_mul (primeFactors_card_le_two_mul_log (by omega)) hinvA
            (div_nonneg zero_le_one (Real.exp_pos _).le)
            (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))])
  rw [Real.norm_eq_abs]
  have hdiff : V_window cfg N i - Real.log (cfg.c i) =
      ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) - Real.log (cfg.c i)) -
        ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) := by linarith [hsplit_sum]
  rw [hdiff]
  have hbad_nn : 0 ≤ ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)
  calc |((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) - Real.log (cfg.c i)) -
          ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ)|
      ≤ |(∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) - Real.log (cfg.c i)| +
          |∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ)| := abs_sub _ _
    _ = |(∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) - Real.log (cfg.c i)| +
          ∑ p ∈ P_all.filter (· ∣ N), (1 : ℝ) / (p : ℝ) := by rw [abs_of_nonneg hbad_nn]
    _ ≤ C * (A ^ (σ₁ - 1) * (Real.log (2 * A)) ^ 2 + 1 / A) +
          2 * Real.log (N : ℝ) * Real.exp (-((Real.log (N : ℝ)) ^ (cfg.α i))) :=
        add_le_add hqrh hbad_le

/-- Under `QRH σ₀`, eventually `cfg.windowConstant / 2 ≤ V_active cfg N`. -/
theorem eventually_V_active_ge {σ₀ : ℝ} (hQRH : QRH σ₀) {k : ℕ} (cfg : WindowConfig k) :
    ∀ᶠ N : ℕ in atTop, cfg.windowConstant / 2 ≤ V_active cfg N := by
  have hprod : Tendsto (fun N : ℕ => V_active cfg N) atTop (𝓝 cfg.windowConstant) := by
    unfold V_active WindowConfig.windowConstant
    exact tendsto_finsetProd Finset.univ fun i _ => tendsto_V_window hQRH cfg i
  have hhalf_lt : cfg.windowConstant / 2 < cfg.windowConstant := half_lt_self cfg.windowConstant_pos
  filter_upwards [hprod.eventually (Ioi_mem_nhds hhalf_lt)] with N hN
  exact hN.le

/-- Helper: compact support is preserved by `iteratedDeriv`. -/
private lemma hasCompactSupport_iteratedDeriv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- **Truncated 1D Smooth Fourier Inversion** for compactly supported smooth `ψ₁ : ℝ → ℝ`. -/
theorem smooth_fourier_inversion_truncated {C_ψ : ℝ} {ψ₁ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁)
    (hψ_supp : Function.support ψ₁ ⊆ Set.Icc (-C_ψ) C_ψ)
    {M : ℕ} (hM : 2 ≤ M) :
    let ψ₁C : ℝ → ℂ := fun x => (ψ₁ x : ℂ)
    Continuous (𝓕 ψ₁C) ∧ Integrable (𝓕 ψ₁C) ∧
    ∃ C_F : ℝ, 0 ≤ C_F ∧
      ∀ (U : ℝ), 0 < U → ∀ (x : ℝ),
        ‖(ψ₁ x : ℂ) -
          ∫ u_f in (-U)..U,
            𝓕 ψ₁C u_f * Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) * (x : ℂ))‖ ≤
          C_F / U ^ (M - 1) := by
  intro ψ₁C
  have hsmoothC : ContDiff ℝ (⊤ : ℕ∞) ψ₁C := Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hsuppC : HasCompactSupport ψ₁C := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -C_ψ) (b := C_ψ)) ?_
    intro x hx
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, ψ₁C] at hx
    exact hψ_supp hx
  have hintC : Integrable ψ₁C := hsmoothC.continuous.integrable_of_hasCompactSupport hsuppC
  have hcontF : Continuous (𝓕 ψ₁C) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hintC
  have hdecay : ∀ (m : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖𝓕 ψ₁C u‖ ≤ B / (1 + |u|) ^ m := by
    intro m
    have hcm : ContDiff ℝ m ψ₁C := hsmoothC.of_le (WithTop.coe_le_coe.mpr le_top)
    have hintm : ∀ k ≤ m, Integrable (iteratedDeriv k ψ₁C) := fun k _ =>
      (hsmoothC.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
        (hasCompactSupport_iteratedDeriv' hsuppC k)
    set B₀ : ℝ := (∫ v, ‖ψ₁C v‖) + ((2 * Real.pi) ^ m)⁻¹ * ∫ v, ‖iteratedDeriv m ψ₁C v‖
    have hB₀_nn : 0 ≤ B₀ := by
      have h1 : 0 ≤ ∫ v, ‖ψ₁C v‖ := integral_nonneg fun _ => norm_nonneg _
      have h2 : 0 ≤ ∫ v, ‖iteratedDeriv m ψ₁C v‖ := integral_nonneg fun _ => norm_nonneg _
      exact add_nonneg h1 (mul_nonneg (inv_nonneg.mpr (pow_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) m)) h2)
    refine ⟨2 ^ m * B₀, mul_nonneg (pow_nonneg (nn_ofNat 2) m) hB₀_nn, fun u => ?_⟩
    have hbase := Real.one_add_pow_mul_norm_fourier_le hcm hintm u
    have hpow : (1 + |u|) ^ m ≤ 2 ^ m * (1 + |u| ^ m) := by
      have h1 : 1 + |u| ≤ 2 * max 1 |u| := by
        rcases le_total 1 |u| with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc (1 + |u|) ^ m ≤ (2 * max 1 |u|) ^ m := pow_le_pow_left₀ (by linarith [abs_nonneg u]) h1 m
        _ = 2 ^ m * (max 1 |u|) ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (1 + |u| ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (nn_ofNat 2) m)
            rcases le_total 1 |u| with h | h
            · rw [max_eq_right h]; linarith
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) m]
    rw [le_div_iff₀ (pow_pos (by linarith [abs_nonneg u]) m)]
    calc ‖𝓕 ψ₁C u‖ * (1 + |u|) ^ m
        ≤ ‖𝓕 ψ₁C u‖ * (2 ^ m * (1 + |u| ^ m)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ m * ((1 + |u| ^ m) * ‖𝓕 ψ₁C u‖) := by ring
      _ ≤ 2 ^ m * B₀ := mul_le_mul_of_nonneg_left hbase (pow_nonneg (nn_ofNat 2) m)
  obtain ⟨B2, hB2_nn, hB2⟩ := hdecay 2
  have hintF : Integrable (𝓕 ψ₁C) := by
    refine (integrable_inv_one_add_sq.const_mul B2).mono' hcontF.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have hsq : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
    calc ‖𝓕 ψ₁C u‖ ≤ B2 / (1 + |u|) ^ 2 := hB2 u
      _ ≤ B2 / (1 + u ^ 2) := div_le_div_of_nonneg_left hB2_nn (by linarith [sq_nonneg u]) hsq
      _ = B2 * (1 + u ^ 2)⁻¹ := div_eq_mul_inv _ _
  obtain ⟨BM, hBM_nn, hBM⟩ := hdecay M
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
  refine ⟨hcontF, hintF, 2 * BM / ((M - 1 : ℕ) : ℝ),
    div_nonneg (mul_nonneg (nn_ofNat 2) hBM_nn) hM1_pos.le, fun U hU x => ?_⟩
  let h : ℝ → ℂ := fun u_f =>
    𝓕 ψ₁C u_f * Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) * (x : ℂ))
  have hnorm_h : ∀ u_f : ℝ, ‖h u_f‖ = ‖𝓕 ψ₁C u_f‖ := by
    intro u_f
    dsimp only [h]
    rw [norm_mul]
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) * (x : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (u_f : ℂ) * (x : ℂ) =
          (((2 * Real.pi * u_f * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hcont_h : Continuous h :=
    hcontF.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hh_int : Integrable h :=
    hintF.norm.mono' hcont_h.aestronglyMeasurable (ae_of_all _ fun u_f => by rw [hnorm_h])
  have hexact : (ψ₁ x : ℂ) = ∫ u_f : ℝ, h u_f := by
    have hinv := congr_fun (hsmoothC.continuous.fourierInv_fourier_eq hintC hintF) x
    change ψ₁C x = _
    rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun u_f => ?_)
    dsimp only [h]
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast; ring
  rw [hexact, intervalIntegral.integral_of_le (by linarith : -U ≤ U)]
  have hsplit : (∫ u_f : ℝ, h u_f) - (∫ u_f in Ioc (-U) U, h u_f) =
      (∫ u_f in Iic (-U), h u_f) + (∫ u_f in Ioi U, h u_f) := by
    have h1 := intervalIntegral.integral_Iic_add_Ioi (b := U) hh_int.integrableOn hh_int.integrableOn
    have h2 : (∫ u_f in Iic U, h u_f) =
        (∫ u_f in Iic (-U), h u_f) + (∫ u_f in Ioc (-U) U, h u_f) := by
      have hunion : Iic U = Iic (-U) ∪ Ioc (-U) U := (Iic_union_Ioc_eq_Iic (by linarith : -U ≤ U)).symm
      rw [hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hh_int.integrableOn hh_int.integrableOn]
    rw [← h1, h2]; ring
  rw [hsplit]
  have hnegM_lt : -(M : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hrpow_int : (∫ v in Ioi U, v ^ (-(M : ℝ))) = 1 / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) := by
    rw [integral_Ioi_rpow_of_lt hnegM_lt hU]
    have hexp : -(M : ℝ) + 1 = -(((M - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; ring
    rw [hexp, div_neg, neg_div, neg_neg, Real.rpow_neg hU.le, Real.rpow_natCast,
      div_eq_mul_inv, one_div, mul_inv, mul_comm]
  have hrpow_integrable : IntegrableOn (fun v : ℝ => BM * v ^ (-(M : ℝ))) (Ioi U) :=
    (integrableOn_Ioi_rpow_of_lt hnegM_lt hU).const_mul BM
  have hpos_tail : ‖∫ v in Ioi U, h v‖ ≤ BM / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) := by
    have hle : ∀ v ∈ Ioi U, ‖h v‖ ≤ BM * v ^ (-(M : ℝ)) := by
      intro v hv
      have hv0 : 0 < v := hU.trans hv
      rw [hnorm_h]
      have h1 := hBM v
      rw [abs_of_pos hv0] at h1
      calc ‖𝓕 ψ₁C v‖ ≤ BM / (1 + v) ^ M := h1
        _ ≤ BM / v ^ M := div_le_div_of_nonneg_left hBM_nn (pow_pos hv0 M)
            (pow_le_pow_left₀ hv0.le (by linarith) M)
        _ = BM * v ^ (-(M : ℝ)) := by rw [Real.rpow_neg hv0.le, Real.rpow_natCast, div_eq_mul_inv]
    calc ‖∫ v in Ioi U, h v‖ ≤ ∫ v in Ioi U, ‖h v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Ioi U, BM * v ^ (-(M : ℝ)) :=
          setIntegral_mono_on hh_int.norm.integrableOn hrpow_integrable measurableSet_Ioi hle
      _ = BM * ∫ v in Ioi U, v ^ (-(M : ℝ)) := integral_const_mul _ _
      _ = BM / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) := by rw [hrpow_int]; ring
  have hneg_tail : ‖∫ v in Iic (-U), h v‖ ≤ BM / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) := by
    have hcomp := integral_comp_neg_Ioi U (fun v => ‖h v‖)
    have hle : ∀ v ∈ Ioi U, ‖h (-v)‖ ≤ BM * v ^ (-(M : ℝ)) := by
      intro v hv
      have hv0 : 0 < v := hU.trans hv
      rw [hnorm_h]
      have h1 := hBM (-v)
      rw [abs_neg, abs_of_pos hv0] at h1
      calc ‖𝓕 ψ₁C (-v)‖ ≤ BM / (1 + v) ^ M := h1
        _ ≤ BM / v ^ M := div_le_div_of_nonneg_left hBM_nn (pow_pos hv0 M)
            (pow_le_pow_left₀ hv0.le (by linarith) M)
        _ = BM * v ^ (-(M : ℝ)) := by rw [Real.rpow_neg hv0.le, Real.rpow_natCast, div_eq_mul_inv]
    have hhneg_int : IntegrableOn (fun v : ℝ => ‖h (-v)‖) (Ioi U) :=
      (hh_int.norm.comp_neg).integrableOn
    calc ‖∫ v in Iic (-U), h v‖ ≤ ∫ v in Iic (-U), ‖h v‖ := norm_integral_le_integral_norm _
      _ = ∫ v in Ioi U, ‖h (-v)‖ := hcomp.symm
      _ ≤ ∫ v in Ioi U, BM * v ^ (-(M : ℝ)) :=
          setIntegral_mono_on hhneg_int hrpow_integrable measurableSet_Ioi hle
      _ = BM * ∫ v in Ioi U, v ^ (-(M : ℝ)) := integral_const_mul _ _
      _ = BM / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) := by rw [hrpow_int]; ring
  calc ‖(∫ u_f in Iic (-U), h u_f) + ∫ u_f in Ioi U, h u_f‖
      ≤ ‖∫ u_f in Iic (-U), h u_f‖ + ‖∫ u_f in Ioi U, h u_f‖ := norm_add_le _ _
    _ ≤ BM / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) + BM / (((M - 1 : ℕ) : ℝ) * U ^ (M - 1)) :=
        add_le_add hneg_tail hpos_tail
    _ = (2 * BM / ((M - 1 : ℕ) : ℝ)) / U ^ (M - 1) := by
        rw [div_div]; ring

/-- Fixed `C^∞` bump function equal to `1` on `[1/2, 32]` and supported in `[1/4, 64]`. -/
noncomputable def smoothBumpHalf32Obj : ContDiffBump (65 / 4 : ℝ) where
  rIn := 63 / 4
  rOut := 16
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- Explicit `C^∞` bump `ψ₀ : ℝ → ℝ` equal to `1` on `[1/2, 32]` with support in `[1/4, 64]`. -/
noncomputable def smoothBumpHalf32 : ℝ → ℝ := smoothBumpHalf32Obj

lemma smoothBumpHalf32_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothBumpHalf32 :=
  smoothBumpHalf32Obj.contDiff (n := (⊤ : ℕ∞))

lemma smoothBumpHalf32_support_subset :
    Function.support smoothBumpHalf32 ⊆ Set.Icc (1 / 4 : ℝ) 64 := by
  intro x hx
  change x ∈ Function.support smoothBumpHalf32Obj at hx
  rw [smoothBumpHalf32Obj.support_eq, Metric.mem_ball, Real.dist_eq] at hx
  dsimp only [smoothBumpHalf32Obj] at hx
  rw [abs_lt] at hx
  exact ⟨by linarith, by linarith⟩

lemma smoothBumpHalf32_eq_one_on {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 32) :
    smoothBumpHalf32 x = 1 := by
  apply smoothBumpHalf32Obj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  dsimp only [smoothBumpHalf32Obj]
  rw [abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Iterated derivative bound for `t ↦ (exp t)^m * exp(I * α * exp t)`. -/
private lemma iteratedDeriv_exp_pow_mul_cexp_le (n : ℕ) :
    ∀ (m : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ (α u : ℝ),
      ‖iteratedDeriv n (fun t : ℝ =>
        ((Real.exp t : ℝ) : ℂ) ^ m *
          Complex.exp (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ))) u‖ ≤
        K * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ n := by
  induction n with
  | zero =>
    intro m
    refine ⟨1, zero_le_one, fun α u => ?_⟩
    rw [iteratedDeriv_zero, pow_zero, mul_one, one_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
    have hexp : ‖Complex.exp (Complex.I * (α : ℂ) * ((Real.exp u : ℝ) : ℂ))‖ = 1 := by
      have harg : Complex.I * (α : ℂ) * ((Real.exp u : ℝ) : ℂ) =
          (((α * Real.exp u : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  | succ n ih =>
    intro m
    obtain ⟨K₁, hK₁_nn, hK₁⟩ := ih m
    obtain ⟨K₂, hK₂_nn, hK₂⟩ := ih (m + 1)
    refine ⟨(m : ℝ) * K₁ + K₂, add_nonneg (mul_nonneg (Nat.cast_nonneg m) hK₁_nn) hK₂_nn, fun α u => ?_⟩
    let E : ℕ → ℝ → ℂ := fun r t =>
      ((Real.exp t : ℝ) : ℂ) ^ r *
        Complex.exp (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ))
    have hE_smooth : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (E r) := fun r => by
      dsimp only [E]
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Complex.exp (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul h1)
      exact (h1.pow r).mul h2
    have hderiv : deriv (E m) = fun t : ℝ => (m : ℂ) * E m t + Complex.I * (α : ℂ) * E (m + 1) t := by
      funext t
      have hre : HasDerivAt (fun x : ℝ => ((Real.exp x : ℝ) : ℂ)) ((Real.exp t : ℝ) : ℂ) t :=
        (Real.hasDerivAt_exp t).ofReal_comp
      have hpow : HasDerivAt (fun x : ℝ => ((Real.exp x : ℝ) : ℂ) ^ m)
          ((m : ℂ) * ((Real.exp t : ℝ) : ℂ) ^ m) t := by
        have hp := hre.pow m
        have heq : (m : ℂ) * ((Real.exp t : ℝ) : ℂ) ^ (m - 1) * ((Real.exp t : ℝ) : ℂ) =
            (m : ℂ) * ((Real.exp t : ℝ) : ℂ) ^ m := by
          cases m with
          | zero => rw [Nat.cast_zero, zero_mul, zero_mul]
          | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
        rwa [heq] at hp
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (α : ℂ) * ((Real.exp x : ℝ) : ℂ)))
          (Complex.exp (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ)) *
            (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ))) t :=
        (hre.const_mul (Complex.I * (α : ℂ))).cexp
      have hmul : HasDerivAt (E m)
          ((m : ℂ) * ((Real.exp t : ℝ) : ℂ) ^ m *
              Complex.exp (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ)) +
            ((Real.exp t : ℝ) : ℂ) ^ m *
              (Complex.exp (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ)) *
                (Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ)))) t := hpow.mul hexp
      rw [hmul.deriv]
      dsimp only [E]
      rw [pow_succ]
      ring
    change ‖iteratedDeriv (n + 1) (E m) u‖ ≤ _
    rw [iteratedDeriv_succ', hderiv]
    have hadd_eq : iteratedDeriv n (fun t : ℝ => (m : ℂ) * E m t + Complex.I * (α : ℂ) * E (m + 1) t) u =
        (m : ℂ) * iteratedDeriv n (E m) u + Complex.I * (α : ℂ) * iteratedDeriv n (E (m + 1)) u := by
      have hf1 : ContDiffAt ℝ n (fun t : ℝ => (m : ℂ) * E m t) u :=
        (contDiff_const.mul (hE_smooth m)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hf2 : ContDiffAt ℝ n (fun t : ℝ => Complex.I * (α : ℂ) * E (m + 1) t) u :=
        (contDiff_const.mul (hE_smooth (m + 1))).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      change iteratedDeriv n ((fun t => (m : ℂ) * E m t) + (fun t => Complex.I * (α : ℂ) * E (m + 1) t)) u = _
      rw [iteratedDeriv_add hf1 hf2,
        iteratedDeriv_const_mul_field (n := n) (c := (m : ℂ)) (f := E m),
        iteratedDeriv_const_mul_field (n := n) (c := Complex.I * (α : ℂ)) (f := E (m + 1))]
    rw [hadd_eq]
    have hA_ge1 : (1 : ℝ) ≤ 1 + |α| * Real.exp u := by
      have : 0 ≤ |α| * Real.exp u := mul_nonneg (abs_nonneg α) (Real.exp_pos u).le
      linarith
    have hA_ge_term : |α| * Real.exp u ≤ 1 + |α| * Real.exp u := by linarith
    have ht1 : ‖(m : ℂ) * iteratedDeriv n (E m) u‖ ≤
        (m : ℝ) * K₁ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) := by
      rw [norm_mul, Complex.norm_natCast]
      calc (m : ℝ) * ‖iteratedDeriv n (E m) u‖
          ≤ (m : ℝ) * (K₁ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ n) :=
            mul_le_mul_of_nonneg_left (hK₁ α u) (Nat.cast_nonneg m)
        _ = (m : ℝ) * K₁ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ n * 1 := by ring
        _ ≤ (m : ℝ) * K₁ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ n * (1 + |α| * Real.exp u) :=
            mul_le_mul_of_nonneg_left hA_ge1
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hK₁_nn)
                (pow_nonneg (Real.exp_pos u).le m)) (pow_nonneg (by linarith) n))
        _ = (m : ℝ) * K₁ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) := by rw [pow_succ]; ring
    have ht2 : ‖Complex.I * (α : ℂ) * iteratedDeriv n (E (m + 1)) u‖ ≤
        K₂ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |α| * ‖iteratedDeriv n (E (m + 1)) u‖
          ≤ |α| * (K₂ * (Real.exp u) ^ (m + 1) * (1 + |α| * Real.exp u) ^ n) :=
            mul_le_mul_of_nonneg_left (hK₂ α u) (abs_nonneg α)
        _ = K₂ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ n * (|α| * Real.exp u) := by
            rw [pow_succ]; ring
        _ ≤ K₂ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ n * (1 + |α| * Real.exp u) :=
            mul_le_mul_of_nonneg_left hA_ge_term
              (mul_nonneg (mul_nonneg hK₂_nn (pow_nonneg (Real.exp_pos u).le m)) (pow_nonneg (by linarith) n))
        _ = K₂ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) := by rw [pow_succ]; ring
    calc ‖(m : ℂ) * iteratedDeriv n (E m) u + Complex.I * (α : ℂ) * iteratedDeriv n (E (m + 1)) u‖
        ≤ ‖(m : ℂ) * iteratedDeriv n (E m) u‖ + ‖Complex.I * (α : ℂ) * iteratedDeriv n (E (m + 1)) u‖ :=
          norm_add_le _ _
      _ ≤ (m : ℝ) * K₁ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) +
            K₂ * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) := add_le_add ht1 ht2
      _ = ((m : ℝ) * K₁ + K₂) * (Real.exp u) ^ m * (1 + |α| * Real.exp u) ^ (n + 1) := by ring

/-- Iterated derivative bound for `t ↦ cos(α * exp t)` and `t ↦ sin(α * exp t)`. -/
private lemma iteratedDeriv_cos_sin_exp_le (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α u : ℝ),
      ‖iteratedDeriv n (fun t : ℝ => (Real.cos (α * Real.exp t) : ℂ)) u‖ ≤
        K * (1 + |α| * Real.exp u) ^ n ∧
      ‖iteratedDeriv n (fun t : ℝ => (Real.sin (α * Real.exp t) : ℂ)) u‖ ≤
        K * (1 + |α| * Real.exp u) ^ n := by
  obtain ⟨K, hK_nn, hK⟩ := iteratedDeriv_exp_pow_mul_cexp_le n 0
  refine ⟨K, hK_nn, fun α u => ?_⟩
  let E : ℝ → ℝ → ℂ := fun β t =>
    ((Real.exp t : ℝ) : ℂ) ^ (0 : ℕ) *
      Complex.exp (Complex.I * (β : ℂ) * ((Real.exp t : ℝ) : ℂ))
  have hE_smooth : ∀ β : ℝ, ContDiff ℝ (⊤ : ℕ∞) (E β) := fun β => by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp Real.contDiff_exp
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Complex.exp (Complex.I * (β : ℂ) * ((Real.exp t : ℝ) : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul h1)
    exact (h1.pow 0).mul h2
  have hE_bdd : ∀ β : ℝ, ‖iteratedDeriv n (E β) u‖ ≤ K * (1 + |β| * Real.exp u) ^ n := fun β => by
    have h := hK β u
    rw [pow_zero, mul_one] at h
    exact h
  have hcos_eq : (fun t : ℝ => (Real.cos (α * Real.exp t) : ℂ)) =
      fun t : ℝ => (1 / 2 : ℂ) * (E α t + E (-α) t) := by
    funext t
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [E, pow_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    have h1 : (α : ℂ) * ((Real.exp t : ℝ) : ℂ) * Complex.I = Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ) := by ring
    have h2 : -((α : ℂ) * ((Real.exp t : ℝ) : ℂ)) * Complex.I = Complex.I * (-(α : ℂ)) * ((Real.exp t : ℝ) : ℂ) := by ring
    rw [h1, h2]; ring
  have hsin_eq : (fun t : ℝ => (Real.sin (α * Real.exp t) : ℂ)) =
      fun t : ℝ => (1 / (2 * Complex.I)) * (E α t - E (-α) t) := by
    funext t
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [E, pow_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_neg]
    have h1 : (α : ℂ) * ((Real.exp t : ℝ) : ℂ) * Complex.I = Complex.I * (α : ℂ) * ((Real.exp t : ℝ) : ℂ) := by ring
    have h2 : -((α : ℂ) * ((Real.exp t : ℝ) : ℂ)) * Complex.I = Complex.I * (-(α : ℂ)) * ((Real.exp t : ℝ) : ℂ) := by ring
    rw [h1, h2, one_div, mul_inv, Complex.inv_I]
    ring
  have hsm1 : ContDiffAt ℝ n (E α) u := (hE_smooth α).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsm2 : ContDiffAt ℝ n (E (-α)) u := (hE_smooth (-α)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  constructor
  · rw [hcos_eq, iteratedDeriv_const_mul_field (n := n) (c := (1 / 2 : ℂ)) (f := fun t => E α t + E (-α) t)]
    change ‖(1 / 2 : ℂ) * iteratedDeriv n (E α + E (-α)) u‖ ≤ _
    rw [iteratedDeriv_add hsm1 hsm2, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
    have hb1 := hE_bdd α
    have hb2 := hE_bdd (-α)
    rw [abs_neg] at hb2
    calc (1 / 2 : ℝ) * ‖iteratedDeriv n (E α) u + iteratedDeriv n (E (-α)) u‖
        ≤ (1 / 2 : ℝ) * (‖iteratedDeriv n (E α) u‖ + ‖iteratedDeriv n (E (-α)) u‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) nn_half
      _ ≤ (1 / 2 : ℝ) * (K * (1 + |α| * Real.exp u) ^ n + K * (1 + |α| * Real.exp u) ^ n) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) nn_half
      _ = K * (1 + |α| * Real.exp u) ^ n := by ring
  · rw [hsin_eq, iteratedDeriv_const_mul_field (n := n) (c := (1 / (2 * Complex.I))) (f := fun t => E α t - E (-α) t)]
    change ‖(1 / (2 * Complex.I)) * iteratedDeriv n (E α - E (-α)) u‖ ≤ _
    rw [iteratedDeriv_sub hsm1 hsm2, norm_mul, Complex.norm_div, norm_one, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hb1 := hE_bdd α
    have hb2 := hE_bdd (-α)
    rw [abs_neg] at hb2
    calc (1 / 2 : ℝ) * ‖iteratedDeriv n (E α) u - iteratedDeriv n (E (-α)) u‖
        ≤ (1 / 2 : ℝ) * (‖iteratedDeriv n (E α) u‖ + ‖iteratedDeriv n (E (-α)) u‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) nn_half
      _ ≤ (1 / 2 : ℝ) * (K * (1 + |α| * Real.exp u) ^ n + K * (1 + |α| * Real.exp u) ^ n) :=
          mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) nn_half
      _ = K * (1 + |α| * Real.exp u) ^ n := by ring

/-- Complex Mellin transform of `x ↦ w(ρ * x) * e(lam * x)` via cosine/sine decomposition. -/
noncomputable def mellinExpHat (w : ℝ → ℝ) (ρ lam t : ℝ) : ℂ :=
  mellinHat (fun x => w (ρ * x) * Real.cos (2 * Real.pi * lam * x)) t +
    Complex.I * mellinHat (fun x => w (ρ * x) * Real.sin (2 * Real.pi * lam * x)) t

/-- **Uniform Truncated 1D Mellin Inversion for `w(ρ * x) * e(lam * x)`**:
Uniformly over all `ρ ∈ [ρ_lo, ρ_hi]` and all `lam ∈ ℝ`, `mellinExpHat w ρ lam` is continuous,
uniformly bounded by `C_0`, and its truncated Mellin integral on `[-V, V]` approximates
`w(ρ * x) * e(lam * x)` to within `C_M * (1 + |lam|)^M / V^(M - 1)`. -/
theorem smooth_exp_mellin_truncated {a₀ b₀ ρ_lo ρ_hi : ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hρ_lo : 0 < ρ_lo) (hρ_le : ρ_lo ≤ ρ_hi)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hsupp : Function.support w ⊆ Set.Icc a₀ b₀)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ C_0 C_M : ℝ, 0 ≤ C_0 ∧ 0 ≤ C_M ∧
      ∀ ρ ∈ Set.Icc ρ_lo ρ_hi, ∀ lam : ℝ,
        Continuous (mellinExpHat w ρ lam) ∧
        (∀ t : ℝ, ‖mellinExpHat w ρ lam t‖ ≤ C_0) ∧
        (∀ x ∈ Set.Icc (a₀ / ρ_hi) (b₀ / ρ_lo), ∀ V : ℝ, 0 < V →
          ‖(w (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
            (1 / (2 * (Real.pi : ℂ))) *
              ∫ τ in (-V)..V, mellinExpHat w ρ lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤
            C_M * (1 + |lam|) ^ M / V ^ (M - 1)) := by
  set a : ℝ := a₀ / ρ_hi
  set b : ℝ := b₀ / ρ_lo
  have hρ_hi : 0 < ρ_hi := hρ_lo.trans_le hρ_le
  have ha : 0 < a := div_pos ha₀ hρ_hi
  have hab : a < b := by
    have h1 : a₀ / ρ_hi ≤ a₀ / ρ_lo := div_le_div_of_nonneg_left ha₀.le hρ_lo hρ_le
    have h2 : a₀ / ρ_lo < b₀ / ρ_lo := div_lt_div_of_pos_right hab₀ hρ_lo
    linarith
  -- Uniform `L¹` norm of `u ↦ w(exp u)` and uniform `L^∞` bounds on `iteratedDeriv i (w ∘ exp)`.
  let g₀ : ℝ → ℂ := fun u => (w (Real.exp u) : ℂ)
  have hg₀_smooth : ContDiff ℝ (⊤ : ℕ∞) g₀ := Complex.ofRealCLM.contDiff.comp (hw.comp Real.contDiff_exp)
  have hg₀_supp : HasCompactSupport g₀ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := Real.log a₀) (b := Real.log b₀)) ?_
    intro u hu
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, g₀] at hu
    have hm := hsupp hu
    exact ⟨by rw [← Real.log_exp u]; exact Real.log_le_log ha₀ hm.1,
           by rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hm.2⟩
  set L1_w : ℝ := ∫ u : ℝ, ‖g₀ u‖
  have hL1_nn : 0 ≤ L1_w := integral_nonneg fun _ => norm_nonneg _
  have hB_deriv : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖iteratedDeriv i g₀ u‖ ≤ B := by
    intro i
    have hcont : Continuous (iteratedDeriv i g₀) :=
      hg₀_smooth.continuous_iteratedDeriv i (WithTop.coe_le_coe.mpr le_top)
    have hcs : HasCompactSupport (iteratedDeriv i g₀) := hasCompactSupport_iteratedDeriv' hg₀_supp i
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨max B 0, le_max_right _ _, fun u => (hB u).trans (le_max_left _ _)⟩
  choose B_w hB_w_nn hB_w using hB_deriv
  choose K_trig hK_trig_nn hK_trig using iteratedDeriv_cos_sin_exp_le
  set len_ab : ℝ := Real.log b - Real.log a
  have hlen_nn : 0 ≤ len_ab := sub_nonneg.mpr (Real.log_le_log ha hab.le)
  set D_sum : ℝ := ∑ i ∈ Finset.range (M + 1),
    (M.choose i : ℝ) * B_w i * K_trig (M - i) * (1 + 2 * Real.pi * b) ^ (M - i)
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_w_nn i)) (hK_trig_nn (M - i)))
      (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) (ha.trans hab).le)) _)
  set C_decay : ℝ := 2 ^ M * ((2 * Real.pi) ^ M * L1_w + len_ab * D_sum)
  have hC_decay_nn : 0 ≤ C_decay :=
    mul_nonneg (pow_nonneg (nn_ofNat 2) M)
      (add_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) M) hL1_nn)
        (mul_nonneg hlen_nn hD_nn))
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < M - 1 by omega)
  refine ⟨4 * L1_w, 2 * (C_decay / (Real.pi * ((M - 1 : ℕ) : ℝ))),
    mul_nonneg (nn_ofNat 4) hL1_nn,
    mul_nonneg (nn_ofNat 2) (div_nonneg hC_decay_nn (mul_nonneg Real.pi_pos.le hM1_pos.le)),
    fun ρ hρ lam => ?_⟩
  have hρ_pos : 0 < ρ := hρ_lo.trans_le hρ.1
  let wc : ℝ → ℝ := fun x => w (ρ * x) * Real.cos (2 * Real.pi * lam * x)
  let ws : ℝ → ℝ := fun x => w (ρ * x) * Real.sin (2 * Real.pi * lam * x)
  have hwc_smooth : ContDiff ℝ (⊤ : ℕ∞) wc :=
    (hw.comp (contDiff_const.mul contDiff_id)).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hws_smooth : ContDiff ℝ (⊤ : ℕ∞) ws :=
    (hw.comp (contDiff_const.mul contDiff_id)).mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hsupp_wρ : ∀ x : ℝ, w (ρ * x) ≠ 0 → x ∈ Set.Icc a b := fun x hx => by
    have hm := hsupp hx
    refine ⟨?_, ?_⟩
    · calc a = a₀ / ρ_hi := rfl
        _ ≤ a₀ / ρ := div_le_div_of_nonneg_left ha₀.le hρ_pos hρ.2
        _ ≤ x := (div_le_iff₀' hρ_pos).mpr hm.1
    · calc x ≤ b₀ / ρ := (le_div_iff₀' hρ_pos).mpr hm.2
        _ ≤ b₀ / ρ_lo := div_le_div_of_nonneg_left (ha₀.trans hab₀).le hρ_lo hρ.1
        _ = b := rfl
  have hwc_supp : Function.support wc ⊆ Set.Icc a b := fun x hx =>
    hsupp_wρ x (left_ne_zero_of_mul hx)
  have hws_supp : Function.support ws ⊆ Set.Icc a b := fun x hx =>
    hsupp_wρ x (left_ne_zero_of_mul hx)
  -- Helper: uniform `L¹` bound and `mellinDecayConst` bound for both `wc` and `ws`.
  have hL1_shift : (∫ u : ℝ, ‖(w (ρ * Real.exp u) : ℂ)‖) = L1_w := by
    have heq : (fun u : ℝ => ‖(w (ρ * Real.exp u) : ℂ)‖) = fun u : ℝ => ‖g₀ (u + Real.log ρ)‖ := by
      funext u
      dsimp only [g₀]
      rw [Real.exp_add, Real.exp_log hρ_pos, mul_comm]
    rw [heq]
    exact MeasureTheory.integral_add_right_eq_self (fun u => ‖g₀ u‖) (Real.log ρ)
  have hnorm_wρ_int : Integrable (fun u : ℝ => ‖(w (ρ * Real.exp u) : ℂ)‖) := by
    have heq : (fun u : ℝ => ‖(w (ρ * Real.exp u) : ℂ)‖) = fun u : ℝ => ‖g₀ (u + Real.log ρ)‖ := by
      funext u; dsimp only [g₀]; rw [Real.exp_add, Real.exp_log hρ_pos, mul_comm]
    rw [heq]
    exact (hg₀_smooth.continuous.integrable_of_hasCompactSupport hg₀_supp).norm.comp_add_right _
  -- Unified helper for both `wc = w(ρ ·) cos(...)` and `ws = w(ρ ·) sin(...)`.
  have htrig_aux : ∀ (trig : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) trig →
      (∀ y : ℝ, |trig y| ≤ 1) →
      (∀ j u, ‖iteratedDeriv j (fun u => (trig ((2 * Real.pi * lam) * Real.exp u) : ℂ)) u‖ ≤
        K_trig j * (1 + |2 * Real.pi * lam| * Real.exp u) ^ j) →
      let wt : ℝ → ℝ := fun x => w (ρ * x) * trig (2 * Real.pi * lam * x)
      mellinDecayConst wt M ≤ C_decay * (1 + |lam|) ^ M ∧
      (∀ t : ℝ, ‖mellinHat wt t‖ ≤ 2 * L1_w) ∧
      Continuous (mellinHat wt) := by
    intro trig htrig_sm htrig_le1 hT_bdd wt
    have hwt_sm : ContDiff ℝ (⊤ : ℕ∞) wt :=
      (hw.comp (contDiff_const.mul contDiff_id)).mul (htrig_sm.comp (contDiff_const.mul contDiff_id))
    have hwt_supp : Function.support wt ⊆ Set.Icc a b := fun x hx =>
      hsupp_wρ x (left_ne_zero_of_mul hx)
    let W : ℝ → ℂ := fun u => (w (ρ * Real.exp u) : ℂ)
    let T_fn : ℝ → ℂ := fun u => (trig ((2 * Real.pi * lam) * Real.exp u) : ℂ)
    have hW_eq : W = fun u => g₀ (u + Real.log ρ) := by
      funext u; dsimp only [W, g₀]; rw [Real.exp_add, Real.exp_log hρ_pos, mul_comm]
    have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W := by
      rw [hW_eq]; exact hg₀_smooth.comp (contDiff_id.add contDiff_const)
    have hT_sm : ContDiff ℝ (⊤ : ℕ∞) T_fn :=
      Complex.ofRealCLM.contDiff.comp (htrig_sm.comp (contDiff_const.mul Real.contDiff_exp))
    have hW_deriv : ∀ i : ℕ, ∀ u : ℝ, ‖iteratedDeriv i W u‖ ≤ B_w i := fun i u => by
      rw [hW_eq, iteratedDeriv_comp_add_const]; exact hB_w i (u + Real.log ρ)
    have hcs_wt : HasCompactSupport (fun u : ℝ => (wt (Real.exp u) : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := Real.log a) (b := Real.log b)) ?_
      intro u hu
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hu
      have hm := hwt_supp hu
      exact ⟨by rw [← Real.log_exp u]; exact Real.log_le_log ha hm.1,
             by rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hm.2⟩
    have hL1_wt : (∫ u : ℝ, ‖(wt (Real.exp u) : ℂ)‖) ≤ L1_w := by
      rw [← hL1_shift]
      have hcont : Continuous (fun u : ℝ => (wt (Real.exp u) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp (hwt_sm.comp Real.contDiff_exp)).continuous
      refine MeasureTheory.integral_mono (hcont.integrable_of_hasCompactSupport hcs_wt).norm hnorm_wρ_int fun u => ?_
      dsimp only [wt]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (htrig_le1 _) (abs_nonneg _)).trans_eq (mul_one _)
    have hwt_fun : (fun u : ℝ => (wt (Real.exp u) : ℂ)) = fun u => W u * T_fn u := by
      funext u; simp only [wt, W, T_fn, Complex.ofReal_mul]
    have hderiv_int : (∫ u : ℝ, ‖iteratedDeriv M (fun u => W u * T_fn u) u‖) ≤
        len_ab * D_sum * (1 + |lam|) ^ M := by
      have htsupp_WT : tsupport (iteratedDeriv M (fun u => W u * T_fn u)) ⊆ Set.Icc (Real.log a) (Real.log b) := by
        have h1 : ∀ k : ℕ, tsupport (iteratedDeriv k (fun u => W u * T_fn u)) ⊆ tsupport (fun u => W u * T_fn u) := by
          intro k; induction k with
          | zero => rw [iteratedDeriv_zero]
          | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
        refine (h1 M).trans (closure_minimal ?_ isClosed_Icc)
        intro u hu
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hu
        have hm := hsupp_wρ (Real.exp u) fun h0 => hu.1 (by dsimp only [W]; rw [h0, Complex.ofReal_zero])
        exact ⟨by rw [← Real.log_exp u]; exact Real.log_le_log ha hm.1,
               by rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hm.2⟩
      have hset_eq : (∫ u : ℝ, ‖iteratedDeriv M (fun u => W u * T_fn u) u‖) =
          ∫ u in Set.Icc (Real.log a) (Real.log b), ‖iteratedDeriv M (fun u => W u * T_fn u) u‖ := by
        symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hu (htsupp_WT hm)), norm_zero]
      rw [hset_eq]
      have hpt_on : ∀ u ∈ Set.Icc (Real.log a) (Real.log b),
          ‖iteratedDeriv M (fun u => W u * T_fn u) u‖ ≤ D_sum * (1 + |lam|) ^ M := by
        intro u hu
        rw [iteratedDeriv_fun_mul (hW_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hT_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
        have hexpu_le : Real.exp u ≤ b := by
          have := Real.exp_le_exp.mpr hu.2; rwa [Real.exp_log (ha.trans hab)] at this
        have hfac_le : ∀ j ≤ M, (1 + |2 * Real.pi * lam| * Real.exp u) ^ j ≤
            (1 + 2 * Real.pi * b) ^ j * (1 + |lam|) ^ M := by
          intro j hj
          have h1 : 1 + |2 * Real.pi * lam| * Real.exp u ≤ (1 + 2 * Real.pi * b) * (1 + |lam|) := by
            rw [abs_mul, abs_of_pos (mul_pos (pos_ofNat 2) Real.pi_pos)]
            have : 0 ≤ 2 * Real.pi * |lam| := mul_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) (abs_nonneg lam)
            have : 0 ≤ 2 * Real.pi * b := mul_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) (ha.trans hab).le
            nlinarith [abs_nonneg lam]
          calc (1 + |2 * Real.pi * lam| * Real.exp u) ^ j
              ≤ ((1 + 2 * Real.pi * b) * (1 + |lam|)) ^ j :=
                pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) (Real.exp_pos u).le)) h1 j
            _ = (1 + 2 * Real.pi * b) ^ j * (1 + |lam|) ^ j := mul_pow _ _ _
            _ ≤ (1 + 2 * Real.pi * b) ^ j * (1 + |lam|) ^ M :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg lam]) hj)
                  (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) (ha.trans hab).le)) j)
        calc ‖∑ i ∈ Finset.range (M + 1), (M.choose i : ℂ) * iteratedDeriv i W u * iteratedDeriv (M - i) T_fn u‖
            ≤ ∑ i ∈ Finset.range (M + 1),
                ‖(M.choose i : ℂ) * iteratedDeriv i W u * iteratedDeriv (M - i) T_fn u‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range (M + 1),
                ((M.choose i : ℝ) * B_w i * K_trig (M - i) * (1 + 2 * Real.pi * b) ^ (M - i)) *
                  (1 + |lam|) ^ M := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_mul, Complex.norm_natCast]
              have h1 := hW_deriv i u
              have h2 := hT_bdd (M - i) u
              have h3 := hfac_le (M - i) (Nat.sub_le M i)
              have hBnn := hB_w_nn i; have hKnn := hK_trig_nn (M - i)
              have h23 : ‖iteratedDeriv (M - i) T_fn u‖ ≤
                  K_trig (M - i) * ((1 + 2 * Real.pi * b) ^ (M - i) * (1 + |lam|) ^ M) :=
                h2.trans (mul_le_mul_of_nonneg_left h3 hKnn)
              have hstep := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (M.choose i))) h23
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg (M.choose i)) hBnn)
              exact hstep.trans_eq (by ring)
          _ = D_sum * (1 + |lam|) ^ M := by rw [← Finset.sum_mul]
      have hcont_d : Continuous (fun u : ℝ => ‖iteratedDeriv M (fun u => W u * T_fn u) u‖) :=
        ((hW_smooth.mul hT_sm).continuous_iteratedDeriv M (WithTop.coe_le_coe.mpr le_top)).norm
      have hmono := MeasureTheory.setIntegral_mono_on hcont_d.integrableOn_Icc
        (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Icc hpt_on
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal hlen_nn, smul_eq_mul] at hmono
      linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold mellinDecayConst
      rw [hwt_fun]
      have h1pow : (1 : ℝ) ≤ (1 + |lam|) ^ M := one_le_pow₀ (by linarith [abs_nonneg lam])
      have h1 : (2 * Real.pi) ^ M * (∫ u : ℝ, ‖(wt (Real.exp u) : ℂ)‖) ≤ (2 * Real.pi) ^ M * L1_w * (1 + |lam|) ^ M := by
        calc (2 * Real.pi) ^ M * (∫ u : ℝ, ‖(wt (Real.exp u) : ℂ)‖)
            ≤ (2 * Real.pi) ^ M * L1_w :=
              mul_le_mul_of_nonneg_left hL1_wt (pow_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) M)
          _ = (2 * Real.pi) ^ M * L1_w * 1 := (mul_one _).symm
          _ ≤ (2 * Real.pi) ^ M * L1_w * (1 + |lam|) ^ M :=
              mul_le_mul_of_nonneg_left h1pow
                (mul_nonneg (pow_nonneg (mul_nonneg (nn_ofNat 2) Real.pi_pos.le) M) hL1_nn)
      calc 2 ^ M * ((2 * Real.pi) ^ M * (∫ u : ℝ, ‖(wt (Real.exp u) : ℂ)‖) +
              ∫ u : ℝ, ‖iteratedDeriv M (fun u => W u * T_fn u) u‖)
          ≤ 2 ^ M * ((2 * Real.pi) ^ M * L1_w * (1 + |lam|) ^ M + len_ab * D_sum * (1 + |lam|) ^ M) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 hderiv_int) (pow_nonneg (nn_ofNat 2) M)
        _ = C_decay * (1 + |lam|) ^ M := by dsimp only [C_decay]; ring
    · intro t
      have h0 := mellinHat_rapid_decay_explicit ha hab hwt_sm hwt_supp 0 t
      simp only [mellinDecayConst, pow_zero, one_mul, div_one, iteratedDeriv_zero] at h0
      linarith [hL1_wt]
    · have heq : mellinHat wt = fun v => 𝓕 (fun u => (wt (Real.exp u) : ℂ)) (-v / (2 * Real.pi)) :=
        funext (mellinHat_eq_fourier ha hab.le hwt_supp)
      rw [heq]
      have hint_wt : Integrable (fun u : ℝ => (wt (Real.exp u) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp (hwt_sm.comp Real.contDiff_exp)).continuous.integrable_of_hasCompactSupport hcs_wt
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hint_wt).comp (continuous_id.neg.div_const _)
  obtain ⟨hdec_wc, hLinf_wc, hcont_wc⟩ :=
    htrig_aux Real.cos Real.contDiff_cos Real.abs_cos_le_one (fun j u => (hK_trig j (2 * Real.pi * lam) u).1)
  obtain ⟨hdec_ws, hLinf_ws, hcont_ws⟩ :=
    htrig_aux Real.sin Real.contDiff_sin Real.abs_sin_le_one (fun j u => (hK_trig j (2 * Real.pi * lam) u).2)
  refine ⟨hcont_wc.add (continuous_const.mul hcont_ws), fun t => ?_, fun x hx V hV => ?_⟩
  · unfold mellinExpHat
    calc ‖mellinHat wc t + Complex.I * mellinHat ws t‖
        ≤ ‖mellinHat wc t‖ + ‖Complex.I * mellinHat ws t‖ := norm_add_le _ _
      _ = ‖mellinHat wc t‖ + ‖mellinHat ws t‖ := by rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * L1_w + 2 * L1_w := add_le_add (hLinf_wc t) (hLinf_ws t)
      _ = 4 * L1_w := by ring
  · have hx0 : 0 < x := ha.trans_le hx.1
    have hcont_phase : Continuous (fun v : ℝ => (x : ℂ) ^ (-Complex.I * (v : ℂ))) := by
      have heq_p : (fun v : ℝ => (x : ℂ) ^ (-Complex.I * (v : ℂ))) =
          fun v : ℝ => Complex.exp ((Real.log x : ℂ) * (-Complex.I * (v : ℂ))) :=
        funext fun v => by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
            ← Complex.ofReal_log hx0.le]
      rw [heq_p]
      exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
    -- Substitute `v = -τ` in the integral.
    have hsubst :
        (∫ τ in (-V)..V, mellinExpHat w ρ lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))) =
        (∫ v in (-V)..V, mellinHat wc v * (x : ℂ) ^ (-Complex.I * (v : ℂ))) +
          Complex.I * (∫ v in (-V)..V, mellinHat ws v * (x : ℂ) ^ (-Complex.I * (v : ℂ))) := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun v : ℝ => mellinExpHat w ρ lam v * (x : ℂ) ^ (-Complex.I * (v : ℂ)))
        (a := -V) (b := V)
      simp only [neg_neg] at hneg
      have hcongr : (∫ τ in (-V)..V, mellinExpHat w ρ lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))) =
          ∫ τ in (-V)..V, mellinExpHat w ρ lam (-τ) * (x : ℂ) ^ (-Complex.I * ((-τ : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun τ _ => ?_
        congr 2; push_cast; ring
      rw [hcongr, hneg]
      have hlin : ∀ v : ℝ, mellinExpHat w ρ lam v * (x : ℂ) ^ (-Complex.I * (v : ℂ)) =
          mellinHat wc v * (x : ℂ) ^ (-Complex.I * (v : ℂ)) +
            Complex.I * (mellinHat ws v * (x : ℂ) ^ (-Complex.I * (v : ℂ))) := fun v => by
        unfold mellinExpHat; ring
      simp_rw [hlin]
      have hint1 : IntervalIntegrable (fun v : ℝ => mellinHat wc v * (x : ℂ) ^ (-Complex.I * (v : ℂ))) volume (-V) V :=
        (hcont_wc.mul hcont_phase).intervalIntegrable (-V) V
      have hint2 : IntervalIntegrable (fun v : ℝ => Complex.I * (mellinHat ws v * (x : ℂ) ^ (-Complex.I * (v : ℂ)))) volume (-V) V :=
        (continuous_const.mul (hcont_ws.mul hcont_phase)).intervalIntegrable (-V) V
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    -- Euler's formula on `w(ρ x) * exp(2π i lam x)`.
    have heuler : (w (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) =
        (wc x : ℂ) + Complex.I * (ws x : ℂ) := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) * (x : ℂ) =
          (((2 * Real.pi * lam * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [wc, ws, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [heuler, hsubst]
    set Ic : ℂ := ∫ v in (-V)..V, mellinHat wc v * (x : ℂ) ^ (-Complex.I * (v : ℂ))
    set Is : ℂ := ∫ v in (-V)..V, mellinHat ws v * (x : ℂ) ^ (-Complex.I * (v : ℂ))
    have hrearr :
        ((wc x : ℂ) + Complex.I * (ws x : ℂ)) - (1 / (2 * (Real.pi : ℂ))) * (Ic + Complex.I * Is) =
        ((wc x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Ic) +
          Complex.I * ((ws x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Is) := by
      ring
    rw [hrearr]
    have hinv_c := smooth_mellin_inversion_explicit ha hab hwc_smooth hwc_supp hM hx hV
    have hinv_s := smooth_mellin_inversion_explicit ha hab hws_smooth hws_supp hM hx hV
    calc ‖((wc x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Ic) +
            Complex.I * ((ws x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Is)‖
        ≤ ‖(wc x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Ic‖ +
          ‖Complex.I * ((ws x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Is)‖ :=
          norm_add_le _ _
      _ = ‖(wc x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Ic‖ +
          ‖(ws x : ℂ) - (1 / (2 * (Real.pi : ℂ))) * Is‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (mellinDecayConst wc M / (Real.pi * ((M - 1 : ℕ) : ℝ))) / V ^ (M - 1) +
          (mellinDecayConst ws M / (Real.pi * ((M - 1 : ℕ) : ℝ))) / V ^ (M - 1) :=
          add_le_add hinv_c hinv_s
      _ ≤ (C_decay * (1 + |lam|) ^ M / (Real.pi * ((M - 1 : ℕ) : ℝ))) / V ^ (M - 1) +
          (C_decay * (1 + |lam|) ^ M / (Real.pi * ((M - 1 : ℕ) : ℝ))) / V ^ (M - 1) :=
          add_le_add
            (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hdec_wc
              (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))) (pow_nonneg hV.le _))
            (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hdec_ws
              (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))) (pow_nonneg hV.le _))
      _ = (2 * (C_decay / (Real.pi * ((M - 1 : ℕ) : ℝ)))) * (1 + |lam|) ^ M / V ^ (M - 1) := by ring

end HarmonicAndMellin

/-! ## Section 6: Foundation Helpers for Proposition 4.1 -/

section Proposition41Helpers

/-- 1D Cauchy–Schwarz inequality for continuous real functions on `[a, b]`. -/
lemma intervalIntegral_sq_le_mul {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, (f x) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same, intervalIntegral.integral_same, sub_self, zero_mul, zero_pow two_ne_zero]
  have hba : 0 < b - a := sub_pos.mpr hlt
  set c : ℝ := (∫ x in a..b, f x) / (b - a)
  have hnn : 0 ≤ ∫ x in a..b, (f x - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hexpand : ∀ x : ℝ, (f x - c) ^ 2 = (f x) ^ 2 - 2 * c * f x + c ^ 2 := fun x => by ring
  simp_rw [hexpand] at hnn
  have hi1 : IntervalIntegrable (fun x => (f x) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun x => 2 * c * f x) volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have hi3 : IntervalIntegrable (fun _ => c ^ 2) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hc_mul : c * (b - a) = ∫ x in a..b, f x := div_mul_cancel₀ _ hba.ne'
  have hmul := mul_nonneg hba.le hnn
  have halg : (b - a) * ((∫ x in a..b, (f x) ^ 2) - 2 * c * (∫ x in a..b, f x) + (b - a) * c ^ 2) =
      (b - a) * (∫ x in a..b, (f x) ^ 2) - (∫ x in a..b, f x) ^ 2 := by
    have h1 : (b - a) * (2 * c * (∫ x in a..b, f x)) = 2 * (∫ x in a..b, f x) ^ 2 := by
      calc (b - a) * (2 * c * (∫ x in a..b, f x))
          = 2 * (c * (b - a)) * (∫ x in a..b, f x) := by ring
        _ = 2 * (∫ x in a..b, f x) * (∫ x in a..b, f x) := by rw [hc_mul]
        _ = 2 * (∫ x in a..b, f x) ^ 2 := by ring
    have h2 : (b - a) * ((b - a) * c ^ 2) = (∫ x in a..b, f x) ^ 2 := by
      calc (b - a) * ((b - a) * c ^ 2) = (c * (b - a)) ^ 2 := by ring
        _ = (∫ x in a..b, f x) ^ 2 := by rw [hc_mul]
    linarith
  linarith

/-- Fubini swap for continuous functions of two real variables on bounded intervals. -/
lemma intervalIntegral_swap_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b c d : ℝ} {F : ℝ → ℝ → E}
    (hF : Continuous (Function.uncurry F)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Exact change of variables on a single major arc `majorArc L_val A₀ Y q j` for `e(θ * k)`. -/
lemma integral_majorArc_exp_eq {L_val A₀ Y : ℝ} {q j : ℕ}
    (hq : 1 ≤ q) (hj : j < q) (hY : 0 < Y) (hL_pos : 0 < L_val)
    (hδ_half : 2 * L_val ^ A₀ / Y < 1 / 2) (k : ℤ) :
    ∫ θ in majorArc L_val A₀ Y q j,
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) =
      (1 / (Y : ℂ)) *
        ∫ ω in (-2 * L_val ^ A₀)..(2 * L_val ^ A₀),
          Complex.exp (2 * Real.pi * Complex.I *
            ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) * (k : ℂ)) := by
  set c : ℝ := (j : ℝ) / (q : ℝ)
  set δ : ℝ := 2 * L_val ^ A₀ / Y
  let e_k : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg j) hq_pos.le
  have hc1 : c < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hj)
  have hδ_pos : 0 < δ := div_pos (mul_pos two_pos (Real.rpow_pos_of_pos hL_pos A₀)) hY
  have he_cont : Continuous e_k :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have he_per : ∀ θ : ℝ, e_k (θ + 1) = e_k θ := fun θ => by
    dsimp only [e_k]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((θ + 1 : ℝ) : ℂ) * (k : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he_per_sub : ∀ θ : ℝ, e_k (θ - 1) = e_k θ := fun θ => by
    have := he_per (θ - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  -- Rewrite the RHS as `∫ θ in (c - δ)..(c + δ), e_k θ`.
  have hrhs : (1 / (Y : ℂ)) *
      ∫ ω in (-2 * L_val ^ A₀)..(2 * L_val ^ A₀),
        Complex.exp (2 * Real.pi * Complex.I *
          ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) * (k : ℂ)) =
      ∫ θ in (c - δ)..(c + δ), e_k θ := by
    have hcongr : (∫ ω in (-2 * L_val ^ A₀)..(2 * L_val ^ A₀),
          Complex.exp (2 * Real.pi * Complex.I *
            ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) * (k : ℂ))) =
        ∫ ω in (-2 * L_val ^ A₀)..(2 * L_val ^ A₀), e_k (c + ω / Y) := by
      refine intervalIntegral.integral_congr fun ω _ => ?_
      dsimp only [e_k, c]; push_cast; rfl
    rw [hcongr, intervalIntegral.integral_comp_div (f := fun x => e_k (c + x)) hY.ne',
      intervalIntegral.integral_comp_add_left (f := e_k) c, Complex.real_smul]
    have hlo : c + -2 * L_val ^ A₀ / Y = c - δ := by dsimp only [δ]; ring
    have hhi : c + 2 * L_val ^ A₀ / Y = c + δ := rfl
    rw [hlo, hhi, ← mul_assoc, one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hY.ne'), one_mul]
  rw [hrhs]
  change ∫ θ in majorArc L_val A₀ Y q j, e_k θ = ∫ θ in (c - δ)..(c + δ), e_k θ
  -- Three geometric cases depending on whether `[c - δ, c + δ]` wraps around `0` or `1`.
  by_cases h1 : c < δ
  · have hset : majorArc L_val A₀ Y q j = Set.Icc 0 (c + δ) ∪ Set.Ico (c + 1 - δ) 1 := by
      ext θ
      rw [mem_majorArc_iff_abs hq hj hδ_half]
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ico]
      change (0 ≤ θ ∧ θ < 1) ∧ (|θ - c| ≤ δ ∨ |θ - 1 - c| ≤ δ ∨ |θ + 1 - c| ≤ δ) ↔ _
      constructor
      · rintro ⟨⟨hθ0, hθ1⟩, h | h | h⟩
        · left; exact ⟨hθ0, by linarith [(abs_le.mp h).2]⟩
        · right; exact ⟨by linarith [(abs_le.mp h).1], hθ1⟩
        · exfalso; linarith [(abs_le.mp h).2, h1, hδ_half]
      · rintro (⟨hθ0, hθle⟩ | ⟨hθge, hθ1⟩)
        · refine ⟨⟨hθ0, by linarith⟩, Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · refine ⟨⟨by linarith, hθ1⟩, Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))⟩
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (c + δ)) (Set.Ico (c + 1 - δ) 1) := by
      rw [Set.disjoint_left]
      intro θ hθ1 hθ2; linarith [hθ1.2, hθ2.1, hδ_half]
    rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ico
      (he_cont.continuousOn.integrableOn_Icc)
      (he_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self),
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ c + δ),
      ← intervalIntegral.integral_of_le (by linarith : c + 1 - δ ≤ 1)]
    have hshift : (∫ θ in (c + 1 - δ)..1, e_k θ) = ∫ u in (c - δ)..0, e_k u := by
      have := intervalIntegral.integral_comp_add_right e_k (1 : ℝ) (a := c - δ) (b := 0)
      simp_rw [he_per] at this
      have ha : c - δ + 1 = c + 1 - δ := by ring
      have hb : (0 : ℝ) + 1 = 1 := zero_add 1
      rw [ha, hb] at this
      exact this.symm
    rw [hshift, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (he_cont.intervalIntegrable _ _) (he_cont.intervalIntegrable _ _)
  · push Not at h1
    by_cases h2 : c ≤ 1 - δ
    · have hae : (majorArc L_val A₀ Y q j : Set ℝ) =ᵐ[volume] Set.Ioc (c - δ) (c + δ) := by
        have hsub1 : Set.Ioo (c - δ) (c + δ) ⊆ majorArc L_val A₀ Y q j := by
          intro θ hθ
          rw [mem_majorArc_iff_abs hq hj hδ_half]
          refine ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
            Or.inl (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)⟩
        have hsub2 : majorArc L_val A₀ Y q j ⊆ Set.Icc (c - δ) (c + δ) ∪ ({0} : Set ℝ) := by
          intro θ hθ
          rw [mem_majorArc_iff_abs hq hj hδ_half] at hθ
          rcases hθ with ⟨⟨hθ0, hθ1⟩, h | h | h⟩
          · left; exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
          · exfalso; linarith [(abs_le.mp h).1, h1]
          · right; exact Set.mem_singleton_iff.mpr (by linarith [(abs_le.mp h).2, h2])
        filter_upwards [volume.ae_ne (c - δ), volume.ae_ne (c + δ), volume.ae_ne (0 : ℝ)] with θ hne1 hne2 hne0
        simp only [eq_iff_iff]
        constructor
        · intro hθ
          rcases hsub2 hθ with hIcc | hzero
          · exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hne1), hIcc.2⟩
          · exact absurd (Set.mem_singleton_iff.mp hzero) hne0
        · intro hIoc
          exact hsub1 ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne2⟩
      rw [MeasureTheory.setIntegral_congr_set hae,
        ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ)]
    · push Not at h2
      have hset : majorArc L_val A₀ Y q j = Set.Ico (c - δ) 1 ∪ Set.Icc 0 (c + δ - 1) := by
        ext θ
        rw [mem_majorArc_iff_abs hq hj hδ_half]
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ico]
        change (0 ≤ θ ∧ θ < 1) ∧ (|θ - c| ≤ δ ∨ |θ - 1 - c| ≤ δ ∨ |θ + 1 - c| ≤ δ) ↔ _
        constructor
        · rintro ⟨⟨hθ0, hθ1⟩, h | h | h⟩
          · left; exact ⟨by linarith [(abs_le.mp h).1], hθ1⟩
          · exfalso; linarith [(abs_le.mp h).1, h2, hδ_half]
          · right; exact ⟨hθ0, by linarith [(abs_le.mp h).2]⟩
        · rintro (⟨hθge, hθ1⟩ | ⟨hθ0, hθle⟩)
          · refine ⟨⟨by linarith, hθ1⟩, Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
          · refine ⟨⟨hθ0, by linarith⟩, Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))⟩
      have hdisj : Disjoint (Set.Ico (c - δ) 1) (Set.Icc (0 : ℝ) (c + δ - 1)) := by
        rw [Set.disjoint_left]
        intro θ hθ1 hθ2; linarith [hθ1.1, hθ2.2, hδ_half]
      rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Icc
        (he_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
        (he_cont.continuousOn.integrableOn_Icc),
        MeasureTheory.integral_Ico_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ 1),
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ c + δ - 1)]
      have hshift : (∫ θ in (0 : ℝ)..(c + δ - 1), e_k θ) = ∫ u in (1 : ℝ)..(c + δ), e_k u := by
        have := intervalIntegral.integral_comp_sub_right e_k (1 : ℝ) (a := 1) (b := c + δ)
        simp_rw [he_per_sub] at this
        have ha : (1 : ℝ) - 1 = 0 := sub_self 1
        rw [ha] at this
        exact this.symm
      rw [hshift]
      exact intervalIntegral.integral_add_adjacent_intervals
        (he_cont.intervalIntegrable _ _) (he_cont.intervalIntegrable _ _)

/-- Exact disjoint decomposition of `H_maj` over all major arcs `(q, j)` (`4 * L^{3 A₀} < Y`). -/
theorem H_maj_eq_sum_arc_integral {L_val A₀ Y : ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 0 < Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) :
    H_maj L_val A₀ Y ψ₁ t_tilde a b =
      ∑ q ∈ Finset.Icc 1 ⌊L_val ^ A₀⌋₊,
        ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
          (1 / (Y : ℂ)) *
            ∫ ω in (-2 * L_val ^ A₀)..(2 * L_val ^ A₀),
              (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
                  ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ))) := by
  unfold H_maj
  set k : ℤ := t_tilde - b + a
  have hk_cast : ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) = (k : ℂ) := by dsimp only [k]; push_cast; ring
  simp_rw [hk_cast]
  have hL_pos : 0 < L_val := by linarith
  have hLA_ge1 : 1 ≤ L_val ^ A₀ := Real.one_le_rpow hL hA₀
  have hpow3 : L_val ^ (3 * A₀) = (L_val ^ A₀) ^ 3 := by
    rw [mul_comm (3 : ℝ) A₀, Real.rpow_mul hL_pos.le, (rpow_threeR _).symm]
  have hδ_half : 2 * L_val ^ A₀ / Y < 1 / 2 := by
    rw [div_lt_div_iff₀ hY two_pos]
    have h1 : L_val ^ A₀ ≤ (L_val ^ A₀) ^ 2 := by nlinarith
    have h2 : (L_val ^ A₀) ^ 2 ≤ (L_val ^ A₀) ^ 3 := by nlinarith
    linarith [hpow3, hsep]
  let f : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hf_int_Ico : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsub_arc : ∀ q j, majorArc L_val A₀ Y q j ⊆ Set.Ico (0 : ℝ) 1 := fun _ _ _ h => h.1
  have hint_union : ∫ θ in majorArcs L_val A₀ Y, f θ =
      ∑ q ∈ Finset.Icc 1 ⌊L_val ^ A₀⌋₊,
        ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
          ∫ θ in majorArc L_val A₀ Y q j, f θ := by
    unfold majorArcs
    rw [MeasureTheory.integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [MeasureTheory.integral_biUnion_finset]
      · intro j _; exact measurableSet_majorArc L_val A₀ Y q j
      · intro j₁ hj₁ j₂ hj₂ hne
        exact majorArcs_disjoint hL hY hsep hq hj₁ hq hj₂ (fun h => hne (Prod.mk.inj h).2)
      · intro j _; exact hf_int_Ico.mono_set (hsub_arc q j)
    · intro q _
      exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_majorArc L_val A₀ Y q j
    · intro q₁ hq₁ q₂ hq₂ hne
      simp only [Function.onFun, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      intro j₂ hj₂ j₁ hj₁
      exact majorArcs_disjoint hL hY hsep hq₁ hj₁ hq₂ hj₂ (fun h => hne (Prod.mk.inj h).1)
    · intro q _
      refine hf_int_Ico.mono_set ?_
      intro θ hθ
      simp only [Set.mem_iUnion] at hθ
      obtain ⟨j, _, hmem⟩ := hθ
      exact hmem.1
  change (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) * (∫ θ in majorArcs L_val A₀ Y, f θ) = _
  rw [hint_union, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hj_lt : j < q := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  rw [integral_majorArc_exp_eq hq1 hj_lt hY hL_pos hδ_half k]
  rw [← mul_assoc, mul_comm (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) (1 / (Y : ℂ)), mul_assoc,
    ← intervalIntegral.integral_const_mul]

/-- Split `q = c * c'` into its `N`-radical part `c` (`rad(c) ∣ N`) and `N`-coprime part `c'`
(`Nat.Coprime c' N`), with Bézout decomposition `j / q = j₁ / c + j₂ / c'`. -/
lemma exists_rad_dvd_coprime_split {q N : ℕ} (hq : 1 ≤ q) (j : ℤ) :
    ∃ (c c' : ℕ) (j₁ j₂ : ℤ),
      1 ≤ c ∧ 1 ≤ c' ∧ q = c * c' ∧
      (∀ p, p.Prime → p ∣ c → p ∣ N) ∧
      Nat.Coprime c' N ∧
      (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ) := by
  have hq0 : q ≠ 0 := by omega
  let c : ℕ := ∏ p ∈ q.primeFactors.filter (· ∣ N), p ^ (q.factorization p)
  let c' : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ N), p ^ (q.factorization p)
  have hprod : c * c' = q := by
    dsimp only [c, c']
    rw [Finset.prod_filter_mul_prod_filter_not]
    have hsupp : q.primeFactors = q.factorization.support := (Nat.support_factorization q).symm
    rw [hsupp]
    exact Nat.prod_factorization_pow_eq_self hq0
  have hc1 : 1 ≤ c := by
    by_contra h0; push Not at h0
    have : c = 0 := by omega
    rw [this, zero_mul] at hprod; omega
  have hc'1 : 1 ≤ c' := by
    by_contra h0; push Not at h0
    have : c' = 0 := by omega
    rw [this, mul_zero] at hprod; omega
  have hrad : ∀ p, p.Prime → p ∣ c → p ∣ N := by
    intro p hp hpc
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpc
    have hr_mem := Finset.mem_filter.mp hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem.1
    have hpr' : p ∣ r := hp.prime.dvd_of_dvd_pow hpr
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr'
    rw [heq]; exact hr_mem.2
  have hc'_not_dvd : ∀ p, p.Prime → p ∣ c' → ¬ p ∣ N := by
    intro p hp hpc'
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpc'
    have hr_mem := Finset.mem_filter.mp hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem.1
    have hpr' : p ∣ r := hp.prime.dvd_of_dvd_pow hpr
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp hpr'
    rw [heq]; exact hr_mem.2
  have hcop_N : Nat.Coprime c' N := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd c' N).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    exact hc'_not_dvd p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
      (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
  have hcop_cc' : Nat.Coprime c c' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd c c').minFac
    have hp : p.Prime := Nat.minFac_prime hne
    exact hc'_not_dvd p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
      (hrad p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)))
  have hbez := Nat.gcd_eq_gcd_ab c c'
  rw [hcop_cc'.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨c, c', j * Nat.gcdB c c', j * Nat.gcdA c c', hc1, hc'1, hprod.symm, hrad, hcop_N, ?_⟩
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc'0 : (c' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hprod, Nat.cast_mul, div_add_div _ _ hc0 hc'0]
  have hbezC : (1 : ℂ) = (c : ℂ) * (Nat.gcdA c c' : ℂ) + (c' : ℂ) * (Nat.gcdB c c' : ℂ) := by
    exact_mod_cast hbez
  congr 1
  push_cast
  calc (j : ℂ) = (j : ℂ) * 1 := (mul_one _).symm
    _ = (j : ℂ) * ((c : ℂ) * (Nat.gcdA c c' : ℂ) + (c' : ℂ) * (Nat.gcdB c c' : ℂ)) := by rw [hbezC]
    _ = ((j : ℂ) * (Nat.gcdB c c' : ℂ)) * (c' : ℂ) + (c : ℂ) * ((j : ℂ) * (Nat.gcdA c c' : ℂ)) := by ring

/-- Gauss-type Fourier coefficient expanding `e(j * a / q)` over `DirichletCharacter ℂ q`. -/
noncomputable def gaussCharCoeff (q : ℕ) [NeZero q] (j : ℤ)
    (ϑ : DirichletCharacter ℂ q) : ℂ :=
  (1 / (Nat.totient q : ℂ)) *
    ∑ x : (ZMod q)ˣ,
      starRingEnd ℂ (ϑ (x : ZMod q)) *
        Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ))

lemma norm_gaussCharCoeff_le_one (q : ℕ) [NeZero q] (j : ℤ)
    (ϑ : DirichletCharacter ℂ q) :
    ‖gaussCharCoeff q j ϑ‖ ≤ 1 := by
  unfold gaussCharCoeff
  have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ x : (ZMod q)ˣ,
          starRingEnd ℂ (ϑ (x : ZMod q)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ))‖ ≤
        (Nat.totient q : ℝ) := by
    calc ‖∑ x : (ZMod q)ˣ,
            starRingEnd ℂ (ϑ (x : ZMod q)) *
              Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ))‖
        ≤ ∑ x : (ZMod q)ˣ,
            ‖starRingEnd ℂ (ϑ (x : ZMod q)) *
              Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x : (ZMod q)ˣ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, Complex.norm_conj]
            have hexp : ‖Complex.exp (2 * Real.pi * Complex.I *
                ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ))‖ = 1 := by
              have harg : 2 * (Real.pi : ℂ) * Complex.I *
                  ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ) =
                  (((2 * Real.pi * (j : ℝ) * ((x : ZMod q).val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, mul_one]
            exact DirichletCharacter.norm_le_one ϑ _
      _ = (Fintype.card (ZMod q)ˣ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = (Nat.totient q : ℝ) := by rw [ZMod.card_units_eq_totient]
  calc (Nat.totient q : ℝ)⁻¹ * _
      ≤ (Nat.totient q : ℝ)⁻¹ * (Nat.totient q : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr htot_pos.le)
    _ = 1 := inv_mul_cancel₀ htot_pos.ne'

/-- Exact character expansion of `e(j * a / q)` for `Nat.Coprime a q`. -/
lemma exp_rat_eq_sum_dirichletChar {q : ℕ} [NeZero q] (j : ℤ) {a : ℕ} (ha : Nat.Coprime a q) :
    Complex.exp (2 * Real.pi * Complex.I * ((j * (a : ℤ)) : ℂ) / (q : ℂ)) =
      ∑ ϑ : DirichletCharacter ℂ q, ϑ a * gaussCharCoeff q j ϑ := by
  unfold gaussCharCoeff
  have htot0 : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hswap :
      ∑ ϑ : DirichletCharacter ℂ q,
        ϑ a * ((1 / (Nat.totient q : ℂ)) *
          ∑ x : (ZMod q)ˣ,
            starRingEnd ℂ (ϑ (x : ZMod q)) *
              Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ))) =
      (1 / (Nat.totient q : ℂ)) *
        ∑ x : (ZMod q)ˣ,
          (∑ ϑ : DirichletCharacter ℂ q, ϑ a * starRingEnd ℂ (ϑ (x : ZMod q))) *
            Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ)) := by
    calc ∑ ϑ : DirichletCharacter ℂ q,
            ϑ a * ((1 / (Nat.totient q : ℂ)) *
              ∑ x : (ZMod q)ˣ,
                starRingEnd ℂ (ϑ (x : ZMod q)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ)))
        = ∑ ϑ : DirichletCharacter ℂ q,
            (1 / (Nat.totient q : ℂ)) *
              ∑ x : (ZMod q)ˣ,
                (ϑ a * starRingEnd ℂ (ϑ (x : ZMod q))) *
                  Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ)) := by
            refine Finset.sum_congr rfl fun ϑ _ => ?_
            rw [← mul_assoc, mul_comm (ϑ a), mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      _ = (1 / (Nat.totient q : ℂ)) *
            ∑ ϑ : DirichletCharacter ℂ q,
              ∑ x : (ZMod q)ˣ,
                (ϑ a * starRingEnd ℂ (ϑ (x : ZMod q))) *
                  Complex.exp (2 * Real.pi * Complex.I * ((j * ((x : ZMod q).val : ℤ)) : ℂ) / (q : ℂ)) :=
            (Finset.mul_sum _ _ _).symm
      _ = _ := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  rw [hswap]
  have hinner : ∀ x : (ZMod q)ˣ,
      (∑ ϑ : DirichletCharacter ℂ q, ϑ a * starRingEnd ℂ (ϑ (x : ZMod q))) =
        if x = ZMod.unitOfCoprime a ha then (Nat.totient q : ℂ) else 0 := by
    intro x
    have hxval : ((x : ZMod q).val : ZMod q) = (x : ZMod q) := ZMod.natCast_zmod_val _
    have hcop_x : Nat.Coprime (x : ZMod q).val q := by
      apply (ZMod.isUnit_iff_coprime _ _).mp; rw [hxval]; exact x.isUnit
    have heq_s : ∑ ϑ : DirichletCharacter ℂ q, ϑ a * starRingEnd ℂ (ϑ (x : ZMod q)) =
        ∑ ϑ : DirichletCharacter ℂ q, ϑ a * starRingEnd ℂ (ϑ ((x : ZMod q).val : ZMod q)) := by
      simp_rw [hxval]
    rw [heq_s, dirichletChar_orthogonality a (x : ZMod q).val]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext; rw [ZMod.coe_unitOfCoprime, h.2.2, hxval]
    · subst h; refine ⟨ha, hcop_x, ?_⟩; rw [hxval, ZMod.coe_unitOfCoprime]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (ZMod.unitOfCoprime a ha)]
  · simp only [↓reduceIte, ← mul_assoc, one_div_mul_cancel htot0, one_mul]
    have hzm : ((((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q).val : ℤ) : ZMod q) =
        ((a : ℤ) : ZMod q) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime, Int.cast_natCast]
    have hdvd : (q : ℤ) ∣ (a : ℤ) - (((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q).val : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hzm
    obtain ⟨m, hm⟩ := hdvd
    have heqZ : (a : ℤ) = (((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q).val : ℤ) + (q : ℤ) * m := by
      linarith
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (a : ℂ) / (q : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) *
          ((((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℂ) / (q : ℂ) +
        ((j * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have heqC : (a : ℂ) =
          ((((ZMod.unitOfCoprime a ha : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℂ) + (q : ℂ) * (m : ℂ) := by
        exact_mod_cast heqZ
      rw [heqC]; push_cast
      rw [mul_add, add_div,
        show 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * ((q : ℂ) * (m : ℂ)) =
          ((j : ℂ) * (m : ℂ) * (2 * Real.pi * Complex.I)) * (q : ℂ) by ring,
        mul_div_cancel_right₀ _ hq0]
    simp only [Int.cast_natCast] at harg ⊢
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro x _ hne; rw [ite_eq_right hne, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Bounded-fiber bilinear count: for fixed `a, b` coprime to `N`, the number of 4-tuples
`(m, r, n, s) ∈ (M, M']^2 × (N₀, N₀']^2` with `N ∣ b m n - a r s` is at most
`20 * N * (1 + log(4 N)) ^ 3`. -/
lemma bounded_fiber_bilinear_count {N M M' N₀ N₀' a b : ℕ}
    (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N) (haN : Nat.Coprime a N) (hbN : Nat.Coprime b N) :
    ∑ m ∈ Finset.Ioc M M', ∑ r ∈ Finset.Ioc M M',
      ∑ n ∈ Finset.Ioc N₀ N₀', ∑ s ∈ Finset.Ioc N₀ N₀',
        (if (N : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0) ≤
      20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by
  set X : ℕ := M * N₀
  have hX1 : 1 ≤ X := Nat.mul_pos hM hN₀
  have hN1 : 1 ≤ N := hX1.trans hMN_le
  have hN_pos : 0 < N := by omega
  set S : Finset ℕ := Finset.Ioc X (4 * X)
  -- Inject matching 4-tuples `(m, r, n, s)` into `{(u, v, m, r) | u, v ∈ S, N ∣ b u - a v, m ∣ u, r ∣ v}`.
  set LHS_set := ((Finset.Ioc M M' ×ˢ Finset.Ioc M M') ×ˢ (Finset.Ioc N₀ N₀' ×ˢ Finset.Ioc N₀ N₀')).filter
    (fun t => (N : ℤ) ∣ (b : ℤ) * t.1.1 * t.2.1 - (a : ℤ) * t.1.2 * t.2.2)
  set RHS_set := ((S ×ˢ S).filter (fun uv => (N : ℤ) ∣ (b : ℤ) * uv.1 - (a : ℤ) * uv.2)).sigma
    (fun uv => uv.1.divisors ×ˢ uv.2.divisors)
  have hcard_le_nat : LHS_set.card ≤ RHS_set.card := by
    let f : (ℕ × ℕ) × (ℕ × ℕ) → Σ _ : ℕ × ℕ, ℕ × ℕ := fun t =>
      ⟨(t.1.1 * t.2.1, t.1.2 * t.2.2), (t.1.1, t.1.2)⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, LHS_set, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at ht
      rcases ht with ⟨⟨⟨⟨hm_lo, hm_hi⟩, ⟨hr_lo, hr_hi⟩⟩, ⟨⟨hn_lo, hn_hi⟩, ⟨hs_lo, hs_hi⟩⟩⟩, hdvd⟩
      have hu_lo : X < t.1.1 * t.2.1 := Nat.mul_lt_mul'' hm_lo hn_lo
      have hu_hi : t.1.1 * t.2.1 ≤ 4 * X := by
        calc t.1.1 * t.2.1 ≤ (2 * M) * (2 * N₀) :=
              Nat.mul_le_mul (hm_hi.trans hM') (hn_hi.trans hN₀')
          _ = 4 * X := by dsimp only [X]; ring
      have hv_lo : X < t.1.2 * t.2.2 := Nat.mul_lt_mul'' hr_lo hs_lo
      have hv_hi : t.1.2 * t.2.2 ≤ 4 * X := by
        calc t.1.2 * t.2.2 ≤ (2 * M) * (2 * N₀) :=
              Nat.mul_le_mul (hr_hi.trans hM') (hs_hi.trans hN₀')
          _ = 4 * X := by dsimp only [X]; ring
      have hu_ne : t.1.1 * t.2.1 ≠ 0 := by omega
      have hv_ne : t.1.2 * t.2.2 ≠ 0 := by omega
      simp only [Finset.mem_coe, RHS_set, f, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
        S, Finset.mem_Ioc, Nat.mem_divisors]
      refine ⟨⟨⟨⟨hu_lo, hu_hi⟩, ⟨hv_lo, hv_hi⟩⟩, ?_⟩, ⟨⟨t.2.1, rfl⟩, hu_ne⟩, ⟨⟨t.2.2, rfl⟩, hv_ne⟩⟩
      simpa only [Nat.cast_mul, mul_assoc] using hdvd
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, LHS_set, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at ht₁ ht₂
      simp only [f, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨⟨hu_eq, hv_eq⟩, ⟨hm_eq, hr_eq⟩⟩
      have hm1_pos : 0 < t₁.1.1 := by omega
      have hr1_pos : 0 < t₁.1.2 := by omega
      have hn_eq : t₁.2.1 = t₂.2.1 := Nat.eq_of_mul_eq_mul_left hm1_pos (hm_eq ▸ hu_eq)
      have hs_eq : t₁.2.2 = t₂.2.2 := Nat.eq_of_mul_eq_mul_left hr1_pos (hr_eq ▸ hv_eq)
      rcases t₁ with ⟨⟨m₁, r₁⟩, ⟨n₁, s₁⟩⟩
      rcases t₂ with ⟨⟨m₂, r₂⟩, ⟨n₂, s₂⟩⟩
      simp only at hm_eq hr_eq hn_eq hs_eq
      subst hm_eq hr_eq hn_eq hs_eq; rfl
  have hlhs_eq :
      (∑ m ∈ Finset.Ioc M M', ∑ r ∈ Finset.Ioc M M',
        ∑ n ∈ Finset.Ioc N₀ N₀', ∑ s ∈ Finset.Ioc N₀ N₀',
          (if (N : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0)) =
      (LHS_set.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
  have hrhs_eq :
      (RHS_set.card : ℝ) =
      ∑ u ∈ S, ∑ v ∈ S,
        if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then
          (u.divisors.card : ℝ) * (v.divisors.card : ℝ) else 0 := by
    simp only [RHS_set, Finset.card_sigma, Finset.card_product, Nat.cast_sum,
      Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp only [Nat.cast_mul, Nat.cast_zero]
  -- Bound the fiber size in `v` for fixed `u` (and in `u` for fixed `v`) by `5`.
  have hfiber_v : ∀ u ∈ S,
      (S.filter (fun v : ℕ => (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ))).card ≤ 5 := by
    intro u _
    set F := S.filter (fun v : ℕ => (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ))
    have hinj : Set.InjOn (fun v => v / N) (↑F : Set ℕ) := by
      intro v₁ hv₁ v₂ hv₂ hdiv
      simp only [Finset.mem_coe, F, Finset.mem_filter] at hv₁ hv₂
      have hdiff : (N : ℤ) ∣ (a : ℤ) * ((v₁ : ℤ) - (v₂ : ℤ)) := by
        have := Int.dvd_sub hv₂.2 hv₁.2
        have halg : (b : ℤ) * (u : ℤ) - (a : ℤ) * (v₂ : ℤ) - ((b : ℤ) * (u : ℤ) - (a : ℤ) * (v₁ : ℤ)) =
            (a : ℤ) * ((v₁ : ℤ) - (v₂ : ℤ)) := by ring
        rwa [halg] at this
      have hcopZ : IsCoprime (N : ℤ) (a : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]; exact haN.symm
      have hNdvd : (N : ℤ) ∣ (v₁ : ℤ) - (v₂ : ℤ) := hcopZ.dvd_of_dvd_mul_left hdiff
      have hmod : v₁ % N = v₂ % N := by
        have hzm : (v₁ : ZMod N) = (v₂ : ZMod N) := by
          exact_mod_cast ((ZMod.intCast_eq_intCast_iff_dvd_sub (v₂ : ℤ) (v₁ : ℤ) N).mpr hNdvd).symm
        exact (ZMod.natCast_eq_natCast_iff v₁ v₂ N).mp hzm
      dsimp only at hdiv
      rw [← Nat.div_add_mod v₁ N, ← Nat.div_add_mod v₂ N, hdiv, hmod]
    have hmaps : F.image (fun v => v / N) ⊆ Finset.range 5 := by
      intro k hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      simp only [F, S, Finset.mem_filter, Finset.mem_Ioc] at hv
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hN_pos).mpr (by omega)
    calc F.card = (F.image (fun v => v / N)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 5).card := Finset.card_le_card hmaps
      _ = 5 := Finset.card_range 5
  have hfiber_u : ∀ v ∈ S,
      (S.filter (fun u : ℕ => (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ))).card ≤ 5 := by
    intro v _
    set F := S.filter (fun u : ℕ => (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ))
    have hinj : Set.InjOn (fun u => u / N) (↑F : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hdiv
      simp only [Finset.mem_coe, F, Finset.mem_filter] at hu₁ hu₂
      have hdiff : (N : ℤ) ∣ (b : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) := by
        have := Int.dvd_sub hu₁.2 hu₂.2
        have halg : (b : ℤ) * (u₁ : ℤ) - (a : ℤ) * (v : ℤ) - ((b : ℤ) * (u₂ : ℤ) - (a : ℤ) * (v : ℤ)) =
            (b : ℤ) * ((u₁ : ℤ) - (u₂ : ℤ)) := by ring
        rwa [halg] at this
      have hcopZ : IsCoprime (N : ℤ) (b : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]; exact hbN.symm
      have hNdvd : (N : ℤ) ∣ (u₁ : ℤ) - (u₂ : ℤ) := hcopZ.dvd_of_dvd_mul_left hdiff
      have hmod : u₁ % N = u₂ % N := by
        have hzm : (u₁ : ZMod N) = (u₂ : ZMod N) := by
          exact_mod_cast ((ZMod.intCast_eq_intCast_iff_dvd_sub (u₂ : ℤ) (u₁ : ℤ) N).mpr hNdvd).symm
        exact (ZMod.natCast_eq_natCast_iff u₁ u₂ N).mp hzm
      dsimp only at hdiv
      rw [← Nat.div_add_mod u₁ N, ← Nat.div_add_mod u₂ N, hdiv, hmod]
    have hmaps : F.image (fun u => u / N) ⊆ Finset.range 5 := by
      intro k hk
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
      simp only [F, S, Finset.mem_filter, Finset.mem_Ioc] at hu
      rw [Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hN_pos).mpr (by omega)
    calc F.card = (F.image (fun u => u / N)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 5).card := Finset.card_le_card hmaps
      _ = 5 := Finset.card_range 5
  have ham :
      (∑ u ∈ S, ∑ v ∈ S,
        if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then
          (u.divisors.card : ℝ) * (v.divisors.card : ℝ) else 0) ≤
      5 * ∑ u ∈ S, (u.divisors.card : ℝ) ^ 2 := by
    have h1 :
        (∑ u ∈ S, ∑ v ∈ S,
          if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then
            (u.divisors.card : ℝ) * (v.divisors.card : ℝ) else 0) ≤
        ∑ u ∈ S, ∑ v ∈ S,
          ((if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (u.divisors.card : ℝ) ^ 2 / 2 else 0) +
           (if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (v.divisors.card : ℝ) ^ 2 / 2 else 0)) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · nlinarith [sq_nonneg ((u.divisors.card : ℝ) - (v.divisors.card : ℝ))]
      · rw [add_zero]
    have hpart1 :
        (∑ u ∈ S, ∑ v ∈ S,
          if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (u.divisors.card : ℝ) ^ 2 / 2 else 0) ≤
        (5 / 2 : ℝ) * ∑ u ∈ S, (u.divisors.card : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((S.filter (fun v : ℕ => (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ))).card : ℝ) ≤ 5 := by
        exact_mod_cast hfiber_v u hu
      have hsq_nn : 0 ≤ (u.divisors.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hpart2 :
        (∑ u ∈ S, ∑ v ∈ S,
          if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (v.divisors.card : ℝ) ^ 2 / 2 else 0) ≤
        (5 / 2 : ℝ) * ∑ v ∈ S, (v.divisors.card : ℝ) ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((S.filter (fun u : ℕ => (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ))).card : ℝ) ≤ 5 := by
        exact_mod_cast hfiber_u v hv
      have hsq_nn : 0 ≤ (v.divisors.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have hsplit :
        (∑ u ∈ S, ∑ v ∈ S,
          ((if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (u.divisors.card : ℝ) ^ 2 / 2 else 0) +
           (if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (v.divisors.card : ℝ) ^ 2 / 2 else 0))) =
        (∑ u ∈ S, ∑ v ∈ S,
          if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (u.divisors.card : ℝ) ^ 2 / 2 else 0) +
        (∑ u ∈ S, ∑ v ∈ S,
          if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then (v.divisors.card : ℝ) ^ 2 / 2 else 0) := by
      simp_rw [Finset.sum_add_distrib]
    linarith
  have hS_sub : S ⊆ Finset.Icc 1 (4 * X) := fun u hu => by
    simp only [S, Finset.mem_Ioc, Finset.mem_Icc] at hu ⊢; omega
  have hlog_le : 1 + Real.log ((4 * X : ℕ) : ℝ) ≤ 1 + Real.log (4 * (N : ℝ)) := by
    have h4X_pos : (0 : ℝ) < ((4 * X : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4 * X by omega)
    have h4X_le : ((4 * X : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 4 hMN_le)
    linarith [Real.log_le_log h4X_pos h4X_le]
  have hlog_nn : 0 ≤ 1 + Real.log ((4 * X : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((4 * X : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4 * X by omega)
    linarith [Real.log_nonneg this]
  calc ∑ m ∈ Finset.Ioc M M', ∑ r ∈ Finset.Ioc M M',
        ∑ n ∈ Finset.Ioc N₀ N₀', ∑ s ∈ Finset.Ioc N₀ N₀',
          (if (N : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0)
      = (LHS_set.card : ℝ) := hlhs_eq
    _ ≤ (RHS_set.card : ℝ) := by exact_mod_cast hcard_le_nat
    _ = ∑ u ∈ S, ∑ v ∈ S,
          if (N : ℤ) ∣ (b : ℤ) * (u : ℤ) - (a : ℤ) * (v : ℤ) then
            (u.divisors.card : ℝ) * (v.divisors.card : ℝ) else 0 := hrhs_eq
    _ ≤ 5 * ∑ u ∈ S, (u.divisors.card : ℝ) ^ 2 := ham
    _ ≤ 5 * ∑ u ∈ Finset.Icc 1 (4 * X), (u.divisors.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => sq_nonneg _) (nn_ofNat 5)
    _ ≤ 5 * (((4 * X : ℕ) : ℝ) * (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left (sum_divisors_sq_le (4 * X)) (nn_ofNat 5)
    _ ≤ 5 * ((4 * (N : ℝ)) * (1 + Real.log (4 * (N : ℝ))) ^ 3) := by
        have h4X_le : ((4 * X : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
          exact_mod_cast (Nat.mul_le_mul_left 4 hMN_le)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h4X_le (pow_le_pow_left₀ hlog_nn hlog_le 3)
            (pow_nonneg hlog_nn 3) (mul_nonneg (nn_ofNat 4) (Nat.cast_nonneg N)))
          (nn_ofNat 5)
    _ = 20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by ring

/-- Coprime-filtered variant of `bounded_fiber_bilinear_count`. -/
private lemma bounded_fiber_bilinear_count_coprime {N M M' N₀ N₀' a b : ℕ}
    (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N) (haN : Nat.Coprime a N) (hbN : Nat.Coprime b N) :
    ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
    ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
    ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
    ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
      (if (N : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0) ≤
      20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by
  refine le_trans ?_ (bounded_fiber_bilinear_count hM hM' hN₀ hN₀' hMN_le haN hbN)
  have hterm_nn : ∀ m r n s : ℕ,
      (0 : ℝ) ≤ if (N : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s then (1 : ℝ) else 0 := fun _ _ _ _ => by
    split_ifs <;> [exact zero_le_one; exact le_rfl]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hterm_nn _ _ _ _).trans ?_
  refine Finset.sum_le_sum fun _ _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hterm_nn _ _ _ _).trans ?_
  refine Finset.sum_le_sum fun _ _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => hterm_nn _ _ _ _).trans ?_
  exact Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hterm_nn _ _ _ _

/-- Products of primes from windows `i ≠ 0`, representing the cofactor `b' = a / p₀`. -/
noncomputable def restProducts {k : ℕ} (hk : 0 < k) (cfg : WindowConfig k) (N : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i : Fin k =>
    if i = ⟨0, hk⟩ then ({1} : Finset ℕ) else cfg.primeWindow N i)).image
      (fun r => ∏ i : Fin k, r i)

/-- Dyadic prime block `P_set d = {p ∈ P_0(N) : 2^d ≤ p < 2 * 2^d}`. -/
noncomputable def dyadicPrimeSet {k : ℕ} (hk : 0 < k) (cfg : WindowConfig k) (N d : ℕ) :
    Finset ℕ :=
  (cfg.primeWindow N ⟨0, hk⟩).filter (fun p => 2 ^ d ≤ p ∧ p < 2 * 2 ^ d)

/-- Complementary cofactor set `B'_set d = {b' ∈ restProducts : Y / (2 * 2^d) ≤ b' ≤ 4Y / 2^d}`. -/
noncomputable def dyadicRestSet {k : ℕ} (hk : 0 < k) (cfg : WindowConfig k) (N : ℕ)
    (Y : ℝ) (d : ℕ) : Finset ℕ :=
  (restProducts hk cfg N).filter
    (fun b' => Y / (2 * ((2 ^ d : ℕ) : ℝ)) ≤ (b' : ℝ) ∧ (b' : ℝ) ≤ 4 * Y / ((2 ^ d : ℕ) : ℝ))

/-- Nonempty dyadic exponent indices `d ∈ [1, ⌊log₂ N⌋]` meeting `cfg.primeWindow N 0`. -/
noncomputable def activeDyadicIndices {k : ℕ} (hk : 0 < k) (cfg : WindowConfig k) (N : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 (Nat.log 2 N)).filter (fun d => (dyadicPrimeSet hk cfg N d).Nonempty)

lemma restProducts_props {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k} {N b' : ℕ}
    (hb' : b' ∈ restProducts hk cfg N) :
    1 ≤ b' ∧ Nat.Coprime b' N ∧
      ∀ p : ℕ, p.Prime → p ∣ b' → ∃ i : Fin k, i ≠ ⟨0, hk⟩ ∧ p ∈ cfg.primeWindow N i := by
  unfold restProducts at hb'
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb'
  rw [Fintype.mem_piFinset] at hr
  have hpos : ∀ i : Fin k, 1 ≤ r i := fun i => by
    have hi := hr i
    split_ifs at hi with h0
    · rw [Finset.mem_singleton.mp hi]
    · exact ((WindowConfig.mem_primeWindow_iff cfg N i).mp hi).1.one_le
  have hcop : Nat.Coprime (∏ i : Fin k, r i) N := by
    refine Nat.coprime_prod_left_iff.mpr fun i _ => ?_
    have hi := hr i
    split_ifs at hi with h0
    · rw [Finset.mem_singleton.mp hi]; exact Nat.coprime_one_left N
    · have hpi := (WindowConfig.mem_primeWindow_iff cfg N i).mp hi
      exact hpi.1.coprime_iff_not_dvd.mpr hpi.2.2.2
  refine ⟨Finset.one_le_prod (fun i _ => hpos i), hcop, fun p hp hdvd => ?_⟩
  obtain ⟨i, _, hpri⟩ := (hp.prime.dvd_finsetProd_iff r).mp hdvd
  have hi := hr i
  by_cases h0 : i = ⟨0, hk⟩
  · subst h0
    rw [ite_eq_left rfl, Finset.mem_singleton] at hi
    rw [hi] at hpri
    exact absurd (Nat.eq_one_of_dvd_one hpri) hp.ne_one
  · rw [ite_eq_right h0] at hi
    have hri := (WindowConfig.mem_primeWindow_iff cfg N i).mp hi
    have heq : p = r i := (Nat.prime_dvd_prime_iff_eq hp hri.1).mp hpri
    exact ⟨i, h0, heq ▸ hi⟩

lemma dyadicRestSet_card_mul_le {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k} {N d : ℕ}
    {Y : ℝ} (hY : 0 < Y) :
    ((dyadicRestSet hk cfg N Y d).card : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ 4 * Y := by
  have hP_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := two_pow_posR d
  have hsub : dyadicRestSet hk cfg N Y d ⊆ Finset.Icc 1 ⌊4 * Y / ((2 ^ d : ℕ) : ℝ)⌋₊ := by
    intro b' hb'
    have ⟨hb_rest, _, hb_hi⟩ := Finset.mem_filter.mp hb'
    exact Finset.mem_Icc.mpr ⟨(restProducts_props hb_rest).1, Nat.le_floor hb_hi⟩
  have hcard : ((dyadicRestSet hk cfg N Y d).card : ℝ) ≤ 4 * Y / ((2 ^ d : ℕ) : ℝ) := by
    calc ((dyadicRestSet hk cfg N Y d).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊4 * Y / ((2 ^ d : ℕ) : ℝ)⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊4 * Y / ((2 ^ d : ℕ) : ℝ)⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ 4 * Y / ((2 ^ d : ℕ) : ℝ) := Nat.floor_le (div_nonneg (mul_nonneg (nn_ofNat 4) hY.le) hP_pos.le)
  calc ((dyadicRestSet hk cfg N Y d).card : ℝ) * ((2 ^ d : ℕ) : ℝ)
      ≤ (4 * Y / ((2 ^ d : ℕ) : ℝ)) * ((2 ^ d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hP_pos.le
    _ = 4 * Y := div_mul_cancel₀ _ hP_pos.ne'

lemma activeDyadicIndices_card_le {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k} {N : ℕ}
    (hN2 : 2 ≤ N) :
    ((activeDyadicIndices hk cfg N).card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hcard_nat : (activeDyadicIndices hk cfg N).card ≤ Nat.log 2 N := by
    calc (activeDyadicIndices hk cfg N).card
        ≤ (Finset.Icc 1 (Nat.log 2 N)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.log 2 N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hpow : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos pos_half
    rw [one_div, Real.log_inv] at h1; linarith
  have hlog_le := Real.log_le_log (pow_pos two_pos _) hpow
  rw [Real.log_pow] at hlog_le
  have hnat_le : ((activeDyadicIndices hk cfg N).card : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast hcard_nat
  nlinarith

lemma activeDyadicIndices_props {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k} {N d : ℕ}
    (hd : d ∈ activeDyadicIndices hk cfg N)
    (hwin_le : ∀ p ∈ cfg.primeWindow N ⟨0, hk⟩, p ≤ N) :
    2 ≤ 2 ^ d ∧ 2 ^ d ≤ N ∧
      Real.exp (cfg.lam N ⟨0, hk⟩) ≤ 2 * ((2 ^ d : ℕ) : ℝ) ∧
      (∀ p ∈ dyadicPrimeSet hk cfg N d, p.Prime ∧ 2 ^ d ≤ p ∧ p < 2 * 2 ^ d) := by
  obtain ⟨hd_Icc, ⟨p₀, hp₀⟩⟩ := Finset.mem_filter.mp hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_Icc).1
  obtain ⟨hp₀_win, hp₀_lo, hp₀_hi⟩ := Finset.mem_filter.mp hp₀
  have hp₀_mem := (WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp hp₀_win
  refine ⟨?_, hp₀_lo.trans (hwin_le p₀ hp₀_win), ?_, fun p hp => ?_⟩
  · calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hd1
  · have hlt : (p₀ : ℝ) < 2 * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hp₀_hi
    linarith [hp₀_mem.2.1]
  · obtain ⟨hp_win, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hp
    exact ⟨((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp hp_win).1, hp_lo, hp_hi⟩

/-- Exact dyadic decomposition of sums over `A_Y = cfg.activeProducts N ∩ [Y, 4Y]` for any function
vanishing outside `[Y, 4Y]`. -/
lemma activeProducts_dyadic_sum {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k} {N : ℕ}
    (hsep : cfg.WindowsSeparated N)
    (hwin_le : ∀ p ∈ cfg.primeWindow N ⟨0, hk⟩, p ≤ N)
    {Y : ℝ} (_hY : 0 < Y)
    {F : ℕ → ℂ} (hF_zero : ∀ a : ℕ, ¬ (Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) → F a = 0) :
    ∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y), F a =
      ∑ d ∈ activeDyadicIndices hk cfg N,
        ∑ b' ∈ dyadicRestSet hk cfg N Y d,
          ∑ p ∈ dyadicPrimeSet hk cfg N d, F (p * b') := by
  -- Step 1: Drop the `[Y, 4Y]` filter on `activeProducts N` since `F` vanishes outside `[Y, 4Y]`.
  have hstep1 :
      ∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y), F a =
      ∑ a ∈ cfg.activeProducts N, F a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · exact (hF_zero a h).symm
  -- Step 2: Bijection `activeProducts N ≃ (primeWindow N 0) ×ˢ (restProducts hk cfg N)`.
  have hstep2 :
      ∑ a ∈ cfg.activeProducts N, F a =
      ∑ p ∈ cfg.primeWindow N ⟨0, hk⟩, ∑ b' ∈ restProducts hk cfg N, F (p * b') := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun pb _ => pb.1 * pb.2) ?_ ?_ ?_ ?_
    · intro ⟨p, b'⟩ hpb
      obtain ⟨hp, hb'⟩ := Finset.mem_product.mp hpb
      dsimp only at hp hb'
      obtain ⟨r', hr', hb'_eq⟩ := Finset.mem_image.mp hb'
      rw [Fintype.mem_piFinset] at hr'
      rw [WindowConfig.mem_activeProducts_iff]
      refine ⟨fun i => if i = ⟨0, hk⟩ then p else r' i, fun i => ?_, ?_⟩
      · dsimp only
        split_ifs with h0
        · subst h0; exact hp
        · have hi := hr' i; rw [ite_eq_right h0] at hi; exact hi
      · dsimp only
        rw [← hb'_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
        have hr'0 : r' ⟨0, hk⟩ = 1 := by
          have := hr' ⟨0, hk⟩; rw [ite_eq_left rfl, Finset.mem_singleton] at this; exact this
        rw [← Finset.mul_prod_erase Finset.univ r' (Finset.mem_univ (⟨0, hk⟩ : Fin k)),
          hr'0, one_mul, ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    · intro ⟨p₁, b₁'⟩ h₁ ⟨p₂, b₂'⟩ h₂ heq
      obtain ⟨hp₁, hb₁'⟩ := Finset.mem_product.mp h₁
      obtain ⟨hp₂, hb₂'⟩ := Finset.mem_product.mp h₂
      dsimp only at hp₁ hb₁' hp₂ hb₂' heq
      obtain ⟨r₁', hr₁', hb₁'_eq⟩ := Finset.mem_image.mp hb₁'
      obtain ⟨r₂', hr₂', hb₂'_eq⟩ := Finset.mem_image.mp hb₂'
      rw [Fintype.mem_piFinset] at hr₁' hr₂'
      let r₁ : Fin k → ℕ := fun i => if i = ⟨0, hk⟩ then p₁ else r₁' i
      let r₂ : Fin k → ℕ := fun i => if i = ⟨0, hk⟩ then p₂ else r₂' i
      have hr₁_mem : ∀ i, r₁ i ∈ cfg.primeWindow N i := fun i => by
        dsimp only [r₁]; split_ifs with h0
        · subst h0; exact hp₁
        · have hi := hr₁' i; rw [ite_eq_right h0] at hi; exact hi
      have hr₂_mem : ∀ i, r₂ i ∈ cfg.primeWindow N i := fun i => by
        dsimp only [r₂]; split_ifs with h0
        · subst h0; exact hp₂
        · have hi := hr₂' i; rw [ite_eq_right h0] at hi; exact hi
      have hprod1 : (∏ i : Fin k, r₁ i) = p₁ * b₁' := by
        rw [← hb₁'_eq, ← Finset.mul_prod_erase Finset.univ r₁ (Finset.mem_univ (⟨0, hk⟩ : Fin k)),
          ← Finset.mul_prod_erase Finset.univ r₁' (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
        have h0 : r₁' ⟨0, hk⟩ = 1 := by have := hr₁' ⟨0, hk⟩; rw [ite_eq_left rfl, Finset.mem_singleton] at this; exact this
        rw [h0, one_mul]; dsimp only [r₁]; rw [ite_eq_left rfl]
        congr 1; refine Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      have hprod2 : (∏ i : Fin k, r₂ i) = p₂ * b₂' := by
        rw [← hb₂'_eq, ← Finset.mul_prod_erase Finset.univ r₂ (Finset.mem_univ (⟨0, hk⟩ : Fin k)),
          ← Finset.mul_prod_erase Finset.univ r₂' (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
        have h0 : r₂' ⟨0, hk⟩ = 1 := by have := hr₂' ⟨0, hk⟩; rw [ite_eq_left rfl, Finset.mem_singleton] at this; exact this
        rw [h0, one_mul]; dsimp only [r₂]; rw [ite_eq_left rfl]
        congr 1; refine Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      have hreq := WindowConfig.activeProducts_unique_factorization hsep hr₁_mem hr₂_mem
        (by rw [hprod1, hprod2]; exact heq)
      have hp_eq : p₁ = p₂ := by
        have := congr_fun hreq ⟨0, hk⟩; dsimp only [r₁, r₂] at this; rw [ite_eq_left rfl, ite_eq_left rfl] at this; exact this
      have hp1_pos : 0 < p₁ := ((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp hp₁).1.pos
      have hb_eq : b₁' = b₂' := Nat.eq_of_mul_eq_mul_left hp1_pos (by rwa [← hp_eq] at heq)
      exact Prod.ext hp_eq hb_eq
    · intro a ha
      obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
      let r' : Fin k → ℕ := fun i => if i = ⟨0, hk⟩ then 1 else r i
      refine ⟨(r ⟨0, hk⟩, ∏ i : Fin k, r' i), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨hr ⟨0, hk⟩, Finset.mem_image.mpr ⟨r', ?_, rfl⟩⟩
        rw [Fintype.mem_piFinset]
        intro i; dsimp only [r']; split_ifs with h0
        · exact Finset.mem_singleton_self 1
        · exact hr i
      · dsimp only
        rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ (⟨0, hk⟩ : Fin k)),
          ← Finset.mul_prod_erase Finset.univ r' (Finset.mem_univ (⟨0, hk⟩ : Fin k))]
        dsimp only [r']; rw [ite_eq_left rfl, one_mul]
        congr 1; refine Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    · intro _ _; rfl
  -- Step 3: Partition `cfg.primeWindow N 0` by `d = Nat.log 2 p ∈ activeDyadicIndices`.
  have hpart :
      cfg.primeWindow N ⟨0, hk⟩ =
      (activeDyadicIndices hk cfg N).biUnion (fun d => dyadicPrimeSet hk cfg N d) := by
    ext p
    rw [Finset.mem_biUnion]
    constructor
    · intro hp
      have hp_prime : p.Prime := ((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp hp).1
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hpN : p ≤ N := hwin_le p hp
      have hlo : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
      have hhi : p < 2 * 2 ^ Nat.log 2 p := by
        rw [← pow_succ']; exact Nat.lt_pow_succ_log_self one_lt_two p
      have hlog1 : 1 ≤ Nat.log 2 p :=
        (Nat.le_log_iff_pow_le one_lt_two (by omega)).mpr (by rw [pow_one]; exact hp2)
      have hmem_p : p ∈ dyadicPrimeSet hk cfg N (Nat.log 2 p) :=
        Finset.mem_filter.mpr ⟨hp, hlo, hhi⟩
      refine ⟨Nat.log 2 p, ?_, hmem_p⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlog1, Nat.log_mono_right hpN⟩, ⟨p, hmem_p⟩⟩
    · rintro ⟨d, _, hp⟩
      exact (Finset.mem_filter.mp hp).1
  have hdisj : Set.PairwiseDisjoint (activeDyadicIndices hk cfg N : Set ℕ)
      (fun d => dyadicPrimeSet hk cfg N d) := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨_, h1_lo, h1_hi⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, h2_lo, h2_hi⟩ := Finset.mem_filter.mp hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ d₁ ≤ 2 ^ d₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos hlt
      omega
    · have : 2 * 2 ^ d₂ ≤ 2 ^ d₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos hgt
      omega
  rw [hstep1, hstep2, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  symm
  rw [dyadicRestSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b' _ => ?_
  split_ifs with hb'
  · rfl
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨_, hp_lo, hp_hi⟩ := Finset.mem_filter.mp hp
    have hP_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := two_pow_posR d
    have hp_loR : ((2 ^ d : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
    have hp_hiR : (p : ℝ) ≤ 2 * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hp_hi.le
    refine hF_zero (p * b') fun hpb => hb' ?_
    rw [Nat.cast_mul] at hpb
    constructor
    · rw [div_le_iff₀ (mul_pos (pos_ofNat 2) hP_pos)]
      calc Y ≤ (p : ℝ) * (b' : ℝ) := hpb.1
        _ ≤ (2 * ((2 ^ d : ℕ) : ℝ)) * (b' : ℝ) := mul_le_mul_of_nonneg_right hp_hiR (Nat.cast_nonneg _)
        _ = (b' : ℝ) * (2 * ((2 ^ d : ℕ) : ℝ)) := by ring
    · rw [le_div_iff₀ hP_pos]
      calc (b' : ℝ) * ((2 ^ d : ℕ) : ℝ) ≤ (b' : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left hp_loR (Nat.cast_nonneg _)
        _ = (p : ℝ) * (b' : ℝ) := by ring
        _ ≤ 4 * Y := hpb.2

end Proposition41Helpers

/-! ## Section 7: Major-Arc Bilinear Sum `Q_Y_maj` and Proposition 4.1 -/

section Proposition41

/-- Major-arc bilinear sum `Q_Y^{maj}` (`final-paper.md` §4 & `rev1` §3.5, §§5.1–5.2). -/
noncomputable def Q_Y_maj {k : ℕ} (cfg : WindowConfig k) (N z M M' N₀ N₀' q₁ : ℕ)
    (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (η_Y : ℕ → ℝ) (ξ : DirichletCharacter ℂ q₁) (v : ℝ)
    (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ((V_active cfg N : ℂ)⁻¹ ^ 2) *
    ∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y),
    ∑ b ∈ (cfg.activeProducts N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y),
    ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
    ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
    ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
    ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
      if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
        (η_Y a : ℂ) * (η_Y b : ℂ) *
          (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
            (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
          starRingEnd ℂ (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
            (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
          β₁ n * starRingEnd ℂ (β₂ s) *
          H_maj L_val A₀ Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
      else 0

/-- Coprime-pair restriction of `Q_Y_maj` (`Nat.Coprime a b`). -/
noncomputable def Q_Y_maj_coprime {k : ℕ} (cfg : WindowConfig k) (N z M M' N₀ N₀' q₁ : ℕ)
    (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (η_Y : ℕ → ℝ) (ξ : DirichletCharacter ℂ q₁) (v : ℝ)
    (β₁ β₂ : ℕ → ℂ) : ℂ :=
  ((V_active cfg N : ℂ)⁻¹ ^ 2) *
    ∑ a ∈ (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y),
    ∑ b ∈ ((cfg.activeProducts N).filter (fun b : ℕ => Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y)).filter
        (fun b => Nat.Coprime a b),
    ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
    ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
    ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
    ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
      if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
        (η_Y a : ℂ) * (η_Y b : ℂ) *
          (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
            (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
          starRingEnd ℂ (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
            (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
          β₁ n * starRingEnd ℂ (β₂ s) *
          H_maj L_val A₀ Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
      else 0

private noncomputable def majCoeff {q₁ : ℕ} (η_bump : ℝ → ℝ) (Y : ℝ) (z : ℕ)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ) (a b m r n s : ℕ) : ℂ :=
  (η_bump ((a : ℝ) / Y) : ℂ) * (η_bump ((b : ℝ) / Y) : ℂ) *
  (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m * (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
  starRingEnd ℂ (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r * (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
  β₁ n * starRingEnd ℂ (β₂ s)

private noncomputable def majMellinTerm {q₁ : ℕ} (q N z P_b P_a : ℕ) (j : ℤ)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ)
    (X_Y V : ℝ) (M_hat : ℝ → ℂ) (G_hat_b G_hat_a : ℕ → ℝ → ℂ)
    (a' p_a b' p_b m r n s : ℕ) : ℂ :=
  (if (N : ℤ) ∣ ((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s then
      Complex.exp (2 * Real.pi * Complex.I *
        (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) *
          ((j : ℂ) / (q : ℂ)))
    else 0) *
  Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ)) *
  starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ))) *
  (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m * (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
  starRingEnd ℂ (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r * (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
  β₁ n * starRingEnd ℂ (β₂ s) *
  ((1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
      M_hat (-τ) * ((((p_b * b' * m * n : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ))) *
  ((1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
      G_hat_b b' (-u) * (((p_b : ℝ) / (P_b : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ))) *
  starRingEnd ℂ ((1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
      M_hat (-τ) * ((((p_a * a' * r * s : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ))) *
  starRingEnd ℂ ((1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
      G_hat_a a' (-u) * (((p_a : ℝ) / (P_a : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)))

private noncomputable def majFreqTerm (N q : ℕ) (j : ℤ) (Y ω u_f : ℝ)
    (C₆ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (a b m r n s : ℕ) : ℂ :=
  if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
    C₆ a b m r n s *
    Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) *
      ((((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) / Y : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
      (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ)))
  else 0

private noncomputable def majArcTerm (N q : ℕ) (j : ℤ) (Y ω : ℝ) (ψ₁ : ℝ → ℝ)
    (C₆ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (a b m r n s : ℕ) : ℂ :=
  if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
    C₆ a b m r n s *
    ((ψ₁ (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) / Y) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
        (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ))))
  else 0

private lemma continuous_parametric_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopologyEither ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → E} (hf : Continuous f.uncurry) :
    Continuous (fun x => ∫ y in a..b, f x y) := by
  have heq : (fun x => ∫ y in a..b, f x y) = fun x => ∫ y in Set.Icc a b, f x y := by
    funext x
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact _root_.continuous_parametric_integral_of_continuous hf isCompact_Icc

private lemma exists_abs_le_of_compact_support {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hsupp : Function.support f ⊆ Set.Icc a b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |f x| ≤ B := by
  by_cases hab : a ≤ b
  · obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf.abs.continuousOn
    refine ⟨|f x₀|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · exact hx₀ hx
    · have h0 : f x = 0 := by
        by_contra hne
        exact hx (hsupp (Function.mem_support.mpr hne))
      rw [h0, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have h0 : f x = 0 := by
      by_contra hne
      have hx := hsupp (Function.mem_support.mpr hne)
      exact hab (hx.1.trans hx.2)
    rw [h0, abs_zero]

private lemma norm_four_mul_sub_le {A₁ A₂ B₁ B₂ A1' A2' B1' B2' : ℂ} {B_η E₁ E₂ : ℝ}
    (hBη : 0 ≤ B_η) (hE₁_le : E₁ ≤ 1) (hE₂_le : E₂ ≤ 1)
    (hA₁ : ‖A₁‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) (hA₂ : ‖A₂‖ ≤ B_η) (hB₂ : ‖B₂‖ ≤ B_η)
    (hdA₁ : ‖A₁ - A1'‖ ≤ E₁) (hdB₁ : ‖B₁ - B1'‖ ≤ E₁)
    (hdA₂ : ‖A₂ - A2'‖ ≤ E₂) (hdB₂ : ‖B₂ - B2'‖ ≤ E₂) :
    ‖A₁ * A₂ * starRingEnd ℂ B₁ * starRingEnd ℂ B₂ -
      A1' * A2' * starRingEnd ℂ B1' * starRingEnd ℂ B2'‖ ≤
      8 * (B_η + 1) ^ 2 * (E₁ + E₂) := by
  have hA1' : ‖A1'‖ ≤ 2 := by
    have := norm_sub_norm_le A1' A₁; rw [norm_sub_rev] at this; linarith
  have hB1' : ‖B1'‖ ≤ 2 := by
    have := norm_sub_norm_le B1' B₁; rw [norm_sub_rev] at this; linarith
  have hA2' : ‖A2'‖ ≤ B_η + 1 := by
    have := norm_sub_norm_le A2' A₂; rw [norm_sub_rev] at this; linarith
  have hB2' : ‖B2'‖ ≤ B_η + 1 := by
    have := norm_sub_norm_le B2' B₂; rw [norm_sub_rev] at this; linarith
  have hE₁_nn : 0 ≤ E₁ := (norm_nonneg _).trans hdA₁
  have hE₂_nn : 0 ≤ E₂ := (norm_nonneg _).trans hdA₂
  have htel :
      A₁ * A₂ * starRingEnd ℂ B₁ * starRingEnd ℂ B₂ -
        A1' * A2' * starRingEnd ℂ B1' * starRingEnd ℂ B2' =
      (A₁ - A1') * A₂ * starRingEnd ℂ B₁ * starRingEnd ℂ B₂ +
      A1' * (A₂ - A2') * starRingEnd ℂ B₁ * starRingEnd ℂ B₂ +
      A1' * A2' * starRingEnd ℂ (B₁ - B1') * starRingEnd ℂ B₂ +
      A1' * A2' * starRingEnd ℂ B1' * starRingEnd ℂ (B₂ - B2') := by
    rw [map_sub, map_sub]; ring
  rw [htel]
  have ht1 : ‖(A₁ - A1') * A₂ * starRingEnd ℂ B₁ * starRingEnd ℂ B₂‖ ≤ B_η ^ 2 * E₁ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    calc ‖A₁ - A1'‖ * ‖A₂‖ * ‖B₁‖ * ‖B₂‖ ≤ E₁ * B_η * 1 * B_η :=
          mul4_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hdA₁ hA₂ hB₁ hB₂
      _ = B_η ^ 2 * E₁ := by ring
  have ht2 : ‖A1' * (A₂ - A2') * starRingEnd ℂ B₁ * starRingEnd ℂ B₂‖ ≤ 2 * B_η * E₂ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    calc ‖A1'‖ * ‖A₂ - A2'‖ * ‖B₁‖ * ‖B₂‖ ≤ 2 * E₂ * 1 * B_η :=
          mul4_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA1' hdA₂ hB₁ hB₂
      _ = 2 * B_η * E₂ := by ring
  have ht3 : ‖A1' * A2' * starRingEnd ℂ (B₁ - B1') * starRingEnd ℂ B₂‖ ≤ 2 * (B_η + 1) * B_η * E₁ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    calc ‖A1'‖ * ‖A2'‖ * ‖B₁ - B1'‖ * ‖B₂‖ ≤ 2 * (B_η + 1) * E₁ * B_η :=
          mul4_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA1' hA2' hdB₁ hB₂
      _ = 2 * (B_η + 1) * B_η * E₁ := by ring
  have ht4 : ‖A1' * A2' * starRingEnd ℂ B1' * starRingEnd ℂ (B₂ - B2')‖ ≤ 4 * (B_η + 1) * E₂ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    calc ‖A1'‖ * ‖A2'‖ * ‖B1'‖ * ‖B₂ - B2'‖ ≤ 2 * (B_η + 1) * 2 * E₂ :=
          mul4_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hA1' hA2' hB1' hdB₂
      _ = 4 * (B_η + 1) * E₂ := by ring
  have hsum := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)
  have h1 : B_η ^ 2 + 2 * (B_η + 1) * B_η ≤ 8 * (B_η + 1) ^ 2 := by nlinarith
  have h2 : 2 * B_η + 4 * (B_η + 1) ≤ 8 * (B_η + 1) ^ 2 := by nlinarith
  nlinarith

private lemma ofReal_div_cpow_I_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    (((x / y : ℝ) : ℂ)) ^ (Complex.I * (t : ℂ)) =
      (y : ℂ) ^ (-Complex.I * (t : ℂ)) * (x : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hxy0 : ((x / y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hx hy).ne'
  rw [Complex.cpow_def_of_ne_zero hxy0, Complex.cpow_def_of_ne_zero hx0,
    Complex.cpow_def_of_ne_zero hy0, ← Complex.exp_add,
    ← Complex.ofReal_log (div_pos hx hy).le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_div hx.ne' hy.ne']
  congr 1; push_cast; ring

private lemma natCast_mul_cpow_I_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℝ) :
    ((a * b : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) =
      (a : ℂ) ^ (Complex.I * (t : ℂ)) * (b : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab0 : ((a * b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos ha hb).ne'
  rw [Complex.cpow_def_of_ne_zero hab0, Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb0, ← Complex.exp_add]
  have hlog : ∀ n : ℕ, Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := fun n => by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [hlog, hlog, hlog, Nat.cast_mul, Real.log_mul ha_pos.ne' hb_pos.ne']
  congr 1; push_cast; ring

private lemma norm_ofReal_cpow_I_mul {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  have harg : ((Real.log x : ℝ) : ℂ) * (Complex.I * (t : ℂ)) =
      (((Real.log x * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_ofReal_cpow_neg_I_mul {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖(x : ℂ) ^ (-Complex.I * (t : ℂ))‖ = 1 := by
  have heq : (x : ℂ) ^ (-Complex.I * (t : ℂ)) = (x : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [heq]
  exact norm_ofReal_cpow_I_mul hx (-t)

private lemma changeLevel_mul_apply_of_coprime {q₁ c' : ℕ} [NeZero q₁] [NeZero c']
    (ξ : DirichletCharacter ℂ q₁) (ψ : DirichletCharacter ℂ c')
    {m : ℕ} (hm : Nat.Coprime m (q₁ * c')) :
    (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
      DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) m = ξ m * ψ m := by
  have hmZ : IsCoprime (m : ℤ) ((q₁ * c' : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]; exact hm
  rw [MulChar.mul_apply]
  have h1 : (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ) (m : ZMod (q₁ * c')) =
      ξ (m : ZMod q₁) := by
    simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ (dvd_mul_right q₁ c') hmZ
  have h2 : (DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) (m : ZMod (q₁ * c')) =
      ψ (m : ZMod c') := by
    simpa only [Int.cast_natCast] using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_left c' q₁) hmZ
  rw [h1, h2]

/-- Single-side Mellin-integrated character factor for Proposition 4.1. -/
private noncomputable def sideFactor {Q q_ext : ℕ}
    (M M' N₀ N₀' z N P_scale : ℕ) (P_set B'_set : Finset ℕ)
    (θ_char ϑ_b' : ℕ → ℂ) (ξ_ext : DirichletCharacter ℂ q_ext) (β_raw : ℕ → ℂ)
    (X_Y V v : ℝ) (M_hat : ℝ → ℂ) (G_hat : ℕ → ℝ → ℂ)
    (χ : DirichletCharacter ℂ Q) : ℂ :=
  ((P_scale : ℂ) * (M : ℂ) * (N₀ : ℂ) / (2 * (Real.pi : ℂ)) ^ 2) *
    ∫ τ in (-V)..V,
      M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) *
        (∑ b' ∈ B'_set,
          ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
            ∫ u in (-V)..V,
              G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                P_tilde P_scale P_set θ_char χ (τ + u)) *
        M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
        N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ

/-- Helper: push a 4-fold finite sum through an interval integral of continuous functions. -/
private lemma integral_sum4_continuous {α₁ α₂ α₃ α₄ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄)
    {a b : ℝ} (F : α₁ → α₂ → α₃ → α₄ → ℝ → ℂ)
    (hF : ∀ i₁ ∈ s₁, ∀ i₂ ∈ s₂, ∀ i₃ ∈ s₃, ∀ i₄ ∈ s₄, Continuous (F i₁ i₂ i₃ i₄)) :
    (∫ x in a..b, ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, F i₁ i₂ i₃ i₄ x) =
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∫ x in a..b, F i₁ i₂ i₃ i₄ x := by
  rw [intervalIntegral.integral_finsetSum fun i₁ h₁ =>
    (continuous_finsetSum _ fun i₂ h₂ => continuous_finsetSum _ fun i₃ h₃ =>
      continuous_finsetSum _ fun i₄ h₄ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄).intervalIntegrable a b]
  refine Finset.sum_congr rfl fun i₁ h₁ => ?_
  rw [intervalIntegral.integral_finsetSum fun i₂ h₂ =>
    (continuous_finsetSum _ fun i₃ h₃ =>
      continuous_finsetSum _ fun i₄ h₄ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄).intervalIntegrable a b]
  refine Finset.sum_congr rfl fun i₂ h₂ => ?_
  rw [intervalIntegral.integral_finsetSum fun i₃ h₃ =>
    (continuous_finsetSum _ fun i₄ h₄ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄).intervalIntegrable a b]
  refine Finset.sum_congr rfl fun i₃ h₃ =>
    intervalIntegral.integral_finsetSum fun i₄ h₄ => (hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄).intervalIntegrable a b

/-- Exact algebraic expansion of `sideFactor` into the 4-fold sum over `(b', p, m, n)`. -/
private lemma sideFactor_eq_expanded {Q q_ext : ℕ}
    {M M' N₀ N₀' z N P_scale : ℕ} (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hP : 1 ≤ P_scale)
    {P_set B'_set : Finset ℕ}
    (hP_pos : ∀ p ∈ P_set, 1 ≤ p) (hB'_pos : ∀ b' ∈ B'_set, 1 ≤ b')
    (θ_char ϑ_b' : ℕ → ℂ) (ξ_ext : DirichletCharacter ℂ q_ext) (β_raw : ℕ → ℂ)
    {X_Y V : ℝ} (hXY : 0 < X_Y) (_hV : 0 < V) (v : ℝ)
    {M_hat : ℝ → ℂ} (hM_cont : Continuous M_hat)
    {G_hat : ℕ → ℝ → ℂ} (hG_cont : ∀ b' ∈ B'_set, Continuous (G_hat b'))
    (χ : DirichletCharacter ℂ Q) :
    sideFactor M M' N₀ N₀' z N P_scale P_set B'_set θ_char ϑ_b' ξ_ext β_raw X_Y V v M_hat G_hat χ =
      ∑ b' ∈ B'_set, ∑ p ∈ P_set,
        ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
        ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
          ϑ_b' b' * θ_char p *
          (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ_ext m *
            (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
          β_raw n * χ ((p * b' * m * n : ℕ) : ZMod Q) *
          ((1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
            M_hat (-τ) * ((((p * b' * m * n : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ))) *
          ((1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
            G_hat b' (-u) * (((p : ℝ) / (P_scale : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ))) := by
  have hP0 : (P_scale : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN₀0 : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_posR : (0 : ℝ) < (P_scale : ℝ) := by exact_mod_cast hP
  have hcont_cpow_pos : ∀ {x : ℝ}, 0 < x → Continuous (fun t : ℝ => (x : ℂ) ^ (Complex.I * (t : ℂ))) := by
    intro x hx
    have heq : (fun t : ℝ => (x : ℂ) ^ (Complex.I * (t : ℂ))) =
        fun t : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * (Complex.I * (t : ℂ))) :=
      funext fun t => by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.ofReal_log hx.le]
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
  have hcont_cpow_neg : ∀ {x : ℝ}, 0 < x → Continuous (fun t : ℝ => (x : ℂ) ^ (-Complex.I * (t : ℂ))) := by
    intro x hx
    have heq : (fun t : ℝ => (x : ℂ) ^ (-Complex.I * (t : ℂ))) =
        fun t : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * (-Complex.I * (t : ℂ))) :=
      funext fun t => by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.ofReal_log hx.le]
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
  -- Step 1: Rewrite the inner `u`-integral by pulling `∑ p ∈ P_set` and `p^{i τ}` outside `∫ u`.
  have hu_expand : ∀ b' ∈ B'_set, ∀ τ : ℝ,
      (P_scale : ℂ) *
        (∫ u in (-V)..V,
          G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
            P_tilde P_scale P_set θ_char χ (τ + u)) =
      ∑ p ∈ P_set,
        θ_char p * χ p * (p : ℂ) ^ (Complex.I * (τ : ℂ)) *
          ∫ u in (-V)..V,
            G_hat b' (-u) * (((p : ℝ) / (P_scale : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)) := by
    intro b' hb' τ
    have hcongr : (∫ u in (-V)..V,
          G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
            P_tilde P_scale P_set θ_char χ (τ + u)) =
        (1 / (P_scale : ℂ)) *
          ∫ u in (-V)..V,
            ∑ p ∈ P_set,
              (θ_char p * χ p * (p : ℂ) ^ (Complex.I * (τ : ℂ))) *
                (G_hat b' (-u) * (((p : ℝ) / (P_scale : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold P_tilde
      rw [← mul_assoc (G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ)))),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := hP_pos p hp
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hsplit : (p : ℂ) ^ (Complex.I * ((τ + u : ℝ) : ℂ)) =
          (p : ℂ) ^ (Complex.I * (τ : ℂ)) * (p : ℂ) ^ (Complex.I * (u : ℂ)) := by
        rw [← Complex.cpow_add _ _ hp0]; congr 1; push_cast; ring
      have hdiv := ofReal_div_cpow_I_mul hp_posR hP_posR u
      rw [hsplit, hdiv]; push_cast; ring
    rw [hcongr, ← mul_assoc, mul_one_div_cancel hP0, one_mul]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => intervalIntegral.integral_const_mul _ _
    · intro p hp
      have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hP_pos p hp
      have hc : Continuous (fun u : ℝ =>
          (θ_char p * χ p * (p : ℂ) ^ (Complex.I * (τ : ℂ))) *
            (G_hat b' (-u) * (((p : ℝ) / (P_scale : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)))) :=
        continuous_const.mul
          (((hG_cont b' hb').comp continuous_neg).mul (hcont_cpow_pos (div_pos hp_posR hP_posR)))
      exact hc.intervalIntegrable (-V) V
  -- Step 2: Expand `sideFactor` inside `∫ τ in (-V)..V`.
  unfold sideFactor
  set MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
  set NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
  have hM_eq : ∀ τ : ℝ,
      (M : ℂ) * M_tilde_twisted M M' z N ξ_ext χ (τ - v) =
      ∑ m ∈ MF,
        (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ_ext m *
          (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
        χ m * (m : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro τ
    unfold M_tilde_twisted
    rw [← mul_assoc, mul_one_div_cancel hM0, one_mul]
    dsimp only [MF]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (m : ℂ) ^ (Complex.I * ((τ - v : ℝ) : ℂ)) =
        (m : ℂ) ^ (-Complex.I * (v : ℂ)) * (m : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [← Complex.cpow_add _ _ hm0]; congr 1; push_cast; ring
    split_ifs
    · rw [hpow]; ring
    · simp only [zero_mul, mul_zero]
  have hN_eq : ∀ τ : ℝ,
      (N₀ : ℂ) * N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ =
      ∑ n ∈ NF, β_raw n * χ n * (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    intro τ
    unfold N_tilde
    rw [← mul_assoc, mul_one_div_cancel hN₀0, one_mul]
    dsimp only [NF]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp only [zero_mul]
  have hpre : ((P_scale : ℂ) * (M : ℂ) * (N₀ : ℂ) / (2 * (Real.pi : ℂ)) ^ 2) =
      (1 / (2 * (Real.pi : ℂ))) * (1 / (2 * (Real.pi : ℂ))) *
        ((P_scale : ℂ) * (M : ℂ) * (N₀ : ℂ)) := by ring
  rw [hpre, mul_assoc, ← intervalIntegral.integral_const_mul]
  -- Expand the `τ`-integrand as a 4-fold sum of continuous functions of `τ`.
  let term : ℕ → ℕ → ℕ → ℕ → ℝ → ℂ := fun b' p m n τ =>
    (ϑ_b' b' * θ_char p *
      (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ_ext m *
        (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
      β_raw n * χ ((p * b' * m * n : ℕ) : ZMod Q) *
      (∫ u in (-V)..V,
        G_hat b' (-u) * (((p : ℝ) / (P_scale : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)))) *
      (M_hat (-τ) * ((((p * b' * m * n : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)))
  have htau_congr :
      (∫ τ in (-V)..V,
        ((P_scale : ℂ) * (M : ℂ) * (N₀ : ℂ)) *
          (M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) *
            (∑ b' ∈ B'_set,
              ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
                ∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u)) *
            M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ)) =
      ∫ τ in (-V)..V, ∑ b' ∈ B'_set, ∑ p ∈ P_set, ∑ m ∈ MF, ∑ n ∈ NF, term b' p m n τ := by
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have hrearr :
        ((P_scale : ℂ) * (M : ℂ) * (N₀ : ℂ)) *
          (M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) *
            (∑ b' ∈ B'_set,
              ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
                ∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u)) *
            M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ) =
        M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) *
          (∑ b' ∈ B'_set,
            ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
              ((P_scale : ℂ) *
                ∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u))) *
          ((M : ℂ) * M_tilde_twisted M M' z N ξ_ext χ (τ - v)) *
          ((N₀ : ℂ) * N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ) := by
      have hmul_b' :
          (P_scale : ℂ) *
            (∑ b' ∈ B'_set,
              ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
                ∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u)) =
          ∑ b' ∈ B'_set,
            ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
              ((P_scale : ℂ) *
                ∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [← hmul_b']; ring
    rw [hrearr, hM_eq τ, hN_eq τ]
    have hsum_b' :
        (∑ b' ∈ B'_set,
          ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
            ((P_scale : ℂ) *
              ∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u))) =
        ∑ b' ∈ B'_set, ∑ p ∈ P_set,
          (ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ))) *
            (θ_char p * χ p * (p : ℂ) ^ (Complex.I * (τ : ℂ)) *
              ∫ u in (-V)..V,
                G_hat b' (-u) * (((p : ℝ) / (P_scale : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ))) := by
      refine Finset.sum_congr rfl fun b' hb' => ?_
      rw [hu_expand b' hb' τ, Finset.mul_sum]
    have hprod_dist : ∀ (c0 : ℂ) (f1 : ℕ → ℕ → ℂ) (f2 f3 : ℕ → ℂ),
        c0 * (∑ b' ∈ B'_set, ∑ p ∈ P_set, f1 b' p) * (∑ m ∈ MF, f2 m) * (∑ n ∈ NF, f3 n) =
        ∑ b' ∈ B'_set, ∑ p ∈ P_set, ∑ m ∈ MF, ∑ n ∈ NF, c0 * f1 b' p * f2 m * f3 n := by
      intro c0 f1 f2 f3
      rw [Finset.mul_sum (s := B'_set), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum (s := P_set), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum (s := MF), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum (s := NF)]
    rw [hsum_b', hprod_dist]
    refine Finset.sum_congr rfl fun b' hb' => Finset.sum_congr rfl fun p hp =>
      Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hb'1 : 1 ≤ b' := hB'_pos b' hb'
    have hp1 : 1 ≤ p := hP_pos p hp
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hprod_pos : (0 : ℝ) < ((p * b' * m * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hb'1) hm1) hn1
    have hdiv_pow : ((((p * b' * m * n : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) =
        (X_Y : ℂ) ^ (-Complex.I * (τ : ℂ)) *
          ((p : ℂ) ^ (Complex.I * (τ : ℂ)) * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
            (m : ℂ) ^ (Complex.I * (τ : ℂ)) * (n : ℂ) ^ (Complex.I * (τ : ℂ))) := by
      rw [ofReal_div_cpow_I_mul hprod_pos hXY τ, Complex.ofReal_natCast,
        natCast_mul_cpow_I_mul (Nat.mul_pos (Nat.mul_pos hp1 hb'1) hm1) hn1 τ,
        natCast_mul_cpow_I_mul (Nat.mul_pos hp1 hb'1) hm1 τ,
        natCast_mul_cpow_I_mul hp1 hb'1 τ]
    have hχ_mul : χ ((p * b' * m * n : ℕ) : ZMod Q) = χ p * χ b' * χ m * χ n := by
      push_cast; rw [map_mul, map_mul, map_mul]
    dsimp only [term]
    rw [hdiv_pow, hχ_mul]; ring
  have hterm_cont : ∀ b' ∈ B'_set, ∀ p ∈ P_set, ∀ m ∈ MF, ∀ n ∈ NF,
      Continuous (term b' p m n) := by
    intro b' hb' p hp m hm n hn
    have hb'1 : 1 ≤ b' := hB'_pos b' hb'
    have hp1 : 1 ≤ p := hP_pos p hp
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
    have hprod_pos : (0 : ℝ) < ((p * b' * m * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hb'1) hm1) hn1
    exact continuous_const.mul ((hM_cont.comp continuous_neg).mul (hcont_cpow_pos (div_pos hprod_pos hXY)))
  rw [htau_congr, integral_sum4_continuous B'_set P_set MF NF term hterm_cont]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Pointwise norm bound for `sideFactor` in terms of the double integral of `‖P * M * N‖`. -/
private lemma norm_sideFactor_le {Q q_ext : ℕ} [NeZero Q] [NeZero q_ext]
    {M M' N₀ N₀' z N P_scale : ℕ} (hP : 1 ≤ P_scale)
    {P_set B'_set : Finset ℕ}
    (hP_pos : ∀ p ∈ P_set, 1 ≤ p) (hB'_pos : ∀ b' ∈ B'_set, 1 ≤ b')
    (θ_char ϑ_b' : ℕ → ℂ) (hϑ : ∀ b' ∈ B'_set, ‖ϑ_b' b'‖ ≤ 1)
    (ξ_ext : DirichletCharacter ℂ q_ext) (β_raw : ℕ → ℂ)
    {X_Y V C_M0 C_G0 : ℝ}
    (hXY : 0 < X_Y) (hV : 0 < V) (hCM0 : 0 ≤ C_M0) (_hCG0 : 0 ≤ C_G0) (v : ℝ)
    {M_hat : ℝ → ℂ} (hM_bdd : ∀ t, ‖M_hat t‖ ≤ C_M0)
    {G_hat : ℕ → ℝ → ℂ} (hG_bdd : ∀ b' ∈ B'_set, ∀ t, ‖G_hat b' t‖ ≤ C_G0)
    (χ : DirichletCharacter ℂ Q) :
    ‖sideFactor M M' N₀ N₀' z N P_scale P_set B'_set θ_char ϑ_b' ξ_ext β_raw X_Y V v
        M_hat G_hat χ‖ ≤
      ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) * ((B'_set.card : ℝ) * (P_scale : ℝ)) *
        ((M * N₀ : ℕ) : ℝ)) *
      ∫ τ in (-V)..V, ∫ u in (-V)..V,
        ‖P_tilde P_scale P_set θ_char χ (τ + u) *
          M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
          N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ‖ := by
  have hP_posR : (0 : ℝ) < (P_scale : ℝ) := by exact_mod_cast hP
  have hV_le : -V ≤ V := by linarith
  let β_eff : ℕ → ℂ := fun n => if Nat.Coprime n N then β_raw n else 0
  let K : ℝ → ℝ → ℝ := fun τ u =>
    ‖P_tilde P_scale P_set θ_char χ (τ + u) *
      M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
      N_tilde N₀ N₀' β_eff χ τ‖
  have hP_cont : Continuous (P_tilde P_scale P_set θ_char χ) :=
    continuous_P_tilde P_scale P_set θ_char hP_pos χ
  have hK_cont : Continuous (Function.uncurry K) := by
    have h1 : Continuous (fun p : ℝ × ℝ => P_tilde P_scale P_set θ_char χ (p.1 + p.2)) :=
      hP_cont.comp continuous_add
    have h2 : Continuous (fun p : ℝ × ℝ => M_tilde_twisted M M' z N ξ_ext χ (p.1 - v)) :=
      (continuous_M_tilde_twisted M M' z N ξ_ext χ).comp (continuous_fst.sub continuous_const)
    have h3 : Continuous (fun p : ℝ × ℝ => N_tilde N₀ N₀' β_eff χ p.1) :=
      (continuous_N_tilde N₀ N₀' β_eff χ).comp continuous_fst
    exact ((h1.mul h2).mul h3).norm
  have hK_int_u_cont : Continuous (fun τ : ℝ => ∫ u in (-V)..V, K τ u) :=
    continuous_parametric_intervalIntegral hV_le hK_cont
  unfold sideFactor
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have htau_le :
      ‖∫ τ in (-V)..V,
          M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) *
            (∑ b' ∈ B'_set,
              ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
                ∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u)) *
            M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
            N_tilde N₀ N₀' β_eff χ τ‖ ≤
      (C_M0 * C_G0 * (B'_set.card : ℝ)) * ∫ τ in (-V)..V, ∫ u in (-V)..V, K τ u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hV_le
      (Filter.Eventually.of_forall fun τ _ => ?_)
      ((continuous_const.mul hK_int_u_cont).intervalIntegrable (-V) V)
    have hMN_norm : ∀ b' ∈ B'_set,
        ‖ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
          (∫ u in (-V)..V,
            G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
              P_tilde P_scale P_set θ_char χ (τ + u)) *
          (M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ)‖ ≤
        C_G0 * ∫ u in (-V)..V, K τ u := by
      intro b' hb'
      have hb'pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hB'_pos b' hb'
      rw [norm_mul, norm_mul, norm_mul, norm_mul,
        ← Complex.ofReal_natCast b', norm_ofReal_cpow_I_mul hb'pos τ, mul_one]
      have hu_le :
          ‖∫ u in (-V)..V,
              G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                P_tilde P_scale P_set θ_char χ (τ + u)‖ *
            ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ‖ ≤
          C_G0 * ∫ u in (-V)..V, K τ u := by
        have h1 :
            ‖∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u)‖ ≤
            C_G0 * ∫ u in (-V)..V, ‖P_tilde P_scale P_set θ_char χ (τ + u)‖ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.norm_integral_le_of_norm_le hV_le
            (Filter.Eventually.of_forall fun u _ => ?_)
            ((continuous_const.mul (hP_cont.comp (continuous_const.add continuous_id)).norm).intervalIntegrable (-V) V)
          rw [norm_mul, norm_mul, ← Complex.ofReal_natCast P_scale,
            norm_ofReal_cpow_neg_I_mul hP_posR u, mul_one]
          exact mul_le_mul_of_nonneg_right (hG_bdd b' hb' (-u)) (norm_nonneg _)
        calc ‖∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u)‖ *
              ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ‖
            ≤ (C_G0 * ∫ u in (-V)..V, ‖P_tilde P_scale P_set θ_char χ (τ + u)‖) *
                ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = C_G0 * ((∫ u in (-V)..V, ‖P_tilde P_scale P_set θ_char χ (τ + u)‖) *
                ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ‖) := by ring
          _ = C_G0 * ∫ u in (-V)..V, K τ u := by
              congr 1; rw [← intervalIntegral.integral_mul_const]
              refine intervalIntegral.integral_congr fun u _ => ?_
              dsimp only [K]; simp only [norm_mul, mul_assoc]
      calc ‖ϑ_b' b'‖ * ‖χ b'‖ *
            ‖∫ u in (-V)..V,
              G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                P_tilde P_scale P_set θ_char χ (τ + u)‖ *
            ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ‖
          = (‖ϑ_b' b'‖ * ‖χ b'‖) *
              (‖∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u)‖ *
                ‖M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ‖) := by ring
        _ ≤ (1 * 1) * (C_G0 * ∫ u in (-V)..V, K τ u) := by
              have h1 : ‖ϑ_b' b'‖ * ‖χ b'‖ ≤ 1 * 1 :=
                mul_le_mul (hϑ b' hb') (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one
              exact mul_le_mul h1 hu_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg zero_le_one zero_le_one)
        _ = C_G0 * ∫ u in (-V)..V, K τ u := by ring
    have hrearr :
        M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) *
          (∑ b' ∈ B'_set,
            ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
              ∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u)) *
          M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
          N_tilde N₀ N₀' β_eff χ τ =
        (M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ)))) *
          ∑ b' ∈ B'_set,
            ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
              (∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u)) *
              (M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ) := by
      rw [mul_assoc (M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ))) * _),
        mul_assoc (M_hat (-τ) * ((X_Y : ℂ) ^ (-Complex.I * (τ : ℂ)))),
        Finset.sum_mul]
    rw [hrearr, norm_mul, norm_mul, norm_ofReal_cpow_neg_I_mul hXY τ, mul_one]
    have hsum_b' :
        ‖∑ b' ∈ B'_set,
            ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
              (∫ u in (-V)..V,
                G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                  P_tilde P_scale P_set θ_char χ (τ + u)) *
              (M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ)‖ ≤
        (B'_set.card : ℝ) * (C_G0 * ∫ u in (-V)..V, K τ u) := by
      calc _ ≤ ∑ b' ∈ B'_set,
              ‖ϑ_b' b' * χ b' * (b' : ℂ) ^ (Complex.I * (τ : ℂ)) *
                (∫ u in (-V)..V,
                  G_hat b' (-u) * ((P_scale : ℂ) ^ (-Complex.I * (u : ℂ))) *
                    P_tilde P_scale P_set θ_char χ (τ + u)) *
                (M_tilde_twisted M M' z N ξ_ext χ (τ - v) * N_tilde N₀ N₀' β_eff χ τ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _b' ∈ B'_set, (C_G0 * ∫ u in (-V)..V, K τ u) := Finset.sum_le_sum hMN_norm
        _ = (B'_set.card : ℝ) * (C_G0 * ∫ u in (-V)..V, K τ u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖M_hat (-τ)‖ * _
        ≤ C_M0 * ((B'_set.card : ℝ) * (C_G0 * ∫ u in (-V)..V, K τ u)) :=
          mul_le_mul (hM_bdd (-τ)) hsum_b' (norm_nonneg _) hCM0
      _ = C_M0 * C_G0 * (B'_set.card : ℝ) * ∫ u in (-V)..V, K τ u := by ring
  calc ((P_scale : ℝ) * (M : ℝ) * (N₀ : ℝ) / (2 * Real.pi) ^ 2) * _
      ≤ ((P_scale : ℝ) * (M : ℝ) * (N₀ : ℝ) / (2 * Real.pi) ^ 2) *
          ((C_M0 * C_G0 * (B'_set.card : ℝ)) * ∫ τ in (-V)..V, ∫ u in (-V)..V, K τ u) :=
        mul_le_mul_of_nonneg_left htau_le
          (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _))
    _ = ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) * ((B'_set.card : ℝ) * (P_scale : ℝ)) *
          ((M * N₀ : ℕ) : ℝ)) * ∫ τ in (-V)..V, ∫ u in (-V)..V, K τ u := by
        push_cast; ring

/-- Abstract double-integral Cauchy–Schwarz + Fubini bound for continuous real functions on `[-V, V]²`. -/
private lemma double_intervalIntegral_sq_le {V : ℝ} (hV : 0 < V) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    (∫ τ in (-V)..V, ∫ u in (-V)..V, f τ u) ^ 2 ≤
      (2 * V) ^ 2 * ∫ u in (-V)..V, ∫ τ in (-V)..V, (f τ u) ^ 2 := by
  have hV_le : -V ≤ V := by linarith
  have hf2 : Continuous (Function.uncurry (fun τ u : ℝ => (f τ u) ^ 2)) := hf.pow 2
  have hf_u : Continuous (fun τ : ℝ => ∫ u in (-V)..V, f τ u) :=
    continuous_parametric_intervalIntegral hV_le hf
  have hcs1 : (∫ τ in (-V)..V, ∫ u in (-V)..V, f τ u) ^ 2 ≤
      (2 * V) * ∫ τ in (-V)..V, (∫ u in (-V)..V, f τ u) ^ 2 := by
    have := intervalIntegral_sq_le_mul hV_le hf_u
    rwa [show V - (-V) = 2 * V by ring] at this
  have hcs2 : (∫ τ in (-V)..V, (∫ u in (-V)..V, f τ u) ^ 2) ≤
      (2 * V) * ∫ τ in (-V)..V, ∫ u in (-V)..V, (f τ u) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hV_le
      ((hf_u.pow 2).intervalIntegrable (-V) V)
      ((continuous_const.mul (continuous_parametric_intervalIntegral hV_le hf2)).intervalIntegrable (-V) V)
      fun τ _ => ?_
    have hτ : Continuous (fun u : ℝ => f τ u) := hf.comp (continuous_const.prodMk continuous_id)
    have := intervalIntegral_sq_le_mul hV_le hτ
    rwa [show V - (-V) = 2 * V by ring] at this
  have hswap : (∫ τ in (-V)..V, ∫ u in (-V)..V, (f τ u) ^ 2) =
      ∫ u in (-V)..V, ∫ τ in (-V)..V, (f τ u) ^ 2 :=
    intervalIntegral_swap_continuous hf2
  calc (∫ τ in (-V)..V, ∫ u in (-V)..V, f τ u) ^ 2
      ≤ (2 * V) * ∫ τ in (-V)..V, (∫ u in (-V)..V, f τ u) ^ 2 := hcs1
    _ ≤ (2 * V) * ((2 * V) * ∫ τ in (-V)..V, ∫ u in (-V)..V, (f τ u) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs2 (by linarith)
    _ = (2 * V) ^ 2 * ∫ u in (-V)..V, ∫ τ in (-V)..V, (f τ u) ^ 2 := by rw [hswap]; ring

/-- Abstract `L²(ι)` mean-square bound from a pointwise double-integral estimate on `[-V, V]²`. -/
private lemma sum_norm_sq_le_of_double_integral {ι : Type*} [Fintype ι]
    {V C_pre J_bound : ℝ} (hV : 0 < V)
    (S : ι → ℂ) (K : ι → ℝ → ℝ → ℝ)
    (hK_cont : ∀ i, Continuous (Function.uncurry (K i)))
    (hpt : ∀ i, ‖S i‖ ≤ C_pre * ∫ τ in (-V)..V, ∫ u in (-V)..V, K i τ u)
    (hJ : ∀ u ∈ Set.Icc (-V) V, ∑ i : ι, ∫ τ in (-V)..V, (K i τ u) ^ 2 ≤ J_bound) :
    ∑ i : ι, ‖S i‖ ^ 2 ≤ C_pre ^ 2 * (2 * V) ^ 3 * J_bound := by
  have hV_le : -V ≤ V := by linarith
  have hsq_each : ∀ i : ι,
      ‖S i‖ ^ 2 ≤ C_pre ^ 2 * (2 * V) ^ 2 * ∫ u in (-V)..V, ∫ τ in (-V)..V, (K i τ u) ^ 2 := by
    intro i
    have hcs := double_intervalIntegral_sq_le hV (hK_cont i)
    calc ‖S i‖ ^ 2
        ≤ (C_pre * ∫ τ in (-V)..V, ∫ u in (-V)..V, K i τ u) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
      _ = C_pre ^ 2 * (∫ τ in (-V)..V, ∫ u in (-V)..V, K i τ u) ^ 2 := mul_pow _ _ _
      _ ≤ C_pre ^ 2 * ((2 * V) ^ 2 * ∫ u in (-V)..V, ∫ τ in (-V)..V, (K i τ u) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = C_pre ^ 2 * (2 * V) ^ 2 * ∫ u in (-V)..V, ∫ τ in (-V)..V, (K i τ u) ^ 2 := by ring
  have hint_u_each : ∀ i : ι, Continuous (fun u : ℝ => ∫ τ in (-V)..V, (K i τ u) ^ 2) := fun i =>
    continuous_parametric_intervalIntegral hV_le (((hK_cont i).pow 2).comp continuous_swap)
  have hint_bound :
      (∫ u in (-V)..V, ∑ i : ι, ∫ τ in (-V)..V, (K i τ u) ^ 2) ≤ (2 * V) * J_bound := by
    calc (∫ u in (-V)..V, ∑ i : ι, ∫ τ in (-V)..V, (K i τ u) ^ 2)
        ≤ ∫ _u in (-V)..V, J_bound :=
          intervalIntegral.integral_mono_on hV_le
            ((continuous_finsetSum _ fun i _ => hint_u_each i).intervalIntegrable (-V) V)
            (continuous_const.intervalIntegrable (-V) V) hJ
      _ = (2 * V) * J_bound := by
          rw [intervalIntegral.integral_const, smul_eq_mul, show V - (-V) = 2 * V by ring]
  calc ∑ i : ι, ‖S i‖ ^ 2
      ≤ ∑ i : ι, C_pre ^ 2 * (2 * V) ^ 2 * ∫ u in (-V)..V, ∫ τ in (-V)..V, (K i τ u) ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq_each i
    _ = C_pre ^ 2 * (2 * V) ^ 2 * ∑ i : ι, ∫ u in (-V)..V, ∫ τ in (-V)..V, (K i τ u) ^ 2 := by
        rw [← Finset.mul_sum]
    _ = C_pre ^ 2 * (2 * V) ^ 2 * ∫ u in (-V)..V, ∑ i : ι, ∫ τ in (-V)..V, (K i τ u) ^ 2 := by
        rw [intervalIntegral.integral_finsetSum (fun i _ => (hint_u_each i).intervalIntegrable (-V) V)]
    _ ≤ C_pre ^ 2 * (2 * V) ^ 2 * ((2 * V) * J_bound) :=
        mul_le_mul_of_nonneg_left hint_bound (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = C_pre ^ 2 * (2 * V) ^ 3 * J_bound := by ring

/-- `L²(χ)` mean-square bound for `sideFactor` directly from `major_arc_J_bound`. -/
private lemma sum_sideFactor_sq_le {Q q_ext : ℕ} [NeZero Q] [NeZero q_ext]
    {M M' N₀ N₀' z N P_scale : ℕ} (hP : 1 ≤ P_scale)
    {P_set B'_set : Finset ℕ}
    (hP_pos : ∀ p ∈ P_set, 1 ≤ p) (hB'_pos : ∀ b' ∈ B'_set, 1 ≤ b')
    (θ_char ϑ_b' : ℕ → ℂ) (hϑ : ∀ b' ∈ B'_set, ‖ϑ_b' b'‖ ≤ 1)
    (ξ_ext : DirichletCharacter ℂ q_ext) (β_raw : ℕ → ℂ)
    {X_Y V C_M0 C_G0 J_bound : ℝ}
    (hXY : 0 < X_Y) (hV : 0 < V) (hCM0 : 0 ≤ C_M0) (hCG0 : 0 ≤ C_G0) (v : ℝ)
    {M_hat : ℝ → ℂ} (hM_bdd : ∀ t, ‖M_hat t‖ ≤ C_M0)
    {G_hat : ℕ → ℝ → ℂ} (hG_bdd : ∀ b' ∈ B'_set, ∀ t, ‖G_hat b' t‖ ≤ C_G0)
    (hJ : ∀ u ∈ Set.Icc (-V) V,
      ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ in (-V)..V,
          ‖P_tilde P_scale P_set θ_char χ (τ + u) *
            M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ‖ ^ 2 ≤
        J_bound) :
    ∑ χ : DirichletCharacter ℂ Q,
        ‖sideFactor M M' N₀ N₀' z N P_scale P_set B'_set θ_char ϑ_b' ξ_ext β_raw X_Y V v
          M_hat G_hat χ‖ ^ 2 ≤
      (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * ((B'_set.card : ℝ) * (P_scale : ℝ)) ^ 2 *
        ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound := by
  have hK_cont : ∀ χ : DirichletCharacter ℂ Q,
      Continuous (Function.uncurry fun τ u : ℝ =>
        ‖P_tilde P_scale P_set θ_char χ (τ + u) *
          M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
          N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ‖) := fun χ => by
    have h1 : Continuous (fun p : ℝ × ℝ => P_tilde P_scale P_set θ_char χ (p.1 + p.2)) :=
      (continuous_P_tilde P_scale P_set θ_char hP_pos χ).comp continuous_add
    have h2 : Continuous (fun p : ℝ × ℝ => M_tilde_twisted M M' z N ξ_ext χ (p.1 - v)) :=
      (continuous_M_tilde_twisted M M' z N ξ_ext χ).comp (continuous_fst.sub continuous_const)
    have h3 : Continuous (fun p : ℝ × ℝ =>
        N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ p.1) :=
      (continuous_N_tilde N₀ N₀' _ χ).comp continuous_fst
    exact ((h1.mul h2).mul h3).norm
  have hmain := sum_norm_sq_le_of_double_integral hV
    (fun χ : DirichletCharacter ℂ Q =>
      sideFactor M M' N₀ N₀' z N P_scale P_set B'_set θ_char ϑ_b' ξ_ext β_raw X_Y V v M_hat G_hat χ)
    (fun χ τ u =>
      ‖P_tilde P_scale P_set θ_char χ (τ + u) *
        M_tilde_twisted M M' z N ξ_ext χ (τ - v) *
        N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β_raw n else 0) χ τ‖)
    hK_cont
    (fun χ => norm_sideFactor_le (M := M) (M' := M') (N₀ := N₀) (N₀' := N₀') (z := z) (N := N)
      hP hP_pos hB'_pos θ_char ϑ_b' hϑ ξ_ext β_raw hXY hV hCM0 hCG0 v hM_bdd hG_bdd χ)
    hJ
  exact hmain.trans_eq (by ring)

/-- Pure pointwise character-factorization identity for a single 8-tuple `(a', p_a, b', p_b, m, r, n, s)`. -/
private lemma major_arc_mellin_factor_pt
    {q c c' N z q₁ : ℕ}
    [NeZero q] [NeZero c] [NeZero c'] [NeZero N] [NeZero q₁]
    (hq_eq : q = c * c')
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ N)
    (hc'N : Nat.Coprime c' N)
    (hq₁c'_le_z : q₁ * c' ≤ z)
    (j j₁ j₂ : ℤ)
    (hj_split : (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ))
    {a' p_a b' p_b m r n s : ℕ}
    (hb_cop' : Nat.Coprime (p_b * b') N ∧ Nat.Coprime (p_b * b') q)
    (ha_cop' : Nat.Coprime (p_a * a') N ∧ Nat.Coprime (p_a * a') q)
    (hmN : Nat.Coprime m N) (hrN : Nat.Coprime r N)
    (hnN : Nat.Coprime n N) (hsN : Nat.Coprime s N)
    (ξ : DirichletCharacter ℂ q₁) :
    let ξ_ext : DirichletCharacter ℂ c' → DirichletCharacter ℂ (q₁ * c') := fun ψ =>
      DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
        DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ
    (if (N : ℤ) ∣ ((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s then
        Complex.exp (2 * Real.pi * Complex.I *
          (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) *
            ((j : ℂ) / (q : ℂ)))
      else 0) *
    Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ)) *
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ))) *
    ((roughInd z m : ℂ) * ξ m) * starRingEnd ℂ ((roughInd z r : ℂ) * ξ r) =
    (1 / (Nat.totient (c * N) : ℂ)) *
      ∑ η : DirichletCharacter ℂ c,
      ∑ ψ₁ : DirichletCharacter ℂ c',
      ∑ ψ₂ : DirichletCharacter ℂ c',
      ∑ ϑ₁ : DirichletCharacter ℂ q,
      ∑ ϑ₂ : DirichletCharacter ℂ q,
      ∑ χ : DirichletCharacter ℂ (c * N),
        gaussCharCoeff q (-j) ϑ₁ * starRingEnd ℂ (gaussCharCoeff q (-j) ϑ₂) *
          C_coeff c N j₁ χ η *
          ((ϑ₁ b' * ψ₁ b') * (ϑ₁ p_b * ψ₁ p_b) * ((roughInd z m : ℂ) * ξ_ext ψ₁ m) *
            OmegaChar c' N j₂ ψ₁ n * χ ((p_b * b' * m * n : ℕ) : ZMod (c * N))) *
          starRingEnd ℂ ((ϑ₂ a' * ψ₂ a') * (ϑ₂ p_a * ψ₂ p_a) * ((roughInd z r : ℂ) * ξ_ext ψ₂ r) *
            OmegaChar c' N j₂ ψ₂ s *
            (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹)
              ((p_a * a' * r * s : ℕ) : ZMod (c * N))) := by
  intro ξ_ext
  have : NeZero (c * N) := ⟨Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne N)⟩
  have : NeZero (q₁ * c') := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne c')⟩
  have hcop_rough : ∀ {d : ℕ}, isRough z d → Nat.Coprime d (q₁ * c') := by
    intro d hd
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd d (q₁ * c')).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hgt : z < p := hd.2 p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
    have hle : p ≤ q₁ * c' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (q₁ * c')))
      (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))
    omega
  by_cases hrm : isRough z m
  · by_cases hrr : isRough z r
    · have hbc' : Nat.Coprime (p_b * b') c' := by
        have := hb_cop'.2; rw [hq_eq] at this; exact (Nat.coprime_mul_iff_right.mp this).2
      have hac' : Nat.Coprime (p_a * a') c' := by
        have := ha_cop'.2; rw [hq_eq] at this; exact (Nat.coprime_mul_iff_right.mp this).2
      have hmc' : Nat.Coprime m c' := (Nat.coprime_mul_iff_right.mp (hcop_rough hrm)).2
      have hrc' : Nat.Coprime r c' := (Nat.coprime_mul_iff_right.mp (hcop_rough hrr)).2
      have hUVh : Nat.Coprime ((p_b * b' * m * n) * (p_a * a' * r * s)) N :=
        ((hb_cop'.1.mul_left hmN).mul_left hnN).mul_left ((ha_cop'.1.mul_left hrN).mul_left hsN)
      have huvc' : Nat.Coprime ((p_b * b' * m) * (p_a * a' * r)) c' :=
        (hbc'.mul_left hmc').mul_left (hac'.mul_left hrc')
      have h51 := major_arc_char_expansion (h := N) (q := q) (c := c) (c' := c')
        hq_eq hrad hc'N j j₁ j₂ hj_split
        (U := p_b * b' * m * n) (V := p_a * a' * r * s)
        (u₁ := p_b * b' * m) (u₂ := n) (v₁ := p_a * a' * r) (v₂ := s)
        rfl rfl hUVh huvc'
      have hcast_U : (((p_b * b' * m * n : ℕ) : ℤ)) = ((p_b * b' : ℕ) : ℤ) * m * n := by push_cast; ring
      have hcast_V : (((p_a * a' * r * s : ℕ) : ℤ)) = ((p_a * a' : ℕ) : ℤ) * r * s := by push_cast; ring
      rw [hcast_U, hcast_V] at h51
      have hexp_b : Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ)) =
          ∑ ϑ : DirichletCharacter ℂ q, ϑ ((p_b * b' : ℕ) : ZMod q) * gaussCharCoeff q (-j) ϑ := by
        simpa only [Int.cast_neg] using exp_rat_eq_sum_dirichletChar (-j) hb_cop'.2
      have hexp_a : Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ)) =
          ∑ ϑ : DirichletCharacter ℂ q, ϑ ((p_a * a' : ℕ) : ZMod q) * gaussCharCoeff q (-j) ϑ := by
        simpa only [Int.cast_neg] using exp_rat_eq_sum_dirichletChar (-j) ha_cop'.2
      rw [h51, hexp_b, hexp_a, map_sum]
      have hξ1 : ∀ ψ₁ : DirichletCharacter ℂ c', ξ_ext ψ₁ m = ξ m * ψ₁ m := fun ψ₁ =>
        changeLevel_mul_apply_of_coprime ξ ψ₁ (hcop_rough hrm)
      have hξ2 : ∀ ψ₂ : DirichletCharacter ℂ c', ξ_ext ψ₂ r = ξ r * ψ₂ r := fun ψ₂ =>
        changeLevel_mul_apply_of_coprime ξ ψ₂ (hcop_rough hrr)
      simp_rw [hξ1, hξ2]
      have hrew_mul : ∀ a b c d e f : ℂ, (a * b) * c * d * e * f = a * (b * (c * (d * (e * f)))) :=
        fun _ _ _ _ _ _ => by ring
      rw [hrew_mul]
      congr 1
      rw [Finset.sum_comm]
      have hsw : ∀ f : DirichletCharacter ℂ c → DirichletCharacter ℂ (c * N) →
            DirichletCharacter ℂ c' → DirichletCharacter ℂ c' → ℂ,
          (∑ η, ∑ χ, ∑ ψ₁, ∑ ψ₂, f η χ ψ₁ ψ₂) = ∑ η, ∑ ψ₁, ∑ ψ₂, ∑ χ, f η χ ψ₁ ψ₂ := fun f => by
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ψ₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ψ₂ _ => ?_
      rw [Finset.sum_mul]
      have hdist : ∀ (f : DirichletCharacter ℂ (c * N) → ℂ)
            (g₁ g₂ : DirichletCharacter ℂ q → ℂ) (K0 : ℂ),
          (∑ χ, f χ * ((∑ ϑ₁, g₁ ϑ₁) * ((∑ ϑ₂, g₂ ϑ₂) * K0))) =
          ∑ ϑ₁, ∑ ϑ₂, ∑ χ, f χ * g₁ ϑ₁ * g₂ ϑ₂ * K0 := fun f g₁ g₂ K0 => by
        trans ∑ χ, ∑ ϑ₁, ∑ ϑ₂, f χ * g₁ ϑ₁ * g₂ ϑ₂ * K0
        · refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ϑ₁ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ϑ₂ _ => by ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      refine (hdist
        (fun χ => C_coeff c N j₁ χ η * χ ((p_b * b' * m * n : ℕ) : ZMod (c * N)) *
          ψ₁ ((p_b * b' * m : ℕ) : ZMod c') * OmegaChar c' N j₂ ψ₁ n *
          starRingEnd ℂ ((χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹)
            ((p_a * a' * r * s : ℕ) : ZMod (c * N)) *
            ψ₂ ((p_a * a' * r : ℕ) : ZMod c') * OmegaChar c' N j₂ ψ₂ s))
        (fun ϑ₁ => ϑ₁ ((p_b * b' : ℕ) : ZMod q) * gaussCharCoeff q (-j) ϑ₁)
        (fun ϑ₂ => starRingEnd ℂ (ϑ₂ ((p_a * a' : ℕ) : ZMod q) * gaussCharCoeff q (-j) ϑ₂))
        (((roughInd z m : ℂ) * ξ m) * starRingEnd ℂ ((roughInd z r : ℂ) * ξ r))).trans ?_
      refine Finset.sum_congr rfl fun ϑ₁ _ => Finset.sum_congr rfl fun ϑ₂ _ =>
        Finset.sum_congr rfl fun χ _ => ?_
      have hψ1_m : ψ₁ ((p_b * b' * m : ℕ) : ZMod c') = ψ₁ p_b * ψ₁ b' * ψ₁ m := by
        push_cast; rw [map_mul, map_mul]
      have hψ2_m : ψ₂ ((p_a * a' * r : ℕ) : ZMod c') = ψ₂ p_a * ψ₂ a' * ψ₂ r := by
        push_cast; rw [map_mul, map_mul]
      have hϑ1_m : ϑ₁ ((p_b * b' : ℕ) : ZMod q) = ϑ₁ p_b * ϑ₁ b' := by
        push_cast; rw [map_mul]
      have hϑ2_m : ϑ₂ ((p_a * a' : ℕ) : ZMod q) = ϑ₂ p_a * ϑ₂ a' := by
        push_cast; rw [map_mul]
      rw [hψ1_m, hψ2_m, hϑ1_m, hϑ2_m]
      simp only [map_mul]
      ring
    · have h0 : roughInd z r = 0 := by unfold roughInd; rw [ite_eq_right hrr]
      simp only [h0, Complex.ofReal_zero, mul_zero, zero_mul, map_zero, Finset.sum_const_zero]
  · have h0 : roughInd z m = 0 := by unfold roughInd; rw [ite_eq_right hrm]
    simp only [h0, Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Abstract 8-by-6 sum swap and product factorization helper. -/
private lemma sum_factor_8_6 {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (s₄ : Finset ι₄) (s₅ : Finset ι₅) (s₆ : Finset ι₆)
    (sa₁ : Finset α₁) (sa₂ : Finset α₂) (sa₃ : Finset α₃) (sa₄ : Finset α₄)
    (sb₁ : Finset β₁) (sb₂ : Finset β₂) (sb₃ : Finset β₃) (sb₄ : Finset β₄)
    (A : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ι₆ → ℂ)
    (B : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ι₆ → β₁ → β₂ → β₃ → β₄ → ℂ)
    (C : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ι₆ → α₁ → α₂ → α₃ → α₄ → ℂ) :
    (∑ a₁ ∈ sa₁, ∑ a₂ ∈ sa₂, ∑ b₁ ∈ sb₁, ∑ b₂ ∈ sb₂, ∑ b₃ ∈ sb₃, ∑ a₃ ∈ sa₃, ∑ b₄ ∈ sb₄, ∑ a₄ ∈ sa₄,
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
        A i₁ i₂ i₃ i₄ i₅ i₆ * B i₁ i₂ i₃ i₄ i₅ i₆ b₁ b₂ b₃ b₄ *
          starRingEnd ℂ (C i₁ i₂ i₃ i₄ i₅ i₆ a₁ a₂ a₃ a₄)) =
    ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
      A i₁ i₂ i₃ i₄ i₅ i₆ *
        (∑ b₁ ∈ sb₁, ∑ b₂ ∈ sb₂, ∑ b₃ ∈ sb₃, ∑ b₄ ∈ sb₄, B i₁ i₂ i₃ i₄ i₅ i₆ b₁ b₂ b₃ b₄) *
        starRingEnd ℂ (∑ a₁ ∈ sa₁, ∑ a₂ ∈ sa₂, ∑ a₃ ∈ sa₃, ∑ a₄ ∈ sa₄,
          C i₁ i₂ i₃ i₄ i₅ i₆ a₁ a₂ a₃ a₄) := by
  set S_i := ((((s₁ ×ˢ s₂) ×ˢ s₃) ×ˢ s₄) ×ˢ s₅) ×ˢ s₆
  set S_b := ((sb₁ ×ˢ sb₂) ×ˢ sb₃) ×ˢ sb₄
  set S_a := ((sa₁ ×ˢ sa₂) ×ˢ sa₃) ×ˢ sa₄
  let Ai := fun x : ((((ι₁ × ι₂) × ι₃) × ι₄) × ι₅) × ι₆ =>
    A x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2
  let Bi := fun (x : ((((ι₁ × ι₂) × ι₃) × ι₄) × ι₅) × ι₆) (t : ((β₁ × β₂) × β₃) × β₄) =>
    B x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2 t.1.1.1 t.1.1.2 t.1.2 t.2
  let Ci := fun (x : ((((ι₁ × ι₂) × ι₃) × ι₄) × ι₅) × ι₆) (t : ((α₁ × α₂) × α₃) × α₄) =>
    C x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2 t.1.1.1 t.1.1.2 t.1.2 t.2
  have hL :
      (∑ a₁ ∈ sa₁, ∑ a₂ ∈ sa₂, ∑ b₁ ∈ sb₁, ∑ b₂ ∈ sb₂, ∑ b₃ ∈ sb₃, ∑ a₃ ∈ sa₃, ∑ b₄ ∈ sb₄, ∑ a₄ ∈ sa₄,
        ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
          A i₁ i₂ i₃ i₄ i₅ i₆ * B i₁ i₂ i₃ i₄ i₅ i₆ b₁ b₂ b₃ b₄ *
            starRingEnd ℂ (C i₁ i₂ i₃ i₄ i₅ i₆ a₁ a₂ a₃ a₄)) =
      ∑ x ∈ S_i, Ai x * (∑ tb ∈ S_b, Bi x tb) * starRingEnd ℂ (∑ ta ∈ S_a, Ci x ta) := by
    let S_o := ((((((sa₁ ×ˢ sa₂) ×ˢ sb₁) ×ˢ sb₂) ×ˢ sb₃) ×ˢ sa₃) ×ˢ sb₄) ×ˢ sa₄
    let go := fun (t : ((((((α₁ × α₂) × β₁) × β₂) × β₃) × α₃) × β₄) × α₄) x =>
      Ai x * Bi x (((t.1.1.1.1.1.2, t.1.1.1.1.2), t.1.1.1.2), t.1.2) *
        starRingEnd ℂ (Ci x (((t.1.1.1.1.1.1.1, t.1.1.1.1.1.1.2), t.1.1.2), t.2))
    have h1_i : ∀ a₁ a₂ b₁ b₂ b₃ a₃ b₄ a₄,
        (∑ x ∈ S_i, go (((((((a₁, a₂), b₁), b₂), b₃), a₃), b₄), a₄) x) =
        ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
          A i₁ i₂ i₃ i₄ i₅ i₆ * B i₁ i₂ i₃ i₄ i₅ i₆ b₁ b₂ b₃ b₄ *
            starRingEnd ℂ (C i₁ i₂ i₃ i₄ i₅ i₆ a₁ a₂ a₃ a₄) := fun _ _ _ _ _ _ _ _ => by
      dsimp only [S_i]
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product,
        Finset.sum_product, Finset.sum_product]
    have h1 : (∑ t ∈ S_o, ∑ x ∈ S_i, go t x) =
        ∑ a₁ ∈ sa₁, ∑ a₂ ∈ sa₂, ∑ b₁ ∈ sb₁, ∑ b₂ ∈ sb₂, ∑ b₃ ∈ sb₃, ∑ a₃ ∈ sa₃, ∑ b₄ ∈ sb₄, ∑ a₄ ∈ sa₄,
          ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
            A i₁ i₂ i₃ i₄ i₅ i₆ * B i₁ i₂ i₃ i₄ i₅ i₆ b₁ b₂ b₃ b₄ *
              starRingEnd ℂ (C i₁ i₂ i₃ i₄ i₅ i₆ a₁ a₂ a₃ a₄) := by
      dsimp only [S_o]
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product,
        Finset.sum_product, Finset.sum_product, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h1_i _ _ _ _ _ _ _ _
    rw [← h1, Finset.sum_comm]
    let e : ((((((α₁ × α₂) × β₁) × β₂) × β₃) × α₃) × β₄) × α₄ ≃
        ((((β₁ × β₂) × β₃) × β₄) × (((α₁ × α₂) × α₃) × α₄)) :=
      { toFun := fun t => ((((t.1.1.1.1.1.2, t.1.1.1.1.2), t.1.1.1.2), t.1.2),
                           (((t.1.1.1.1.1.1.1, t.1.1.1.1.1.1.2), t.1.1.2), t.2))
        invFun := fun u => (((((((u.2.1.1.1, u.2.1.1.2), u.1.1.1.1), u.1.1.1.2), u.1.1.2), u.2.1.2), u.1.2), u.2.2)
        left_inv := fun ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩ => rfl }
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq_in : (∑ t ∈ S_o, go t x) =
        ∑ u ∈ S_b ×ˢ S_a, Ai x * Bi x u.1 * starRingEnd ℂ (Ci x u.2) :=
      Finset.sum_equiv e (fun t => by simp only [S_o, S_b, S_a, e, Finset.mem_product, Equiv.coe_fn_mk]; tauto)
        (fun _ _ => rfl)
    rw [heq_in, Finset.sum_product, map_sum, Finset.mul_sum (s := S_b), Finset.sum_mul (s := S_b)]
    exact Finset.sum_congr rfl fun tb _ => (Finset.mul_sum S_a (fun ta => starRingEnd ℂ (Ci x ta)) (Ai x * Bi x tb)).symm
  rw [hL]
  simp only [S_i, S_b, S_a, Ai, Bi, Ci, Finset.sum_product]

/-- Exact character-factorization identity for the Mellin-approximated major-arc sum
of a fixed arc `(q, j)` (`q = c * c'`) and dyadic pair `(P_b, P_a)`. -/
private lemma major_arc_mellin_factor_eq
    {q c c' N z M M' N₀ N₀' q₁ P_b P_a : ℕ}
    [NeZero q] [NeZero c] [NeZero c'] [NeZero N] [NeZero q₁]
    (hq_eq : q = c * c')
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ N)
    (hc'N : Nat.Coprime c' N)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hPb : 1 ≤ P_b) (hPa : 1 ≤ P_a)
    (hq₁c'_le_z : q₁ * c' ≤ z)
    (j j₁ j₂ : ℤ)
    (hj_split : (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ))
    {P_set_b B'_set_b P_set_a B'_set_a : Finset ℕ}
    (hPb_pos : ∀ p ∈ P_set_b, 1 ≤ p) (hBb'_pos : ∀ b' ∈ B'_set_b, 1 ≤ b')
    (hPa_pos : ∀ p ∈ P_set_a, 1 ≤ p) (hBa'_pos : ∀ a' ∈ B'_set_a, 1 ≤ a')
    (hb_cop : ∀ b' ∈ B'_set_b, ∀ p ∈ P_set_b, Nat.Coprime (p * b') N ∧ Nat.Coprime (p * b') q)
    (ha_cop : ∀ a' ∈ B'_set_a, ∀ p ∈ P_set_a, Nat.Coprime (p * a') N ∧ Nat.Coprime (p * a') q)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ)
    {X_Y V : ℝ} (hXY : 0 < X_Y) (hV : 0 < V)
    {M_hat : ℝ → ℂ} (hM_cont : Continuous M_hat)
    {G_hat_b G_hat_a : ℕ → ℝ → ℂ}
    (hGb_cont : ∀ b' ∈ B'_set_b, Continuous (G_hat_b b'))
    (hGa_cont : ∀ a' ∈ B'_set_a, Continuous (G_hat_a a')) :
    let ξ_ext : DirichletCharacter ℂ c' → DirichletCharacter ℂ (q₁ * c') := fun ψ =>
      DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
        DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ
    let F₁ : DirichletCharacter ℂ q → DirichletCharacter ℂ c' → DirichletCharacter ℂ (c * N) → ℂ :=
      fun ϑ ψ χ =>
        sideFactor M M' N₀ N₀' z N P_b P_set_b B'_set_b
          (fun p => ϑ p * ψ p) (fun b' => ϑ b' * ψ b') (ξ_ext ψ)
          (fun n => β₁ n * OmegaChar c' N j₂ ψ n) X_Y V v M_hat G_hat_b χ
    let F₂ : DirichletCharacter ℂ q → DirichletCharacter ℂ c' → DirichletCharacter ℂ (c * N) → ℂ :=
      fun ϑ ψ χ =>
        sideFactor M M' N₀ N₀' z N P_a P_set_a B'_set_a
          (fun p => ϑ p * ψ p) (fun a' => ϑ a' * ψ a') (ξ_ext ψ)
          (fun s => β₂ s * OmegaChar c' N j₂ ψ s) X_Y V v M_hat G_hat_a χ
    (∑ a' ∈ B'_set_a, ∑ p_a ∈ P_set_a,
      ∑ b' ∈ B'_set_b, ∑ p_b ∈ P_set_b,
      ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
      ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
      ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
      ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
        majMellinTerm q N z P_b P_a j ξ v β₁ β₂ X_Y V M_hat G_hat_b G_hat_a a' p_a b' p_b m r n s) =
      (1 / (Nat.totient (c * N) : ℂ)) *
        ∑ η : DirichletCharacter ℂ c,
        ∑ ψ₁ : DirichletCharacter ℂ c',
        ∑ ψ₂ : DirichletCharacter ℂ c',
        ∑ ϑ₁ : DirichletCharacter ℂ q,
        ∑ ϑ₂ : DirichletCharacter ℂ q,
          gaussCharCoeff q (-j) ϑ₁ * starRingEnd ℂ (gaussCharCoeff q (-j) ϑ₂) *
            ∑ χ : DirichletCharacter ℂ (c * N),
              C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ *
                starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹)) := by
  intro ξ_ext F₁ F₂
  have : NeZero (c * N) := ⟨Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne N)⟩
  have : NeZero (q₁ * c') := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne c')⟩
  set MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
  set NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
  let A_c : DirichletCharacter ℂ c → DirichletCharacter ℂ c' → DirichletCharacter ℂ c' →
      DirichletCharacter ℂ q → DirichletCharacter ℂ q → DirichletCharacter ℂ (c * N) → ℂ :=
    fun η _ _ ϑ₁ ϑ₂ χ =>
      gaussCharCoeff q (-j) ϑ₁ * starRingEnd ℂ (gaussCharCoeff q (-j) ϑ₂) * C_coeff c N j₁ χ η
  let B_f : DirichletCharacter ℂ c → DirichletCharacter ℂ c' → DirichletCharacter ℂ c' →
      DirichletCharacter ℂ q → DirichletCharacter ℂ q → DirichletCharacter ℂ (c * N) →
      ℕ → ℕ → ℕ → ℕ → ℂ :=
    fun _ ψ₁ _ ϑ₁ _ χ b' p_b m n =>
      (ϑ₁ b' * ψ₁ b') * (ϑ₁ p_b * ψ₁ p_b) *
        (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ_ext ψ₁ m *
          (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
        (β₁ n * OmegaChar c' N j₂ ψ₁ n) * χ ((p_b * b' * m * n : ℕ) : ZMod (c * N)) *
        ((1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
          M_hat (-τ) * ((((p_b * b' * m * n : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ))) *
        ((1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
          G_hat_b b' (-u) * (((p_b : ℝ) / (P_b : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)))
  let C_f : DirichletCharacter ℂ c → DirichletCharacter ℂ c' → DirichletCharacter ℂ c' →
      DirichletCharacter ℂ q → DirichletCharacter ℂ q → DirichletCharacter ℂ (c * N) →
      ℕ → ℕ → ℕ → ℕ → ℂ :=
    fun η _ ψ₂ _ ϑ₂ χ a' p_a r s =>
      (ϑ₂ a' * ψ₂ a') * (ϑ₂ p_a * ψ₂ p_a) *
        (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ_ext ψ₂ r *
          (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
        (β₂ s * OmegaChar c' N j₂ ψ₂ s) *
        (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹)
          ((p_a * a' * r * s : ℕ) : ZMod (c * N)) *
        ((1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
          M_hat (-τ) * ((((p_a * a' * r * s : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ))) *
        ((1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
          G_hat_a a' (-u) * (((p_a : ℝ) / (P_a : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)))
  trans (1 / (Nat.totient (c * N) : ℂ)) *
      ∑ η : DirichletCharacter ℂ c, ∑ ψ₁ : DirichletCharacter ℂ c',
      ∑ ψ₂ : DirichletCharacter ℂ c', ∑ ϑ₁ : DirichletCharacter ℂ q,
      ∑ ϑ₂ : DirichletCharacter ℂ q, ∑ χ : DirichletCharacter ℂ (c * N),
        A_c η ψ₁ ψ₂ ϑ₁ ϑ₂ χ *
          (∑ b' ∈ B'_set_b, ∑ p_b ∈ P_set_b, ∑ m ∈ MF, ∑ n ∈ NF, B_f η ψ₁ ψ₂ ϑ₁ ϑ₂ χ b' p_b m n) *
          starRingEnd ℂ (∑ a' ∈ B'_set_a, ∑ p_a ∈ P_set_a, ∑ r ∈ MF, ∑ s ∈ NF,
            C_f η ψ₁ ψ₂ ϑ₁ ϑ₂ χ a' p_a r s)
  · rw [← sum_factor_8_6 Finset.univ Finset.univ Finset.univ Finset.univ Finset.univ Finset.univ
      B'_set_a P_set_a MF NF B'_set_b P_set_b MF NF A_c B_f C_f]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' ha' => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p_a hp_a => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' hb' => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p_b hp_b => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
    have hpt := major_arc_mellin_factor_pt hq_eq hrad hc'N hq₁c'_le_z j j₁ j₂ hj_split
      (hb_cop b' hb' p_b hp_b) (ha_cop a' ha' p_a hp_a)
      (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hr).2
      (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hs).2 ξ
    set IMb : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
      M_hat (-τ) * ((((p_b * b' * m * n : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) with hIMb
    set IGb : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
      G_hat_b b' (-u) * (((p_b : ℝ) / (P_b : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)) with hIGb
    set IMa : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ τ in (-V)..V,
      M_hat (-τ) * ((((p_a * a' * r * s : ℕ) : ℝ) / X_Y : ℝ) : ℂ) ^ (Complex.I * (τ : ℂ)) with hIMa
    set IGa : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ u in (-V)..V,
      G_hat_a a' (-u) * (((p_a : ℝ) / (P_a : ℝ) : ℝ) : ℂ) ^ (Complex.I * (u : ℂ)) with hIGa
    set Kb : ℂ := ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (m : ℂ) ^ (-Complex.I * (v : ℂ)) * β₁ n * IMb * IGb
    set Ka : ℂ := ((ArithmeticFunction.moebius r : ℤ) : ℂ) * (r : ℂ) ^ (-Complex.I * (v : ℂ)) * β₂ s * IMa * IGa
    have hmul := congrArg (fun w : ℂ => w * (Kb * starRingEnd ℂ Ka)) hpt
    dsimp only at hmul
    have hlhs :
        majMellinTerm q N z P_b P_a j ξ v β₁ β₂ X_Y V M_hat G_hat_b G_hat_a a' p_a b' p_b m r n s =
        ((if (N : ℤ) ∣ ((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s then
            Complex.exp (2 * Real.pi * Complex.I *
              (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) *
                ((j : ℂ) / (q : ℂ)))
          else 0) *
        Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ)) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ))) *
        ((roughInd z m : ℂ) * ξ m) * starRingEnd ℂ ((roughInd z r : ℂ) * ξ r)) *
        (Kb * starRingEnd ℂ Ka) := by
      dsimp only [majMellinTerm, Kb, Ka]
      rw [← hIMb, ← hIGb, ← hIMa, ← hIGa]
      simp only [RingHom.map_mul]; ring
    rw [hlhs, hmul, mul_assoc]
    congr 1
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ψ₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ψ₂ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ϑ₁ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ϑ₂ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [A_c, B_f, C_f, Kb, Ka, ξ_ext]
    rw [← hIMb, ← hIGb, ← hIMa, ← hIGa]
    simp only [RingHom.map_mul]; ring
  · congr 1
    refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ψ₁ _ =>
      Finset.sum_congr rfl fun ψ₂ _ => Finset.sum_congr rfl fun ϑ₁ _ =>
      Finset.sum_congr rfl fun ϑ₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hF1 := sideFactor_eq_expanded (M' := M') (N₀' := N₀') (z := z) (N := N) hM hN₀ hPb hPb_pos hBb'_pos
      (fun p => ϑ₁ p * ψ₁ p) (fun b' => ϑ₁ b' * ψ₁ b') (ξ_ext ψ₁)
      (fun n => β₁ n * OmegaChar c' N j₂ ψ₁ n) hXY hV v hM_cont hGb_cont χ
    have hF2 := sideFactor_eq_expanded (M' := M') (N₀' := N₀') (z := z) (N := N) hM hN₀ hPa hPa_pos hBa'_pos
      (fun p => ϑ₂ p * ψ₂ p) (fun a' => ϑ₂ a' * ψ₂ a') (ξ_ext ψ₂)
      (fun s => β₂ s * OmegaChar c' N j₂ ψ₂ s) hXY hV v hM_cont hGa_cont
      (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹)
    dsimp only [F₁, F₂, A_c, B_f, C_f]
    rw [hF1, hF2]; ring

/-- Main Mellin-factorized major-arc bound for a fixed arc `(q, j)` (`q = c * c'`) and dyadic pair
`(P_b, P_a)` via `major_arc_mellin_factor_eq`, Cauchy–Schwarz in `χ`, and `sum_sideFactor_sq_le`. -/
private lemma major_arc_mellin_main_bound
    {q c c' N z M M' N₀ N₀' q₁ P_b P_a : ℕ}
    [NeZero q] [NeZero c] [NeZero c'] [NeZero N] [NeZero q₁]
    (hq_eq : q = c * c')
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ N)
    (hc'N : Nat.Coprime c' N)
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀) (hPb : 1 ≤ P_b) (hPa : 1 ≤ P_a)
    (hq₁c'_le_z : q₁ * c' ≤ z)
    (j j₁ j₂ : ℤ)
    (hj_split : (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ))
    {P_set_b B'_set_b P_set_a B'_set_a : Finset ℕ}
    (hPb_pos : ∀ p ∈ P_set_b, 1 ≤ p) (hBb'_pos : ∀ b' ∈ B'_set_b, 1 ≤ b')
    (hPa_pos : ∀ p ∈ P_set_a, 1 ≤ p) (hBa'_pos : ∀ a' ∈ B'_set_a, 1 ≤ a')
    (hb_cop : ∀ b' ∈ B'_set_b, ∀ p ∈ P_set_b, Nat.Coprime (p * b') N ∧ Nat.Coprime (p * b') q)
    (ha_cop : ∀ a' ∈ B'_set_a, ∀ p ∈ P_set_a, Nat.Coprime (p * a') N ∧ Nat.Coprime (p * a') q)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ)
    {X_Y V C_M0 C_G0 J_bound : ℝ}
    (hXY : 0 < X_Y) (hV : 0 < V) (hCM0 : 0 ≤ C_M0) (hCG0 : 0 ≤ C_G0) (hJb : 0 ≤ J_bound)
    {M_hat : ℝ → ℂ} (hM_cont : Continuous M_hat) (hM_bdd : ∀ t, ‖M_hat t‖ ≤ C_M0)
    {G_hat_b G_hat_a : ℕ → ℝ → ℂ}
    (hGb_cont : ∀ b' ∈ B'_set_b, Continuous (G_hat_b b'))
    (hGb_bdd : ∀ b' ∈ B'_set_b, ∀ t, ‖G_hat_b b' t‖ ≤ C_G0)
    (hGa_cont : ∀ a' ∈ B'_set_a, Continuous (G_hat_a a'))
    (hGa_bdd : ∀ a' ∈ B'_set_a, ∀ t, ‖G_hat_a a' t‖ ≤ C_G0)
    (hJ_b : ∀ (ϑ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c') (u : ℝ),
      u ∈ Set.Icc (-V) V →
      ∑ χ : DirichletCharacter ℂ (c * N),
        ∫ τ in (-V)..V,
          ‖P_tilde P_b P_set_b (fun p => ϑ p * ψ p) χ (τ + u) *
            M_tilde_twisted M M' z N
              (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₁ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
        J_bound)
    (hJ_a : ∀ (ϑ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c') (u : ℝ),
      u ∈ Set.Icc (-V) V →
      ∑ χ : DirichletCharacter ℂ (c * N),
        ∫ τ in (-V)..V,
          ‖P_tilde P_a P_set_a (fun p => ϑ p * ψ p) χ (τ + u) *
            M_tilde_twisted M M' z N
              (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₂ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
        J_bound) :
    ‖∑ a' ∈ B'_set_a, ∑ p_a ∈ P_set_a,
      ∑ b' ∈ B'_set_b, ∑ p_b ∈ P_set_b,
      ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
      ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
      ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
      ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
        majMellinTerm q N z P_b P_a j ξ v β₁ β₂ X_Y V M_hat G_hat_b G_hat_a a' p_a b' p_b m r n s‖ ≤
      ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
        ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 *
          (((B'_set_b.card : ℝ) * (P_b : ℝ)) * ((B'_set_a.card : ℝ) * (P_a : ℝ))) *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound) := by
  have : NeZero (c * N) := ⟨Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne N)⟩
  have : NeZero (q₁ * c') := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne c')⟩
  have hfactor := major_arc_mellin_factor_eq (M' := M') (N₀' := N₀') hq_eq hrad hc'N hM hN₀ hPb hPa
    hq₁c'_le_z j j₁ j₂ hj_split hPb_pos hBb'_pos hPa_pos hBa'_pos hb_cop ha_cop ξ v β₁ β₂ hXY hV
    hM_cont hGb_cont hGa_cont
  dsimp only at hfactor
  let ξ_ext : DirichletCharacter ℂ c' → DirichletCharacter ℂ (q₁ * c') := fun ψ =>
    DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
      DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ
  let F₁ : DirichletCharacter ℂ q → DirichletCharacter ℂ c' → DirichletCharacter ℂ (c * N) → ℂ :=
    fun ϑ ψ χ =>
      sideFactor M M' N₀ N₀' z N P_b P_set_b B'_set_b
        (fun p => ϑ p * ψ p) (fun b' => ϑ b' * ψ b') (ξ_ext ψ)
        (fun n => β₁ n * OmegaChar c' N j₂ ψ n) X_Y V v M_hat G_hat_b χ
  let F₂ : DirichletCharacter ℂ q → DirichletCharacter ℂ c' → DirichletCharacter ℂ (c * N) → ℂ :=
    fun ϑ ψ χ =>
      sideFactor M M' N₀ N₀' z N P_a P_set_a B'_set_a
        (fun p => ϑ p * ψ p) (fun a' => ϑ a' * ψ a') (ξ_ext ψ)
        (fun s => β₂ s * OmegaChar c' N j₂ ψ s) X_Y V v M_hat G_hat_a χ
  rw [hfactor, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have hF1_sq : ∀ (ϑ₁ : DirichletCharacter ℂ q) (ψ₁ : DirichletCharacter ℂ c'),
      ∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ ^ 2 ≤
        (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * ((B'_set_b.card : ℝ) * (P_b : ℝ)) ^ 2 *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound := fun ϑ₁ ψ₁ =>
    sum_sideFactor_sq_le hPb hPb_pos hBb'_pos (fun p => ϑ₁ p * ψ₁ p)
      (fun b' => ϑ₁ b' * ψ₁ b')
      (fun b' _ => by
        rw [norm_mul]
        exact (mul_le_mul (DirichletCharacter.norm_le_one ϑ₁ _) (DirichletCharacter.norm_le_one ψ₁ _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (ξ_ext ψ₁) (fun n => β₁ n * OmegaChar c' N j₂ ψ₁ n) hXY hV hCM0 hCG0 v
      hM_bdd hGb_bdd (hJ_b ϑ₁ ψ₁)
  have hF2_sq : ∀ (ϑ₂ : DirichletCharacter ℂ q) (ψ₂ : DirichletCharacter ℂ c'),
      ∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ χ‖ ^ 2 ≤
        (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * ((B'_set_a.card : ℝ) * (P_a : ℝ)) ^ 2 *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound := fun ϑ₂ ψ₂ =>
    sum_sideFactor_sq_le hPa hPa_pos hBa'_pos (fun p => ϑ₂ p * ψ₂ p)
      (fun a' => ϑ₂ a' * ψ₂ a')
      (fun a' _ => by
        rw [norm_mul]
        exact (mul_le_mul (DirichletCharacter.norm_le_one ϑ₂ _) (DirichletCharacter.norm_le_one ψ₂ _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (ξ_ext ψ₂) (fun s => β₂ s * OmegaChar c' N j₂ ψ₂ s) hXY hV hCM0 hCG0 v
      hM_bdd hGa_bdd (hJ_a ϑ₂ ψ₂)
  set K_fac : ℝ := (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound
  have hK_nn : 0 ≤ K_fac :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (mul_nonneg (nn_ofNat 2) hV.le) 3)) hJb
  set Bb_sc : ℝ := (B'_set_b.card : ℝ) * (P_b : ℝ)
  set Ba_sc : ℝ := (B'_set_a.card : ℝ) * (P_a : ℝ)
  have hBb_nn : 0 ≤ Bb_sc := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hBa_nn : 0 ≤ Ba_sc := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hinner_le : ∀ (η : DirichletCharacter ℂ c) (ψ₁ ψ₂ : DirichletCharacter ℂ c')
      (ϑ₁ ϑ₂ : DirichletCharacter ℂ q),
      ‖gaussCharCoeff q (-j) ϑ₁ * starRingEnd ℂ (gaussCharCoeff q (-j) ϑ₂) *
        ∑ χ : DirichletCharacter ℂ (c * N),
          C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ *
            starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹))‖ ≤
        (c : ℝ) * (Bb_sc * Ba_sc * K_fac) := by
    intro η ψ₁ ψ₂ ϑ₁ ϑ₂
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hg1 : ‖gaussCharCoeff q (-j) ϑ₁‖ * ‖gaussCharCoeff q (-j) ϑ₂‖ ≤ 1 :=
      (mul_le_mul (norm_gaussCharCoeff_le_one q (-j) ϑ₁) (norm_gaussCharCoeff_le_one q (-j) ϑ₂)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    set shift : DirichletCharacter ℂ (c * N) := DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹
    have hshift_sum :
        ∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ (χ * shift)‖ ^ 2 =
        ∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ χ‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.mulRight shift) _ _ (fun _ => rfl)
    have hcs :
        ∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ * ‖F₂ ϑ₂ ψ₂ (χ * shift)‖ ≤
          Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ ^ 2) *
          Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ χ‖ ^ 2) := by
      rw [← hshift_sum, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun χ => ‖F₁ ϑ₁ ψ₁ χ‖)
          (fun χ => ‖F₂ ϑ₂ ψ₂ (χ * shift)‖))
    have hsum_χ :
        ‖∑ χ : DirichletCharacter ℂ (c * N),
            C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ * starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * shift))‖ ≤
        (c : ℝ) * (Bb_sc * Ba_sc * K_fac) := by
      have hsq1 : Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ ^ 2) ≤
          Bb_sc * Real.sqrt K_fac := by
        calc Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ ^ 2)
            ≤ Real.sqrt (Bb_sc ^ 2 * K_fac) :=
              Real.sqrt_le_sqrt ((hF1_sq ϑ₁ ψ₁).trans_eq (by dsimp only [K_fac, Bb_sc]; ring))
          _ = Bb_sc * Real.sqrt K_fac := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBb_nn]
      have hsq2 : Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ χ‖ ^ 2) ≤
          Ba_sc * Real.sqrt K_fac := by
        calc Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ χ‖ ^ 2)
            ≤ Real.sqrt (Ba_sc ^ 2 * K_fac) :=
              Real.sqrt_le_sqrt ((hF2_sq ϑ₂ ψ₂).trans_eq (by dsimp only [K_fac, Ba_sc]; ring))
          _ = Ba_sc * Real.sqrt K_fac := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBa_nn]
      calc ‖∑ χ : DirichletCharacter ℂ (c * N),
              C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ * starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * shift))‖
          ≤ ∑ χ : DirichletCharacter ℂ (c * N),
              ‖C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ * starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * shift))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ χ : DirichletCharacter ℂ (c * N),
              (c : ℝ) * (‖F₁ ϑ₁ ψ₁ χ‖ * ‖F₂ ϑ₂ ψ₂ (χ * shift)‖) := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_C_coeff_le c N j₁ χ η) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (c : ℝ) * ∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ * ‖F₂ ϑ₂ ψ₂ (χ * shift)‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (c : ℝ) * (Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₁ ϑ₁ ψ₁ χ‖ ^ 2) *
              Real.sqrt (∑ χ : DirichletCharacter ℂ (c * N), ‖F₂ ϑ₂ ψ₂ χ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg c)
        _ ≤ (c : ℝ) * ((Bb_sc * Real.sqrt K_fac) * (Ba_sc * Real.sqrt K_fac)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (mul_nonneg hBb_nn (Real.sqrt_nonneg _)))
              (Nat.cast_nonneg c)
        _ = (c : ℝ) * (Bb_sc * Ba_sc * K_fac) := by
            congr 1
            calc (Bb_sc * Real.sqrt K_fac) * (Ba_sc * Real.sqrt K_fac)
                = Bb_sc * Ba_sc * (Real.sqrt K_fac * Real.sqrt K_fac) := by ring
              _ = Bb_sc * Ba_sc * K_fac := by rw [Real.mul_self_sqrt hK_nn]
    exact (mul_le_mul hg1 hsum_χ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcard_le : ∀ m : ℕ, [NeZero m] → (Fintype.card (DirichletCharacter ℂ m) : ℝ) ≤ (m : ℝ) := by
    intro m _
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
    rw [Nat.card_eq_fintype_card] at h
    have htot : m.totient ≤ m := Nat.totient_le m
    exact_mod_cast (h ▸ htot)
  have hsum_all :
      ‖∑ η : DirichletCharacter ℂ c, ∑ ψ₁ : DirichletCharacter ℂ c',
        ∑ ψ₂ : DirichletCharacter ℂ c', ∑ ϑ₁ : DirichletCharacter ℂ q,
        ∑ ϑ₂ : DirichletCharacter ℂ q,
          gaussCharCoeff q (-j) ϑ₁ * starRingEnd ℂ (gaussCharCoeff q (-j) ϑ₂) *
            ∑ χ : DirichletCharacter ℂ (c * N),
              C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ *
                starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹))‖ ≤
      ((c : ℝ) * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2) * ((c : ℝ) * (Bb_sc * Ba_sc * K_fac)) := by
    calc _ ≤ ∑ η : DirichletCharacter ℂ c, ∑ ψ₁ : DirichletCharacter ℂ c',
              ∑ ψ₂ : DirichletCharacter ℂ c', ∑ ϑ₁ : DirichletCharacter ℂ q,
              ∑ ϑ₂ : DirichletCharacter ℂ q,
                ‖gaussCharCoeff q (-j) ϑ₁ * starRingEnd ℂ (gaussCharCoeff q (-j) ϑ₂) *
                  ∑ χ : DirichletCharacter ℂ (c * N),
                    C_coeff c N j₁ χ η * F₁ ϑ₁ ψ₁ χ *
                      starRingEnd ℂ (F₂ ϑ₂ ψ₂ (χ * DirichletCharacter.changeLevel (dvd_mul_right c N) η⁻¹))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))))
      _ ≤ ∑ _η : DirichletCharacter ℂ c, ∑ _ψ₁ : DirichletCharacter ℂ c',
            ∑ _ψ₂ : DirichletCharacter ℂ c', ∑ _ϑ₁ : DirichletCharacter ℂ q,
            ∑ _ϑ₂ : DirichletCharacter ℂ q, ((c : ℝ) * (Bb_sc * Ba_sc * K_fac)) :=
          Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun ψ₁ _ =>
            Finset.sum_le_sum fun ψ₂ _ => Finset.sum_le_sum fun ϑ₁ _ =>
              Finset.sum_le_sum fun ϑ₂ _ => hinner_le η ψ₁ ψ₂ ϑ₁ ϑ₂
      _ = ((Fintype.card (DirichletCharacter ℂ c) : ℝ) *
            (Fintype.card (DirichletCharacter ℂ c') : ℝ) ^ 2 *
            (Fintype.card (DirichletCharacter ℂ q) : ℝ) ^ 2) *
            ((c : ℝ) * (Bb_sc * Ba_sc * K_fac)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ((c : ℝ) * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2) * ((c : ℝ) * (Bb_sc * Ba_sc * K_fac)) := by
          have hc_le := hcard_le c
          have hc'_le := pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard_le c') 2
          have hq_le := pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard_le q) 2
          have h12 : (Fintype.card (DirichletCharacter ℂ c) : ℝ) *
              (Fintype.card (DirichletCharacter ℂ c') : ℝ) ^ 2 ≤ (c : ℝ) * (c' : ℝ) ^ 2 :=
            mul_le_mul hc_le hc'_le (sq_nonneg _) (Nat.cast_nonneg c)
          have h123 : (Fintype.card (DirichletCharacter ℂ c) : ℝ) *
              (Fintype.card (DirichletCharacter ℂ c') : ℝ) ^ 2 *
              (Fintype.card (DirichletCharacter ℂ q) : ℝ) ^ 2 ≤ (c : ℝ) * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 :=
            mul_le_mul h12 hq_le (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg c) (sq_nonneg _))
          exact mul_le_mul_of_nonneg_right h123
            (mul_nonneg (Nat.cast_nonneg c) (mul_nonneg (mul_nonneg hBb_nn hBa_nn) hK_nn))
  calc (Nat.totient (c * N) : ℝ)⁻¹ * _
      ≤ (Nat.totient (c * N) : ℝ)⁻¹ *
          (((c : ℝ) * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2) * ((c : ℝ) * (Bb_sc * Ba_sc * K_fac))) :=
        mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
          ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 *
            (((B'_set_b.card : ℝ) * (P_b : ℝ)) * ((B'_set_a.card : ℝ) * (P_a : ℝ))) *
            ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound) := by
        dsimp only [K_fac, Bb_sc, Ba_sc]; ring

private lemma coprime_of_primeFactors_gt {a q : ℕ} (hq : 1 ≤ q)
    (hgt : ∀ r : ℕ, r.Prime → r ∣ a → q < r) : Nat.Coprime a q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let r := (Nat.gcd a q).minFac
  have hr : r.Prime := Nat.minFac_prime hne
  have hra : r ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hrq : r ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hle : r ≤ q := Nat.le_of_dvd (by omega) hrq
  have := hgt r hr hra
  omega

private lemma integral_finsetSum_continuous {ι : Type*} {a b : ℝ} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x :=
  intervalIntegral.integral_finsetSum fun i hi => (hf i hi).intervalIntegrable a b

private lemma integral_sum6_continuous {α₁ α₂ α₃ α₄ α₅ α₆ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (s₆ : Finset α₆)
    {a b : ℝ} (F : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ℝ → ℂ)
    (hF : ∀ i₁ ∈ s₁, ∀ i₂ ∈ s₂, ∀ i₃ ∈ s₃, ∀ i₄ ∈ s₄, ∀ i₅ ∈ s₅, ∀ i₆ ∈ s₆,
      Continuous (F i₁ i₂ i₃ i₄ i₅ i₆)) :
    (∫ x in a..b, ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
        F i₁ i₂ i₃ i₄ i₅ i₆ x) =
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
        ∫ x in a..b, F i₁ i₂ i₃ i₄ i₅ i₆ x := by
  rw [integral_finsetSum_continuous _ fun i₁ h₁ =>
    continuous_finsetSum _ fun i₂ h₂ => continuous_finsetSum _ fun i₃ h₃ =>
      continuous_finsetSum _ fun i₄ h₄ => continuous_finsetSum _ fun i₅ h₅ =>
        continuous_finsetSum _ fun i₆ h₆ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄ i₅ h₅ i₆ h₆]
  refine Finset.sum_congr rfl fun i₁ h₁ => ?_
  rw [integral_finsetSum_continuous _ fun i₂ h₂ =>
    continuous_finsetSum _ fun i₃ h₃ => continuous_finsetSum _ fun i₄ h₄ =>
      continuous_finsetSum _ fun i₅ h₅ => continuous_finsetSum _ fun i₆ h₆ =>
        hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄ i₅ h₅ i₆ h₆]
  refine Finset.sum_congr rfl fun i₂ h₂ => ?_
  rw [integral_finsetSum_continuous _ fun i₃ h₃ =>
    continuous_finsetSum _ fun i₄ h₄ => continuous_finsetSum _ fun i₅ h₅ =>
      continuous_finsetSum _ fun i₆ h₆ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄ i₅ h₅ i₆ h₆]
  refine Finset.sum_congr rfl fun i₃ h₃ => ?_
  rw [integral_finsetSum_continuous _ fun i₄ h₄ =>
    continuous_finsetSum _ fun i₅ h₅ => continuous_finsetSum _ fun i₆ h₆ =>
      hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄ i₅ h₅ i₆ h₆]
  refine Finset.sum_congr rfl fun i₄ h₄ => ?_
  rw [integral_finsetSum_continuous _ fun i₅ h₅ =>
    continuous_finsetSum _ fun i₆ h₆ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄ i₅ h₅ i₆ h₆]
  refine Finset.sum_congr rfl fun i₅ h₅ =>
    integral_finsetSum_continuous _ fun i₆ h₆ => hF i₁ h₁ i₂ h₂ i₃ h₃ i₄ h₄ i₅ h₅ i₆ h₆

private lemma norm_moebius_rough_twist_le_one {q₁ z d : ℕ} (hd : 1 ≤ d)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) :
    ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) * (roughInd z d : ℂ) * ξ d *
      (d : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ 1 := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
    Real.norm_eq_abs, ← Complex.ofReal_natCast d,
    norm_ofReal_cpow_neg_I_mul (by exact_mod_cast hd) v, mul_one]
  have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  have h2 : |roughInd z d| ≤ 1 := abs_roughInd_le_one z d
  have h3 : ‖ξ d‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
  have h12 : |(ArithmeticFunction.moebius d : ℝ)| * |roughInd z d| ≤ 1 :=
    (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma norm_majCoeff_le {q₁ z m r : ℕ} (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    {B_η B_β : ℝ} (hBη : 0 ≤ B_η) (hBβ : 0 ≤ B_β)
    {η_a η_b : ℝ} (hη_a : |η_a| ≤ B_η) (hη_b : |η_b| ≤ B_η)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) {β₁n β₂s : ℂ}
    (hβ₁ : ‖β₁n‖ ≤ B_β) (hβ₂ : ‖β₂s‖ ≤ B_β) :
    ‖(η_a : ℂ) * (η_b : ℂ) *
      (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
        (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
      starRingEnd ℂ (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
        (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
      β₁n * starRingEnd ℂ β₂s‖ ≤ B_η ^ 2 * B_β ^ 2 := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_conj, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hη2 : |η_a| * |η_b| ≤ B_η ^ 2 := by
    rw [sq]; exact mul_le_mul hη_a hη_b (abs_nonneg _) hBη
  have hmr1 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
      (m : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ 1 := norm_moebius_rough_twist_le_one hm1 ξ v
  have hmr2 : ‖((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
      (r : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ 1 := norm_moebius_rough_twist_le_one hr1 ξ v
  have h1 : |η_a| * |η_b| *
      ‖((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
        (m : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ B_η ^ 2 :=
    (mul_le_mul hη2 hmr1 (norm_nonneg _) (sq_nonneg B_η)).trans_eq (mul_one _)
  have h2 : |η_a| * |η_b| *
      ‖((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
        (m : ℂ) ^ (-Complex.I * (v : ℂ))‖ *
      ‖((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
        (r : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ B_η ^ 2 :=
    (mul_le_mul h1 hmr2 (norm_nonneg _) (sq_nonneg B_η)).trans_eq (mul_one _)
  have h3 : |η_a| * |η_b| *
      ‖((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
        (m : ℂ) ^ (-Complex.I * (v : ℂ))‖ *
      ‖((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
        (r : ℂ) ^ (-Complex.I * (v : ℂ))‖ * ‖β₁n‖ ≤ B_η ^ 2 * B_β :=
    mul_le_mul h2 hβ₁ (norm_nonneg _) (sq_nonneg B_η)
  exact (mul_le_mul h3 hβ₂ (norm_nonneg _) (mul_nonneg (sq_nonneg B_η) hBβ)).trans_eq (by ring)

private lemma norm_sum4_le {α₁ α₂ α₃ α₄ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄)
    (f : α₁ → α₂ → α₃ → α₄ → ℂ) :
    ‖∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, f i₁ i₂ i₃ i₄‖ ≤
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ‖f i₁ i₂ i₃ i₄‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))

private lemma norm_sum6_le {α₁ α₂ α₃ α₄ α₅ α₆ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (s₆ : Finset α₆)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ℂ) :
    ‖∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, f i₁ i₂ i₃ i₄ i₅ i₆‖ ≤
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ‖f i₁ i₂ i₃ i₄ i₅ i₆‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum4_le s₃ s₄ s₅ s₆ _))

private lemma norm_sum8_le {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄)
    (s₅ : Finset α₅) (s₆ : Finset α₆) (s₇ : Finset α₇) (s₈ : Finset α₈)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → ℂ) :
    ‖∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ∑ i₇ ∈ s₇, ∑ i₈ ∈ s₈,
        f i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈‖ ≤
      ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ∑ i₇ ∈ s₇, ∑ i₈ ∈ s₈,
        ‖f i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum6_le s₃ s₄ s₅ s₆ s₇ s₈ _))

private lemma sum4_const_mul {α₁ α₂ α₃ α₄ R : Type*} [Semiring R]
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄)
    (c : R) (f : α₁ → α₂ → α₃ → α₄ → R) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, c * f i₁ i₂ i₃ i₄) =
      c * ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, f i₁ i₂ i₃ i₄ := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

private lemma sum6_const_mul {α₁ α₂ α₃ α₄ α₅ α₆ R : Type*} [Semiring R]
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (s₆ : Finset α₆)
    (c : R) (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → R) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, c * f i₁ i₂ i₃ i₄ i₅ i₆) =
      c * ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, f i₁ i₂ i₃ i₄ i₅ i₆ := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => sum4_const_mul s₃ s₄ s₅ s₆ c _

private lemma sum4_sub {α₁ α₂ α₃ α₄ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄)
    (f g : α₁ → α₂ → α₃ → α₄ → ℂ) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, f i₁ i₂ i₃ i₄) -
      (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, g i₁ i₂ i₃ i₄) =
    ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, (f i₁ i₂ i₃ i₄ - g i₁ i₂ i₃ i₄) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib _ _).symm

private lemma sum6_sub {α₁ α₂ α₃ α₄ α₅ α₆ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (s₆ : Finset α₆)
    (f g : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → ℂ) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, f i₁ i₂ i₃ i₄ i₅ i₆) -
      (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, g i₁ i₂ i₃ i₄ i₅ i₆) =
    ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
      (f i₁ i₂ i₃ i₄ i₅ i₆ - g i₁ i₂ i₃ i₄ i₅ i₆) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => sum4_sub s₃ s₄ s₅ s₆ _ _

private lemma sum8_sub {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃) (s₄ : Finset α₄)
    (s₅ : Finset α₅) (s₆ : Finset α₆) (s₇ : Finset α₇) (s₈ : Finset α₈)
    (f g : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → ℂ) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ∑ i₇ ∈ s₇, ∑ i₈ ∈ s₈,
        f i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈) -
      (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ∑ i₇ ∈ s₇, ∑ i₈ ∈ s₈,
        g i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈) =
    ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ∑ i₇ ∈ s₇, ∑ i₈ ∈ s₈,
      (f i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈ - g i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₈) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => sum6_sub s₃ s₄ s₅ s₆ s₇ s₈ _ _

private lemma sum6_comm_inner {α₁ α₂ α₃ α₄ α₅ α₆ β : Type*}
    (s₁ : Finset α₁) (s₂ : Finset α₂) (s₃ : Finset α₃)
    (s₄ : Finset α₄) (s₅ : Finset α₅) (s₆ : Finset α₆) (t : Finset β)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → β → ℂ) :
    (∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆, ∑ x ∈ t,
        f i₁ i₂ i₃ i₄ i₅ i₆ x) =
    ∑ x ∈ t, ∑ i₁ ∈ s₁, ∑ i₂ ∈ s₂, ∑ i₃ ∈ s₃, ∑ i₄ ∈ s₄, ∑ i₅ ∈ s₅, ∑ i₆ ∈ s₆,
        f i₁ i₂ i₃ i₄ i₅ i₆ x := by
  let S := ((((s₁ ×ˢ s₂) ×ˢ s₃) ×ˢ s₄) ×ˢ s₅) ×ˢ s₆
  let g : ((((α₁ × α₂) × α₃) × α₄) × α₅) × α₆ → β → ℂ := fun p x =>
    f p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2 x
  have h1 : (∑ p ∈ S, ∑ x ∈ t, g p x) = ∑ x ∈ t, ∑ p ∈ S, g p x := Finset.sum_comm
  dsimp only [S] at h1
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product,
    Finset.sum_product] at h1
  refine h1.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product,
    Finset.sum_product]

/-- Exact exponential factorization for a single 6-tuple `(a, b, m, r, n, s)` with
`N ∣ b m n - a r s`, separating the rational phase `j / q`, the `w_b, w_a` phase `lam`, and
the `x_b, x_a` phases `-ω ρ_b, -ω ρ_a`. -/
private lemma single_freq_exp_factor {a b m r n s N X q : ℕ}
    (hN : 1 ≤ N) (hX : 1 ≤ X) (_hq : 1 ≤ q)
    (hdvd : (N : ℤ) ∣ (b : ℤ) * m * n - (a : ℤ) * r * s)
    {Y ω u_f ρ_b x_b ρ_a x_a : ℝ} (_hY : 0 < Y) (j : ℤ)
    (η_bump : ℝ → ℝ)
    (hρb : ρ_b * x_b = (b : ℝ) / Y) (hρa : ρ_a * x_a = (a : ℝ) / Y)
    (hw_b : smoothBumpHalf32 (((b * m * n : ℕ) : ℝ) / ((X : ℝ) * Y)) = 1)
    (hw_a : smoothBumpHalf32 (((a * r * s : ℕ) : ℝ) / ((X : ℝ) * Y)) = 1) :
    let w_b : ℝ := ((b * m * n : ℕ) : ℝ) / ((X : ℝ) * Y)
    let w_a : ℝ := ((a * r * s : ℕ) : ℝ) / ((X : ℝ) * Y)
    let lam : ℝ := (u_f + ω) * ((X : ℝ) / (N : ℝ))
    (η_bump ((a : ℝ) / Y) : ℂ) * (η_bump ((b : ℝ) / Y) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) *
        ((((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) / Y : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
        (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I *
      (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ)) * ((j : ℂ) / (q : ℂ))) *
    Complex.exp (2 * Real.pi * Complex.I * ((-j * (b : ℤ)) : ℂ) / (q : ℂ)) *
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((-j * (a : ℤ)) : ℂ) / (q : ℂ))) *
    ((smoothBumpHalf32 w_b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (w_b : ℂ))) *
    ((η_bump (ρ_b * x_b) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ω * ρ_b : ℝ) : ℂ) * (x_b : ℂ))) *
    starRingEnd ℂ ((smoothBumpHalf32 w_a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (w_a : ℂ))) *
    starRingEnd ℂ ((η_bump (ρ_a * x_a) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ω * ρ_a : ℝ) : ℂ) * (x_a : ℂ))) := by
  intro w_b w_a lam
  rw [hw_b, hw_a, hρb, hρa]
  simp only [Complex.ofReal_one, one_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  set t_tilde : ℤ := ((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)
  have ht_mul : (N : ℤ) * t_tilde = (b : ℤ) * m * n - (a : ℤ) * r * s :=
    Int.mul_ediv_cancel' hdvd
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX0 : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_eq : (t_tilde : ℂ) =
      (((b : ℂ) * (m : ℂ) * (n : ℂ)) - ((a : ℂ) * (r : ℂ) * (s : ℂ))) / (N : ℂ) := by
    have htC : (N : ℂ) * (t_tilde : ℂ) = (b : ℂ) * (m : ℂ) * (n : ℂ) - (a : ℂ) * (r : ℂ) * (s : ℂ) := by
      exact_mod_cast ht_mul
    rw [eq_div_iff hN0, mul_comm]; exact htC
  have hwb_eq : (w_b : ℂ) = ((b : ℂ) * (m : ℂ) * (n : ℂ)) / ((X : ℂ) * (Y : ℂ)) := by
    dsimp only [w_b]; push_cast; rfl
  have hwa_eq : (w_a : ℂ) = ((a : ℂ) * (r : ℂ) * (s : ℂ)) / ((X : ℂ) * (Y : ℂ)) := by
    dsimp only [w_a]; push_cast; rfl
  have hρbC : (ρ_b : ℂ) * (x_b : ℂ) = (b : ℂ) / (Y : ℂ) := by exact_mod_cast hρb
  have hρaC : (ρ_a : ℂ) * (x_a : ℂ) = (a : ℂ) / (Y : ℂ) := by exact_mod_cast hρa
  have hrearr_lhs : ∀ (c1 c2 e1 e2 : ℂ),
      c1 * c2 * Complex.exp e1 * Complex.exp e2 = (c1 * c2) * Complex.exp (e1 + e2) :=
    fun _ _ _ _ => by rw [Complex.exp_add]; ring
  have hrearr_rhs : ∀ (c1 c2 e1 e2 e3 e4 e5 e6 e7 : ℂ),
      Complex.exp e1 * Complex.exp e2 * Complex.exp e3 * Complex.exp e4 *
        (c2 * Complex.exp e5) * Complex.exp e6 * (c1 * Complex.exp e7) =
      (c1 * c2) * Complex.exp (e1 + e2 + e3 + e4 + e5 + e6 + e7) :=
    fun _ _ _ _ _ _ _ _ _ => by simp only [Complex.exp_add]; ring
  rw [hrearr_lhs, hrearr_rhs]
  congr 2
  simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast,
    map_intCast, map_ofNat]
  push_cast
  dsimp only [lam]
  push_cast
  rw [hwb_eq, hwa_eq]
  have h1 : (ω : ℂ) * (ρ_b : ℂ) * (x_b : ℂ) = (ω : ℂ) * ((b : ℂ) / (Y : ℂ)) := by
    rw [mul_assoc, hρbC]
  have h2 : (ω : ℂ) * (ρ_a : ℂ) * (x_a : ℂ) = (ω : ℂ) * ((a : ℂ) / (Y : ℂ)) := by
    rw [mul_assoc, hρaC]
  have h3 : 2 * (Real.pi : ℂ) * (-Complex.I) * (-(ω : ℂ) * (ρ_a : ℂ)) * (x_a : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((ω : ℂ) * ((a : ℂ) / (Y : ℂ))) := by
    rw [← h2]; ring
  have h4 : 2 * (Real.pi : ℂ) * Complex.I * (-(ω : ℂ) * (ρ_b : ℂ)) * (x_b : ℂ) =
      -(2 * (Real.pi : ℂ) * Complex.I * ((ω : ℂ) * ((b : ℂ) / (Y : ℂ)))) := by
    rw [← h1]; ring
  have h5 : (t_tilde : ℂ) / (Y : ℂ) =
      ((X : ℂ) / (N : ℂ)) * (((b : ℂ) * (m : ℂ) * (n : ℂ)) / ((X : ℂ) * (Y : ℂ)) -
        ((a : ℂ) * (r : ℂ) * (s : ℂ)) / ((X : ℂ) * (Y : ℂ))) := by
    rw [ht_eq, div_div,
      show ((X : ℂ) / (N : ℂ)) * (((b : ℂ) * (m : ℂ) * (n : ℂ)) / ((X : ℂ) * (Y : ℂ)) -
          ((a : ℂ) * (r : ℂ) * (s : ℂ)) / ((X : ℂ) * (Y : ℂ))) =
        (((b : ℂ) * (m : ℂ) * (n : ℂ) - (a : ℂ) * (r : ℂ) * (s : ℂ)) * (X : ℂ)) /
          (((N : ℂ) * (Y : ℂ)) * (X : ℂ)) by ring,
      mul_div_mul_right _ _ hX0]
  have h6 : 2 * (Real.pi : ℂ) * Complex.I * ((u_f : ℂ) + (ω : ℂ)) * ((t_tilde : ℂ) / (Y : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (((u_f : ℂ) + (ω : ℂ)) * ((X : ℂ) / (N : ℂ))) *
        ((b : ℂ) * (m : ℂ) * (n : ℂ) / ((X : ℂ) * (Y : ℂ))) +
      2 * (Real.pi : ℂ) * (-Complex.I) * (((u_f : ℂ) + (ω : ℂ)) * ((X : ℂ) / (N : ℂ))) *
        ((a : ℂ) * (r : ℂ) * (s : ℂ) / ((X : ℂ) * (Y : ℂ))) := by
    rw [h5]; ring
  have h7 : 2 * (Real.pi : ℂ) * Complex.I * (u_f : ℂ) * ((t_tilde : ℂ) / (Y : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
        ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (t_tilde : ℂ) * ((j : ℂ) / (q : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * (-(j : ℂ) * (b : ℂ)) / (q : ℂ) +
      2 * (Real.pi : ℂ) * (-Complex.I) * (-(j : ℂ) * (a : ℂ)) / (q : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * ((u_f : ℂ) + (ω : ℂ)) * ((t_tilde : ℂ) / (Y : ℂ)) -
      2 * (Real.pi : ℂ) * Complex.I * ((ω : ℂ) * ((b : ℂ) / (Y : ℂ))) +
      2 * (Real.pi : ℂ) * Complex.I * ((ω : ℂ) * ((a : ℂ) / (Y : ℂ))) := by
    ring
  rw [h7, h6, h4, h3]; ring

/-- Pointwise Mellin-truncation difference bound for a single 8-tuple `(a', p_a, b', p_b, m, r, n, s)`. -/
private lemma major_arc_dyadic_pair_diff_pt
    {q N z M N₀ q₁ d_a d_b a' p_a b' p_b m r n s : ℕ}
    (hN1 : 1 ≤ N) (hX1 : 1 ≤ M * N₀) (hq1 : 1 ≤ q)
    (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    {Y ω u_f V B_η B_β E₁ E₂ : ℝ}
    (hwb_mem : ((p_b * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) ∈ Set.Icc (1 / 2 : ℝ) 32)
    (hwa_mem : ((p_a * a' * r * s : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) ∈ Set.Icc (1 / 2 : ℝ) 32)
    (hρb_mem : ((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y ∈ Set.Icc (1 / 2 : ℝ) 4)
    (hρa_mem : ((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y ∈ Set.Icc (1 / 2 : ℝ) 4)
    (hxb_mem : (p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (hxa_mem : (p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) 2)
    (j : ℤ)
    (hY : 0 < Y) (hBη : 0 ≤ B_η) (hBβ : 0 ≤ B_β) (hE₁_le : E₁ ≤ 1) (hE₂_le : E₂ ≤ 1)
    {η_bump : ℝ → ℝ} (hη_bdd : ∀ x, |η_bump x| ≤ B_η)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ)
    (hβ₁ : ∀ n, ‖β₁ n‖ ≤ B_β) (hβ₂ : ∀ n, ‖β₂ n‖ ≤ B_β)
    (hM_approx :
      let lam : ℝ := (u_f + ω) * (((M * N₀ : ℕ) : ℝ) / (N : ℝ))
      ∀ x ∈ Set.Icc (1 / 4 : ℝ) 64,
        ‖(smoothBumpHalf32 (1 * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ τ in (-V)..V, mellinExpHat smoothBumpHalf32 1 lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ E₁)
    (hG_approx : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 4, ∀ x ∈ Set.Icc (1 / 4 : ℝ) 8,
      ‖(η_bump (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ω * ρ : ℝ) : ℂ) * (x : ℂ)) -
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ u in (-V)..V, mellinExpHat η_bump ρ (-ω * ρ) (-u) * (x : ℂ) ^ (Complex.I * (u : ℂ))‖ ≤ E₂) :
    let lam : ℝ := (u_f + ω) * (((M * N₀ : ℕ) : ℝ) / (N : ℝ))
    let M_hat : ℝ → ℂ := mellinExpHat smoothBumpHalf32 1 lam
    let G_hat_b : ℕ → ℝ → ℂ := fun b0 =>
      mellinExpHat η_bump (((2 ^ d_b : ℕ) : ℝ) * (b0 : ℝ) / Y) (-ω * (((2 ^ d_b : ℕ) : ℝ) * (b0 : ℝ) / Y))
    let G_hat_a : ℕ → ℝ → ℂ := fun a0 =>
      mellinExpHat η_bump (((2 ^ d_a : ℕ) : ℝ) * (a0 : ℝ) / Y) (-ω * (((2 ^ d_a : ℕ) : ℝ) * (a0 : ℝ) / Y))
    ‖majFreqTerm N q j Y ω u_f (majCoeff η_bump Y z ξ v β₁ β₂) (p_a * a') (p_b * b') m r n s -
      majMellinTerm q N z (2 ^ d_b) (2 ^ d_a) j ξ v β₁ β₂ (((M * N₀ : ℕ) : ℝ) * Y) V
        M_hat G_hat_b G_hat_a a' p_a b' p_b m r n s‖ ≤
    if (N : ℤ) ∣ (((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) then
      8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)
    else 0 := by
  intro lam M_hat G_hat_b G_hat_a
  dsimp only [majFreqTerm, majCoeff, majMellinTerm]
  split_ifs with hdvd
  · have hPdb_pos : (0 : ℝ) < ((2 ^ d_b : ℕ) : ℝ) := two_pow_posR d_b
    have hPda_pos : (0 : ℝ) < ((2 ^ d_a : ℕ) : ℝ) := two_pow_posR d_a
    have hρb_eq : (((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y) * ((p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ)) =
        ((p_b * b' : ℕ) : ℝ) / Y := by
      push_cast
      rw [show ((2 ^ d_b : ℝ) * (b' : ℝ) / Y) * ((p_b : ℝ) / (2 ^ d_b : ℝ)) =
          ((p_b : ℝ) * (b' : ℝ) * (2 ^ d_b : ℝ)) / (Y * (2 ^ d_b : ℝ)) by ring,
        mul_div_mul_right _ _ (by exact_mod_cast hPdb_pos.ne')]
    have hρa_eq : (((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y) * ((p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ)) =
        ((p_a * a' : ℕ) : ℝ) / Y := by
      push_cast
      rw [show ((2 ^ d_a : ℝ) * (a' : ℝ) / Y) * ((p_a : ℝ) / (2 ^ d_a : ℝ)) =
          ((p_a : ℝ) * (a' : ℝ) * (2 ^ d_a : ℝ)) / (Y * (2 ^ d_a : ℝ)) by ring,
        mul_div_mul_right _ _ (by exact_mod_cast hPda_pos.ne')]
    have hexp := single_freq_exp_factor (ω := ω) (u_f := u_f) hN1 hX1 hq1 hdvd hY j η_bump hρb_eq hρa_eq
      (smoothBumpHalf32_eq_one_on hwb_mem) (smoothBumpHalf32_eq_one_on hwa_mem)
    dsimp only at hexp
    have hE_rew : ∀ (h1 h2 c1 c2 c3 c4 e1 e2 : ℂ),
        h1 * h2 * c1 * c2 * c3 * c4 * e1 * e2 = (h1 * h2 * e1 * e2) * (c1 * c2 * c3 * c4) :=
      fun _ _ _ _ _ _ _ _ => by ring
    rw [hE_rew, hexp]
    set C_common : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I *
        (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) *
          ((j : ℂ) / (q : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ)) *
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ))) *
      (((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m * (m : ℂ) ^ (-Complex.I * (v : ℂ))) *
      starRingEnd ℂ (((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r * (r : ℂ) ^ (-Complex.I * (v : ℂ))) *
      β₁ n * starRingEnd ℂ (β₂ s)
    have hC_norm : ‖C_common‖ ≤ B_β ^ 2 := by
      have he1 : ‖Complex.exp (2 * Real.pi * Complex.I *
          (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) *
            ((j : ℂ) / (q : ℂ)))‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I *
            (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) *
            ((j : ℂ) / (q : ℂ)) =
            (((2 * Real.pi * (((((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) *
              ((j : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have he2 : ‖Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ))‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-j * ((p_b * b' : ℕ) : ℤ)) : ℂ) / (q : ℂ) =
            (((2 * Real.pi * (-(j : ℝ) * ((p_b * b' : ℕ) : ℝ)) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      have he3 : ‖Complex.exp (2 * Real.pi * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ))‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-j * ((p_a * a' : ℕ) : ℤ)) : ℂ) / (q : ℂ) =
            (((2 * Real.pi * (-(j : ℝ) * ((p_a * a' : ℕ) : ℝ)) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      dsimp only [C_common]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_conj, Complex.norm_conj, Complex.norm_conj, he1, he2, he3, one_mul, one_mul, one_mul]
      have hmr : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
            (m : ℂ) ^ (-Complex.I * (v : ℂ))‖ *
          ‖((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
            (r : ℂ) ^ (-Complex.I * (v : ℂ))‖ ≤ 1 :=
        (mul_le_mul (norm_moebius_rough_twist_le_one hm1 ξ v) (norm_moebius_rough_twist_le_one hr1 ξ v)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hβ12 : ‖β₁ n‖ * ‖β₂ s‖ ≤ B_β ^ 2 := by
        rw [sq]; exact mul_le_mul (hβ₁ n) (hβ₂ s) (norm_nonneg _) hBβ
      calc _ = (‖((ArithmeticFunction.moebius m : ℤ) : ℂ) * (roughInd z m : ℂ) * ξ m *
                  (m : ℂ) ^ (-Complex.I * (v : ℂ))‖ *
                ‖((ArithmeticFunction.moebius r : ℤ) : ℂ) * (roughInd z r : ℂ) * ξ r *
                  (r : ℂ) ^ (-Complex.I * (v : ℂ))‖) * (‖β₁ n‖ * ‖β₂ s‖) := by ring
        _ ≤ 1 * B_β ^ 2 := mul_le_mul hmr hβ12 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = B_β ^ 2 := one_mul _
    have hA1 : ‖(smoothBumpHalf32 (((p_b * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) *
          ((((p_b * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [smoothBumpHalf32_eq_one_on hwb_mem, Complex.ofReal_one, one_mul]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) *
          ((((p_b * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) : ℝ) : ℂ) =
          (((2 * Real.pi * lam * (((p_b * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hB1 : ‖(smoothBumpHalf32 (((p_a * a' * r * s : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) *
          ((((p_a * a' * r * s : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) : ℝ) : ℂ))‖ ≤ 1 := by
      rw [smoothBumpHalf32_eq_one_on hwa_mem, Complex.ofReal_one, one_mul]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (lam : ℂ) *
          ((((p_a * a' * r * s : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) : ℝ) : ℂ) =
          (((2 * Real.pi * lam * (((p_a * a' * r * s : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hA2 : ‖(η_bump ((((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y) * ((p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((-ω * (((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y) : ℝ) : ℂ) *
          (((p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ B_η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          ((-ω * (((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y) : ℝ) : ℂ) *
          (((p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ) : ℝ) : ℂ) =
          (((2 * Real.pi * (-ω * (((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y)) *
            ((p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hη_bdd _
    have hB2 : ‖(η_bump ((((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y) * ((p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((-ω * (((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y) : ℝ) : ℂ) *
          (((p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ B_η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          ((-ω * (((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y) : ℝ) : ℂ) *
          (((p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ) : ℝ) : ℂ) =
          (((2 * Real.pi * (-ω * (((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y)) *
            ((p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hη_bdd _
    have hdA1 := hM_approx (((p_b * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y))
      ⟨by linarith [hwb_mem.1], by linarith [hwb_mem.2]⟩
    rw [one_mul] at hdA1
    have hdB1 := hM_approx (((p_a * a' * r * s : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y))
      ⟨by linarith [hwa_mem.1], by linarith [hwa_mem.2]⟩
    rw [one_mul] at hdB1
    have hdA2 := hG_approx _ hρb_mem ((p_b : ℝ) / ((2 ^ d_b : ℕ) : ℝ))
      ⟨by linarith [hxb_mem.1], by linarith [hxb_mem.2]⟩
    have hdB2 := hG_approx _ hρa_mem ((p_a : ℝ) / ((2 ^ d_a : ℕ) : ℝ))
      ⟨by linarith [hxa_mem.1], by linarith [hxa_mem.2]⟩
    have h4 := norm_four_mul_sub_le hBη hE₁_le hE₂_le hA1 hB1 hA2 hB2 hdA1 hdB1 hdA2 hdB2
    have heq_sub : ∀ (e1 e2 e3 c1 c2 c3 c4 A₁ A₂ B₁ B₂ A1' A2' B1' B2' : ℂ),
        (e1 * e2 * e3 * A₁ * A₂ * B₁ * B₂) * (c1 * c2 * c3 * c4) -
          e1 * e2 * e3 * c1 * c2 * c3 * c4 * A1' * A2' * B1' * B2' =
        (e1 * e2 * e3 * c1 * c2 * c3 * c4) * (A₁ * A₂ * B₁ * B₂ - A1' * A2' * B1' * B2') :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
    rw [heq_sub, norm_mul]
    calc ‖C_common‖ * _ ≤ B_β ^ 2 * (8 * (B_η + 1) ^ 2 * (E₁ + E₂)) :=
          mul_le_mul hC_norm h4 (norm_nonneg _) (sq_nonneg _)
      _ = 8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂) := by ring
  · simp only [zero_mul, sub_self, norm_zero, le_rfl]

/-- Bound for a single dyadic pair `(d_a, d_b)` at fixed `(q, j, ω, u_f)`:
splits into Mellin truncation error (`bounded_fiber_bilinear_count`) + main term (`major_arc_mellin_main_bound`). -/
private lemma major_arc_dyadic_pair_bound
    {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k}
    {q c c' N z M M' N₀ N₀' q₁ d_a d_b : ℕ}
    [NeZero q] [NeZero c] [NeZero c'] [NeZero N] [NeZero q₁]
    (hq_eq : q = c * c')
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ N)
    (hc'N : Nat.Coprime c' N)
    (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N)
    (hq₁c'_le_z : q₁ * c' ≤ z)
    (j j₁ j₂ : ℤ)
    (hj_split : (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ))
    {Y ω u_f V B_η B_β C_M0 C_G0 E₁ E₂ J_bound : ℝ}
    (hY : 0 < Y) (hV : 0 < V) (hBη : 0 ≤ B_η) (hBβ : 0 ≤ B_β)
    (hCM0 : 0 ≤ C_M0) (hCG0 : 0 ≤ C_G0)
    (hE₁_le : E₁ ≤ 1) (hE₂_le : E₂ ≤ 1) (hJb : 0 ≤ J_bound)
    {η_bump : ℝ → ℝ} (hη_bdd : ∀ x, |η_bump x| ≤ B_η)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ)
    (hβ₁ : ∀ n, ‖β₁ n‖ ≤ B_β) (hβ₂ : ∀ n, ‖β₂ n‖ ≤ B_β)
    (hPa_pos : ∀ p ∈ dyadicPrimeSet hk cfg N d_a, 1 ≤ p)
    (hPb_pos : ∀ p ∈ dyadicPrimeSet hk cfg N d_b, 1 ≤ p)
    (hb_cop : ∀ b' ∈ dyadicRestSet hk cfg N Y d_b, ∀ p ∈ dyadicPrimeSet hk cfg N d_b,
      Nat.Coprime (p * b') N ∧ Nat.Coprime (p * b') q)
    (ha_cop : ∀ a' ∈ dyadicRestSet hk cfg N Y d_a, ∀ p ∈ dyadicPrimeSet hk cfg N d_a,
      Nat.Coprime (p * a') N ∧ Nat.Coprime (p * a') q)
    (hM_approx :
      let lam : ℝ := (u_f + ω) * (((M * N₀ : ℕ) : ℝ) / (N : ℝ))
      Continuous (mellinExpHat smoothBumpHalf32 1 lam) ∧
      (∀ t, ‖mellinExpHat smoothBumpHalf32 1 lam t‖ ≤ C_M0) ∧
      (∀ x ∈ Set.Icc (1 / 4 : ℝ) 64,
        ‖(smoothBumpHalf32 (1 * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ τ in (-V)..V, mellinExpHat smoothBumpHalf32 1 lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ E₁))
    (hG_approx : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 4,
      Continuous (mellinExpHat η_bump ρ (-ω * ρ)) ∧
      (∀ t, ‖mellinExpHat η_bump ρ (-ω * ρ) t‖ ≤ C_G0) ∧
      (∀ x ∈ Set.Icc (1 / 4 : ℝ) 8,
        ‖(η_bump (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ω * ρ : ℝ) : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ u in (-V)..V, mellinExpHat η_bump ρ (-ω * ρ) (-u) * (x : ℂ) ^ (Complex.I * (u : ℂ))‖ ≤ E₂))
    (hJ_b : ∀ (ϑ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c') (u : ℝ),
      u ∈ Set.Icc (-V) V →
      ∑ χ : DirichletCharacter ℂ (c * N),
        ∫ τ in (-V)..V,
          ‖P_tilde (2 ^ d_b) (dyadicPrimeSet hk cfg N d_b) (fun p => ϑ p * ψ p) χ (τ + u) *
            M_tilde_twisted M M' z N
              (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₁ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
        J_bound)
    (hJ_a : ∀ (ϑ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c') (u : ℝ),
      u ∈ Set.Icc (-V) V →
      ∑ χ : DirichletCharacter ℂ (c * N),
        ∫ τ in (-V)..V,
          ‖P_tilde (2 ^ d_a) (dyadicPrimeSet hk cfg N d_a) (fun p => ϑ p * ψ p) χ (τ + u) *
            M_tilde_twisted M M' z N
              (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
            N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₂ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
        J_bound) :
    ‖∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
      ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
      ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
      ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
      ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
      ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
        majFreqTerm N q j Y ω u_f (majCoeff η_bump Y z ξ v β₁ β₂) (p_a * a') (p_b * b') m r n s‖ ≤
      10240 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 +
      ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
        ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound) := by
  have hX1 : 1 ≤ M * N₀ := Nat.mul_pos hM hN₀
  have hN1 : 1 ≤ N := hX1.trans hMN_le
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hPb1 : 1 ≤ 2 ^ d_b := Nat.one_le_pow d_b 2 two_pos
  have hPa1 : 1 ≤ 2 ^ d_a := Nat.one_le_pow d_a 2 two_pos
  have hXY_pos : 0 < ((M * N₀ : ℕ) : ℝ) * Y := mul_pos (by exact_mod_cast hX1) hY
  set lam : ℝ := (u_f + ω) * (((M * N₀ : ℕ) : ℝ) / (N : ℝ))
  let M_hat : ℝ → ℂ := mellinExpHat smoothBumpHalf32 1 lam
  let G_hat_b : ℕ → ℝ → ℂ := fun b' =>
    mellinExpHat η_bump (((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y) (-ω * (((2 ^ d_b : ℕ) : ℝ) * (b' : ℝ) / Y))
  let G_hat_a : ℕ → ℝ → ℂ := fun a' =>
    mellinExpHat η_bump (((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y) (-ω * (((2 ^ d_a : ℕ) : ℝ) * (a' : ℝ) / Y))
  have hρ_mem : ∀ (d b' : ℕ), b' ∈ dyadicRestSet hk cfg N Y d →
      ((2 ^ d : ℕ) : ℝ) * (b' : ℝ) / Y ∈ Set.Icc (1 / 2 : ℝ) 4 := by
    intro d b' hb'
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hb'
    have hPd : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := two_pow_posR d
    constructor
    · rw [le_div_iff₀ hY]; rw [div_le_iff₀ (mul_pos (pos_ofNat 2) hPd)] at hlo; linarith
    · rw [div_le_iff₀ hY]; rw [le_div_iff₀ hPd] at hhi; linarith
  have hx_mem : ∀ (d p : ℕ), p ∈ dyadicPrimeSet hk cfg N d →
      (p : ℝ) / ((2 ^ d : ℕ) : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    intro d p hp
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hp
    have hPd : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := two_pow_posR d
    constructor
    · rw [le_div_iff₀ hPd, one_mul]; exact_mod_cast hlo
    · rw [div_le_iff₀ hPd]; exact_mod_cast hhi.le
  have hw_mem : ∀ (d b' p m n : ℕ), b' ∈ dyadicRestSet hk cfg N Y d →
      p ∈ dyadicPrimeSet hk cfg N d → m ∈ Finset.Ioc M M' → n ∈ Finset.Ioc N₀ N₀' →
      ((p * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) ∈ Set.Icc (1 / 2 : ℝ) 32 := by
    intro d b' p m n hb' hp hm hn
    have hρ := hρ_mem d b' hb'
    have hx := hx_mem d p hp
    have hPd : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := two_pow_posR d
    have hpb_eq : ((p * b' : ℕ) : ℝ) / Y =
        (((2 ^ d : ℕ) : ℝ) * (b' : ℝ) / Y) * ((p : ℝ) / ((2 ^ d : ℕ) : ℝ)) := by
      push_cast
      rw [show ((2 ^ d : ℝ) * (b' : ℝ) / Y) * ((p : ℝ) / (2 ^ d : ℝ)) =
          ((p : ℝ) * (b' : ℝ) * (2 ^ d : ℝ)) / (Y * (2 ^ d : ℝ)) by ring,
        mul_div_mul_right _ _ (by exact_mod_cast hPd.ne')]
    have hpb_lo : 1 / 2 ≤ ((p * b' : ℕ) : ℝ) / Y := by
      rw [hpb_eq]; nlinarith [hρ.1, hx.1]
    have hpb_hi : ((p * b' : ℕ) : ℝ) / Y ≤ 8 := by
      rw [hpb_eq]; nlinarith [hρ.2, hx.2, hρ.1, hx.1]
    have hm_mem := Finset.mem_Ioc.mp hm
    have hn_mem := Finset.mem_Ioc.mp hn
    have hmn_lo : ((M * N₀ : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul hm_mem.1.le hn_mem.1.le)
    have hmn_hi : ((m * n : ℕ) : ℝ) ≤ 4 * ((M * N₀ : ℕ) : ℝ) := by
      have : m * n ≤ 4 * (M * N₀) := by
        calc m * n ≤ (2 * M) * (2 * N₀) := Nat.mul_le_mul (hm_mem.2.trans hM') (hn_mem.2.trans hN₀')
          _ = 4 * (M * N₀) := by ring
      exact_mod_cast this
    have hX_pos : (0 : ℝ) < ((M * N₀ : ℕ) : ℝ) := by exact_mod_cast hX1
    have hprod_eq : ((p * b' * m * n : ℕ) : ℝ) / (((M * N₀ : ℕ) : ℝ) * Y) =
        (((p * b' : ℕ) : ℝ) / Y) * (((m * n : ℕ) : ℝ) / ((M * N₀ : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hprod_eq]
    have hmn1 : 1 ≤ ((m * n : ℕ) : ℝ) / ((M * N₀ : ℕ) : ℝ) := (one_le_div hX_pos).mpr hmn_lo
    have hmn4 : ((m * n : ℕ) : ℝ) / ((M * N₀ : ℕ) : ℝ) ≤ 4 := (div_le_iff₀ hX_pos).mpr hmn_hi
    exact ⟨by nlinarith, by nlinarith⟩
  -- Define exact term `E_term` and Mellin-approximated term `A_term`, bound `‖∑ (E_term - A_term)‖` and `‖∑ A_term‖`.
  let E_term : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a' p_a b' p_b m r n s =>
    majFreqTerm N q j Y ω u_f (majCoeff η_bump Y z ξ v β₁ β₂) (p_a * a') (p_b * b') m r n s
  let A_term : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ :=
    majMellinTerm q N z (2 ^ d_b) (2 ^ d_a) j ξ v β₁ β₂ (((M * N₀ : ℕ) : ℝ) * Y) V M_hat G_hat_b G_hat_a
  set MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
  set NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
  -- Pointwise difference bound `‖E_term - A_term‖` via `major_arc_dyadic_pair_diff_pt`.
  have hdiff_pt : ∀ a' ∈ dyadicRestSet hk cfg N Y d_a, ∀ p_a ∈ dyadicPrimeSet hk cfg N d_a,
      ∀ b' ∈ dyadicRestSet hk cfg N Y d_b, ∀ p_b ∈ dyadicPrimeSet hk cfg N d_b,
      ∀ m ∈ MF, ∀ r ∈ MF, ∀ n ∈ NF, ∀ s ∈ NF,
        ‖E_term a' p_a b' p_b m r n s - A_term a' p_a b' p_b m r n s‖ ≤
          if (N : ℤ) ∣ (((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) then
            8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)
          else 0 := fun a' ha' p_a hp_a b' hb' p_b hp_b m hm r hr n hn s hs =>
    major_arc_dyadic_pair_diff_pt (q := q) (z := z) (V := V)
      hN1 hX1 hq1
      (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega)
      (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega)
      (hw_mem d_b b' p_b m n hb' hp_b (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hn).1)
      (hw_mem d_a a' p_a r s ha' hp_a (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1)
      (hρ_mem d_b b' hb') (hρ_mem d_a a' ha')
      (hx_mem d_b p_b hp_b) (hx_mem d_a p_a hp_a)
      j hY hBη hBβ hE₁_le hE₂_le hη_bdd ξ v β₁ β₂ hβ₁ hβ₂
      hM_approx.2.2 (fun ρ hρ => (hG_approx ρ hρ).2.2)
  -- Bound the Mellin truncation error sum using `bounded_fiber_bilinear_count`!
  have herr_sum :
      ‖(∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
        ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
        ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, E_term a' p_a b' p_b m r n s) -
       (∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
        ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
        ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, A_term a' p_a b' p_b m r n s)‖ ≤
      10240 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by
    rw [sum8_sub]
    have hP_card_le : ∀ d : ℕ, ((dyadicPrimeSet hk cfg N d).card : ℝ) ≤ 2 * ((2 ^ d : ℕ) : ℝ) := by
      intro d
      have hsub : dyadicPrimeSet hk cfg N d ⊆ Finset.range (2 * 2 ^ d) := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2
      calc ((dyadicPrimeSet hk cfg N d).card : ℝ)
          ≤ ((Finset.range (2 * 2 ^ d)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = 2 * ((2 ^ d : ℕ) : ℝ) := by rw [Finset.card_range]; push_cast; rfl
    have hpair_card : ∀ d : ℕ,
        ((dyadicRestSet hk cfg N Y d).card : ℝ) * ((dyadicPrimeSet hk cfg N d).card : ℝ) ≤ 8 * Y := by
      intro d
      calc ((dyadicRestSet hk cfg N Y d).card : ℝ) * ((dyadicPrimeSet hk cfg N d).card : ℝ)
          ≤ ((dyadicRestSet hk cfg N Y d).card : ℝ) * (2 * ((2 ^ d : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (hP_card_le d) (Nat.cast_nonneg _)
        _ = 2 * (((dyadicRestSet hk cfg N Y d).card : ℝ) * ((2 ^ d : ℕ) : ℝ)) := by ring
        _ ≤ 2 * (4 * Y) := mul_le_mul_of_nonneg_left (dyadicRestSet_card_mul_le hY) (nn_ofNat 2)
        _ = 8 * Y := by ring
    have hE12_nn : 0 ≤ E₁ + E₂ := by
      have h1 : 0 ≤ E₁ := (norm_nonneg _).trans (hM_approx.2.2 1 ⟨quarter_le_oneR, one_le_64R⟩)
      have h2 : 0 ≤ E₂ := (norm_nonneg _).trans ((hG_approx 1 ⟨half_le_oneR, one_le_fourR⟩).2.2 1 ⟨quarter_le_oneR, one_le_eightR⟩)
      linarith
    have hlog4N_nn : 0 ≤ 1 + Real.log (4 * (N : ℝ)) := by
      have : (1 : ℝ) ≤ 4 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      linarith [Real.log_nonneg this]
    calc _ ≤ ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
              ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
              ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                ‖E_term a' p_a b' p_b m r n s - A_term a' p_a b' p_b m r n s‖ :=
          norm_sum8_le _ _ _ _ _ _ _ _ _
      _ ≤ ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
            ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
              (8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)) *
                (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3) := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun p_a hp_a =>
            Finset.sum_le_sum fun b' hb' => Finset.sum_le_sum fun p_b hp_b => ?_
          have hfiber := bounded_fiber_bilinear_count_coprime hM hM' hN₀ hN₀' hMN_le
            (ha_cop a' ha' p_a hp_a).1 (hb_cop b' hb' p_b hp_b).1
          calc ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                  ‖E_term a' p_a b' p_b m r n s - A_term a' p_a b' p_b m r n s‖
              ≤ ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                  (8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)) *
                    (if (N : ℤ) ∣ (((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) then (1 : ℝ) else 0) := by
                refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
                  Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
                have hpt := hdiff_pt a' ha' p_a hp_a b' hb' p_b hp_b m hm r hr n hn s hs
                split_ifs at hpt ⊢ <;> linarith
            _ = (8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)) *
                  ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                    (if (N : ℤ) ∣ (((p_b * b' : ℕ) : ℤ) * m * n - ((p_a * a' : ℕ) : ℤ) * r * s) then (1 : ℝ) else 0) :=
                sum4_const_mul MF MF NF NF _ _
            _ ≤ (8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)) *
                  (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3) :=
                mul_le_mul_of_nonneg_left hfiber
                  (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 8) (sq_nonneg _)) (sq_nonneg _)) hE12_nn)
      _ = (((dyadicRestSet hk cfg N Y d_a).card : ℝ) * ((dyadicPrimeSet hk cfg N d_a).card : ℝ)) *
            (((dyadicRestSet hk cfg N Y d_b).card : ℝ) * ((dyadicPrimeSet hk cfg N d_b).card : ℝ)) *
            ((8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)) * (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (8 * Y) * (8 * Y) *
            ((8 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂)) * (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hpair_card d_a) (hpair_card d_b)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (nn_ofNat 8) hY.le))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 8) (sq_nonneg _)) (sq_nonneg _)) hE12_nn)
              (mul_nonneg (mul_nonneg (nn_ofNat 20) (Nat.cast_nonneg N)) (pow_nonneg hlog4N_nn 3)))
      _ = 10240 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by ring
  -- Bound the Mellin main term using `major_arc_mellin_main_bound`!
  have hmain_sum :
      ‖∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
        ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
        ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, A_term a' p_a b' p_b m r n s‖ ≤
      ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
        ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound) := by
    have hmb := major_arc_mellin_main_bound (M' := M') (N₀' := N₀') hq_eq hrad hc'N hM hN₀ hPb1 hPa1 hq₁c'_le_z
      j j₁ j₂ hj_split hPb_pos (fun b' hb' => (restProducts_props (Finset.mem_filter.mp hb').1).1)
      hPa_pos (fun a' ha' => (restProducts_props (Finset.mem_filter.mp ha').1).1)
      hb_cop ha_cop ξ v β₁ β₂ hXY_pos hV hCM0 hCG0 hJb
      hM_approx.1 hM_approx.2.1
      (fun b' hb' => (hG_approx _ (hρ_mem d_b b' hb')).1)
      (fun b' hb' => (hG_approx _ (hρ_mem d_b b' hb')).2.1)
      (fun a' ha' => (hG_approx _ (hρ_mem d_a a' ha')).1)
      (fun a' ha' => (hG_approx _ (hρ_mem d_a a' ha')).2.1)
      hJ_b hJ_a
    refine hmb.trans ?_
    have h1 := dyadicRestSet_card_mul_le (hk := hk) (cfg := cfg) (N := N) (d := d_b) hY
    have h2 := dyadicRestSet_card_mul_le (hk := hk) (cfg := cfg) (N := N) (d := d_a) hY
    have hprod16 :
        ((dyadicRestSet hk cfg N Y d_b).card : ℝ) * ((2 ^ d_b : ℕ) : ℝ) *
          (((dyadicRestSet hk cfg N Y d_a).card : ℝ) * ((2 ^ d_a : ℕ) : ℝ)) ≤ 16 * Y ^ 2 := by
      calc _ ≤ (4 * Y) * (4 * Y) :=
            mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (nn_ofNat 4) hY.le)
        _ = 16 * Y ^ 2 := by ring
    have hpref_nn : 0 ≤ (c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ) :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg _)
    have hstep1 :
        (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 *
          (((dyadicRestSet hk cfg N Y d_b).card : ℝ) * ((2 ^ d_b : ℕ) : ℝ) *
            (((dyadicRestSet hk cfg N Y d_a).card : ℝ) * ((2 ^ d_a : ℕ) : ℝ))) ≤
        (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) :=
      mul_le_mul_of_nonneg_left hprod16 (sq_nonneg _)
    have hstep2 :
        (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 *
          (((dyadicRestSet hk cfg N Y d_b).card : ℝ) * ((2 ^ d_b : ℕ) : ℝ) *
            (((dyadicRestSet hk cfg N Y d_a).card : ℝ) * ((2 ^ d_a : ℕ) : ℝ))) *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound ≤
        (C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
          ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep1 (sq_nonneg _))
          (pow_nonneg (mul_nonneg (nn_ofNat 2) hV.le) 3))
        hJb
    exact mul_le_mul_of_nonneg_left hstep2 hpref_nn
  -- Combine error + main via triangle inequality!
  set S_E : ℂ := ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
    ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
    ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, E_term a' p_a b' p_b m r n s
  set S_A : ℂ := ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
    ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
    ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, A_term a' p_a b' p_b m r n s
  have htri : ‖S_E‖ ≤ ‖S_E - S_A‖ + ‖S_A‖ := by
    have := norm_add_le (S_E - S_A) S_A; rwa [sub_add_cancel] at this
  exact htri.trans (add_le_add herr_sum hmain_sum)

/-- Abstract Fourier-truncation error helper for `major_arc_single_arc_omega_bound`. -/
private lemma major_arc_single_arc_fourier_err
    {k : ℕ} {cfg : WindowConfig k} {q N M M' N₀ N₀' : ℕ}
    (hN2 : 2 ≤ N) (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N) (j : ℤ) {Y ω U_F B_C E_F : ℝ}
    (hY : 0 < Y) (hBC : 0 ≤ B_C) (hEF : 0 ≤ E_F)
    {ψ₁ : ℝ → ℝ} (hψF_cont : Continuous (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hψ_approx : ∀ x : ℝ,
      ‖(ψ₁ x : ℂ) -
        ∫ u_f in (-U_F)..U_F,
          𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f *
            Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) * (x : ℂ))‖ ≤ E_F)
    (C₆ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hC₆_norm : ∀ a b,
      ∀ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
      ∀ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
      ∀ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
      ∀ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
        ‖C₆ a b m r n s‖ ≤ B_C) :
    let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    let MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
    let NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
    ‖(∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
        majArcTerm N q j Y ω ψ₁ C₆ a b m r n s) -
      ∫ u_f in (-U_F)..U_F, 𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f *
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
          majFreqTerm N q j Y ω u_f C₆ a b m r n s)‖ ≤
      320 * B_C * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by
  intro A_Y MF NF
  set ψ₁C : ℝ → ℂ := fun t => (ψ₁ t : ℂ)
  let F_int : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s =>
    if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
      C₆ a b m r n s *
      ((∫ u_f in (-U_F)..U_F,
        𝓕 ψ₁C u_f * Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) *
          ((((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) / Y : ℝ) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
        (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ))))
    else 0
  have hF_swap :
      (∫ u_f in (-U_F)..U_F, 𝓕 ψ₁C u_f *
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
          majFreqTerm N q j Y ω u_f C₆ a b m r n s)) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, F_int a b m r n s := by
    have hmul_in : ∀ u_f : ℝ, 𝓕 ψ₁C u_f *
        (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
          majFreqTerm N q j Y ω u_f C₆ a b m r n s) =
        ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
          if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
            C₆ a b m r n s *
            ((𝓕 ψ₁C u_f * Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) *
              ((((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) / Y : ℝ) : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
              (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ))))
          else 0 := fun u_f => by
      rw [← sum6_const_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      dsimp only [majFreqTerm]
      split_ifs <;> ring
    rw [intervalIntegral.integral_congr fun u_f _ => hmul_in u_f]
    rw [integral_sum6_continuous A_Y A_Y MF MF NF NF _ fun _ _ _ _ _ _ _ _ _ _ _ _ => by
      split_ifs
      · exact continuous_const.mul
          ((hψF_cont.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
            continuous_const)
      · exact continuous_const]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    dsimp only [F_int]
    split_ifs
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    · rw [intervalIntegral.integral_zero]
  rw [hF_swap, sum6_sub]
  have hAY_card : (A_Y.card : ℝ) ≤ 4 * Y := by
    have hsub : A_Y ⊆ Finset.Icc 1 ⌊4 * Y⌋₊ := fun a ha => by
      obtain ⟨_, ha_lo, ha_hi⟩ := Finset.mem_filter.mp ha
      have ha1 : 1 ≤ a := by
        have hpos : (0 : ℝ) < (a : ℝ) := hY.trans_le ha_lo
        exact_mod_cast hpos
      exact Finset.mem_Icc.mpr ⟨ha1, Nat.le_floor ha_hi⟩
    calc (A_Y.card : ℝ) ≤ ((Finset.Icc 1 ⌊4 * Y⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊4 * Y⌋₊ : ℝ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ 4 * Y := Nat.floor_le (mul_nonneg (nn_ofNat 4) hY.le)
  have hlog4N_nn : 0 ≤ 1 + Real.log (4 * (N : ℝ)) := by
    have : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    linarith [Real.log_nonneg this]
  calc _ ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
            ‖majArcTerm N q j Y ω ψ₁ C₆ a b m r n s - F_int a b m r n s‖ := norm_sum6_le _ _ _ _ _ _ _
    _ ≤ ∑ a ∈ A_Y, ∑ b ∈ A_Y,
          (B_C * E_F) * (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        have haN := WindowConfig.activeProduct_coprime_N (Finset.mem_filter.mp ha).1
        have hbN := WindowConfig.activeProduct_coprime_N (Finset.mem_filter.mp hb).1
        have hfiber := bounded_fiber_bilinear_count_coprime hM hM' hN₀ hN₀' hMN_le haN hbN
        calc _ ≤ ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                  (B_C * E_F) *
                    (if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
                Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs => ?_
              dsimp only [majArcTerm, F_int]
              split_ifs with hdvd
              · rw [mul_one, ← mul_sub, ← sub_mul, norm_mul]
                have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
                    (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ)))‖ = 1 := by
                  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((j : ℂ) / (q : ℂ) + (ω : ℂ) / (Y : ℂ)) *
                      (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℂ) - (b : ℂ) + (a : ℂ)) =
                      (((2 * Real.pi * ((j : ℝ) / (q : ℝ) + ω / Y) *
                        (((((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ) : ℤ) : ℝ) - (b : ℝ) + (a : ℝ)) : ℝ) : ℂ) *
                        Complex.I) := by push_cast; ring
                  rw [harg, Complex.norm_exp_ofReal_mul_I]
                rw [norm_mul, hexp, mul_one]
                exact mul_le_mul (hC₆_norm a b m hm r hr n hn s hs) (hψ_approx _) (norm_nonneg _) hBC
              · rw [sub_self, norm_zero, mul_zero]
          _ = (B_C * E_F) *
                ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                  (if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then (1 : ℝ) else 0) :=
              sum4_const_mul MF MF NF NF _ _
          _ ≤ (B_C * E_F) * (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3) :=
              mul_le_mul_of_nonneg_left hfiber (mul_nonneg hBC hEF)
    _ = (A_Y.card : ℝ) * (A_Y.card : ℝ) *
          ((B_C * E_F) * (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (4 * Y) * (4 * Y) *
          ((B_C * E_F) * (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hAY_card hAY_card (Nat.cast_nonneg _) (mul_nonneg (nn_ofNat 4) hY.le))
          (mul_nonneg (mul_nonneg hBC hEF)
            (mul_nonneg (mul_nonneg (nn_ofNat 20) (Nat.cast_nonneg N)) (pow_nonneg hlog4N_nn 3)))
    _ = 320 * B_C * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by ring

/-- Bound for a single fixed `(q, j, ω)` in `Q_Y_maj` combining Fourier truncation of `ψ₁`,
dyadic decomposition `activeProducts_dyadic_sum`, and `major_arc_dyadic_pair_bound`. -/
private lemma major_arc_single_arc_omega_bound
    {k : ℕ} {hk : 0 < k} {cfg : WindowConfig k}
    {q c c' N z M M' N₀ N₀' q₁ : ℕ}
    [NeZero q] [NeZero c] [NeZero c'] [NeZero N] [NeZero q₁]
    (hsep : cfg.WindowsSeparated N)
    (hwin_le : ∀ p ∈ cfg.primeWindow N ⟨0, hk⟩, p ≤ N)
    (hN2 : 2 ≤ N)
    (hq_eq : q = c * c')
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ N)
    (hc'N : Nat.Coprime c' N)
    (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) (hN₀ : 1 ≤ N₀) (hN₀' : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N)
    (hq₁c'_le_z : q₁ * c' ≤ z)
    (hq_lt_exp : (q : ℝ) < Real.exp (cfg.lam N ⟨0, hk⟩))
    (j j₁ j₂ : ℤ)
    (hj_split : (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ))
    {Y ω U_F V B_η B_β E_F C_M0 C_G0 E₁ E₂ J_bound : ℝ}
    (hY : 0 < Y) (hUF : 0 < U_F) (hV : 0 < V) (hBη : 0 ≤ B_η) (hBβ : 0 ≤ B_β)
    (hEF : 0 ≤ E_F) (hCM0 : 0 ≤ C_M0) (hCG0 : 0 ≤ C_G0)
    (hE₁_le : E₁ ≤ 1) (hE₂_le : E₂ ≤ 1) (hJb : 0 ≤ J_bound)
    {ψ₁ η_bump : ℝ → ℝ}
    (hψF_cont : Continuous (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hψF_int : Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hψ_approx : ∀ x : ℝ,
      ‖(ψ₁ x : ℂ) -
        ∫ u_f in (-U_F)..U_F,
          𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f *
            Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) * (x : ℂ))‖ ≤ E_F)
    (hη_supp : Function.support η_bump ⊆ Set.Icc (1 : ℝ) 4)
    (hη_bdd : ∀ x, |η_bump x| ≤ B_η)
    (ξ : DirichletCharacter ℂ q₁) (v : ℝ) (β₁ β₂ : ℕ → ℂ)
    (hβ₁ : ∀ n, ‖β₁ n‖ ≤ B_β) (hβ₂ : ∀ n, ‖β₂ n‖ ≤ B_β)
    (hM_approx : ∀ u_f ∈ Set.Icc (-U_F) U_F,
      let lam : ℝ := (u_f + ω) * (((M * N₀ : ℕ) : ℝ) / (N : ℝ))
      Continuous (mellinExpHat smoothBumpHalf32 1 lam) ∧
      (∀ t, ‖mellinExpHat smoothBumpHalf32 1 lam t‖ ≤ C_M0) ∧
      (∀ x ∈ Set.Icc (1 / 4 : ℝ) 64,
        ‖(smoothBumpHalf32 (1 * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ τ in (-V)..V, mellinExpHat smoothBumpHalf32 1 lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ E₁))
    (hG_approx : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 4,
      Continuous (mellinExpHat η_bump ρ (-ω * ρ)) ∧
      (∀ t, ‖mellinExpHat η_bump ρ (-ω * ρ) t‖ ≤ C_G0) ∧
      (∀ x ∈ Set.Icc (1 / 4 : ℝ) 8,
        ‖(η_bump (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ω * ρ : ℝ) : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ u in (-V)..V, mellinExpHat η_bump ρ (-ω * ρ) (-u) * (x : ℂ) ^ (Complex.I * (u : ℂ))‖ ≤ E₂))
    (hJ_all : ∀ d ∈ activeDyadicIndices hk cfg N,
      ∀ (ϑ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c') (u : ℝ),
        u ∈ Set.Icc (-V) V →
        (∑ χ : DirichletCharacter ℂ (c * N),
          ∫ τ in (-V)..V,
            ‖P_tilde (2 ^ d) (dyadicPrimeSet hk cfg N d) (fun p => ϑ p * ψ p) χ (τ + u) *
              M_tilde_twisted M M' z N
                (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                  DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
              N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₁ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
          J_bound) ∧
        (∑ χ : DirichletCharacter ℂ (c * N),
          ∫ τ in (-V)..V,
            ‖P_tilde (2 ^ d) (dyadicPrimeSet hk cfg N d) (fun p => ϑ p * ψ p) χ (τ + u) *
              M_tilde_twisted M M' z N
                (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                  DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
              N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₂ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
          J_bound)) :
    let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    ‖∑ a ∈ A_Y, ∑ b ∈ A_Y,
      ∑ m ∈ (Finset.Ioc M M').filter (fun m => Nat.Coprime m N),
      ∑ r ∈ (Finset.Ioc M M').filter (fun r => Nat.Coprime r N),
      ∑ n ∈ (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N),
      ∑ s ∈ (Finset.Ioc N₀ N₀').filter (fun s => Nat.Coprime s N),
        majArcTerm N q j Y ω ψ₁ (majCoeff η_bump Y z ξ v β₁ β₂) a b m r n s‖ ≤
      320 * B_η ^ 2 * B_β ^ 2 * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 +
      (∫ u_f : ℝ, ‖𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f‖) * (4 * (Real.log (N : ℝ)) ^ 2) *
        (10240 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 +
        ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
          ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
            ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound)) := by
  intro A_Y
  set MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
  set NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
  set ψ₁C : ℝ → ℂ := fun t => (ψ₁ t : ℂ)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  -- Prime coprimality with `q` for all `p * b'` from dyadic blocks.
  have hlam_ge0 : ∀ i : Fin k, cfg.lam N ⟨0, hk⟩ ≤ cfg.lam N i := fun i => by
    rcases eq_or_lt_of_le (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le i.1) with heq | hlt
    · rw [heq]
    · have h1 := hsep.2 ⟨0, hk⟩ i hlt
      have hpos := hsep.1 ⟨0, hk⟩
      have hc := cfg.hc ⟨0, hk⟩
      nlinarith
  have hpb_cop : ∀ d : ℕ, ∀ b' ∈ dyadicRestSet hk cfg N Y d, ∀ p ∈ dyadicPrimeSet hk cfg N d,
      Nat.Coprime (p * b') N ∧ Nat.Coprime (p * b') q := by
    intro d b' hb' p hp
    have hb'_rest := restProducts_props (Finset.mem_filter.mp hb').1
    have hp_win := (WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp (Finset.mem_filter.mp hp).1
    have hpN : Nat.Coprime p N := hp_win.1.coprime_iff_not_dvd.mpr hp_win.2.2.2
    refine ⟨hpN.mul_left hb'_rest.2.1, coprime_of_primeFactors_gt hq1 fun r hr hrdvd => ?_⟩
    rcases hr.dvd_mul.mp hrdvd with hrp | hrb'
    · have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp_win.1).mp hrp
      rw [hreq]
      exact_mod_cast (hq_lt_exp.trans hp_win.2.1)
    · obtain ⟨i, _, hri⟩ := hb'_rest.2.2 r hr hrb'
      have hrm := (WindowConfig.mem_primeWindow_iff cfg N i).mp hri
      have hlt : (q : ℝ) < (r : ℝ) :=
        hq_lt_exp.trans ((Real.exp_le_exp.mpr (hlam_ge0 i)).trans_lt hrm.2.1)
      exact_mod_cast hlt
  -- Common coefficient `C₆` for each 6-tuple `(a, b, m, r, n, s)`.
  let C₆ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := majCoeff η_bump Y z ξ v β₁ β₂
  have hC₆_norm : ∀ a b, ∀ m ∈ MF, ∀ r ∈ MF, ∀ n ∈ NF, ∀ s ∈ NF,
      ‖C₆ a b m r n s‖ ≤ B_η ^ 2 * B_β ^ 2 := fun a b m hm r hr n _ s _ =>
    norm_majCoeff_le
      (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega)
      (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega)
      hBη hBβ (hη_bdd _) (hη_bdd _) ξ v (hβ₁ n) (hβ₂ s)
  -- Define the Fourier-truncated frequency sum `S_freq u_f`.
  let S_freq : ℝ → ℂ := fun u_f =>
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
      majFreqTerm N q j Y ω u_f C₆ a b m r n s
  -- Step 1: Bound the Fourier truncation error using `major_arc_single_arc_fourier_err`.
  have hF_err :
      ‖(∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
          majArcTerm N q j Y ω ψ₁ C₆ a b m r n s) -
        ∫ u_f in (-U_F)..U_F, 𝓕 ψ₁C u_f * S_freq u_f‖ ≤
      320 * B_η ^ 2 * B_β ^ 2 * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 := by
    have h := major_arc_single_arc_fourier_err (cfg := cfg) (q := q) (ω := ω) (U_F := U_F)
      hN2 hM hM' hN₀ hN₀' hMN_le j hY (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hEF
      hψF_cont hψ_approx C₆ hC₆_norm
    exact h.trans_eq (by ring)
  -- Step 2: Uniform bound on `‖S_freq u_f‖` for `u_f ∈ [-U_F, U_F]` via dyadic decomposition!
  set B_dyadic : ℝ :=
    10240 * (B_η + 1) ^ 2 * B_β ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 +
    ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
      ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
        ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound)
  have hE12_nn : 0 ≤ E₁ + E₂ := by
    have h1 : 0 ≤ E₁ := (norm_nonneg _).trans ((hM_approx 0 ⟨by linarith, hUF.le⟩).2.2 1 ⟨quarter_le_oneR, one_le_64R⟩)
    have h2 : 0 ≤ E₂ := (norm_nonneg _).trans ((hG_approx 1 ⟨half_le_oneR, one_le_fourR⟩).2.2 1 ⟨quarter_le_oneR, one_le_eightR⟩)
    linarith
  have hlog4N_nn : 0 ≤ 1 + Real.log (4 * (N : ℝ)) := by
    have : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    linarith [Real.log_nonneg this]
  have hB_nn : 0 ≤ B_dyadic := by
    dsimp only [B_dyadic]
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 10240)
        (sq_nonneg _)) (sq_nonneg _)) hE12_nn) (Nat.cast_nonneg _)) (sq_nonneg _))
        (pow_nonneg hlog4N_nn 3)
    · exact mul_nonneg
        (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
          (mul_nonneg (nn_ofNat 16) (sq_nonneg _))) (sq_nonneg _))
          (pow_nonneg (mul_nonneg (nn_ofNat 2) hV.le) 3)) hJb)
  have hS_freq_bdd : ∀ u_f ∈ Set.Icc (-U_F) U_F,
      ‖S_freq u_f‖ ≤ (4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic := by
    intro u_f hu_f
    have hη_zero : ∀ a : ℕ, ¬ (Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) → η_bump ((a : ℝ) / Y) = 0 := by
      intro a ha
      by_contra hne
      have hmem := hη_supp (Function.mem_support.mpr hne)
      rw [Set.mem_Icc, le_div_iff₀ hY, div_le_iff₀ hY, one_mul] at hmem
      exact ha hmem
    let T_ab : ℕ → ℕ → ℂ := fun a b =>
      ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, majFreqTerm N q j Y ω u_f C₆ a b m r n s
    have hTab_zero_a : ∀ a : ℕ, ¬ (Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) → ∀ b : ℕ, T_ab a b = 0 := by
      intro a ha b
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      dsimp only [majFreqTerm, C₆, majCoeff]
      split_ifs
      · simp only [hη_zero a ha, Complex.ofReal_zero, zero_mul]
      · rfl
    have hTab_zero_b : ∀ a b : ℕ, ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) → T_ab a b = 0 := by
      intro a b hb
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      dsimp only [majFreqTerm, C₆, majCoeff]
      split_ifs
      · simp only [hη_zero b hb, Complex.ofReal_zero, mul_zero, zero_mul]
      · rfl
    have hS_dyadic : S_freq u_f =
        ∑ d_a ∈ activeDyadicIndices hk cfg N, ∑ d_b ∈ activeDyadicIndices hk cfg N,
          ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
          ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
            T_ab (p_a * a') (p_b * b') := by
      change ∑ a ∈ A_Y, ∑ b ∈ A_Y, T_ab a b = _
      rw [activeProducts_dyadic_sum hsep hwin_le hY (fun a ha => Finset.sum_eq_zero fun b _ => hTab_zero_a a ha b)]
      refine Finset.sum_congr rfl fun d_a _ => ?_
      have hinner_b : ∀ a' p_a,
          (∑ b ∈ A_Y, T_ab (p_a * a') b) =
          ∑ d_b ∈ activeDyadicIndices hk cfg N,
            ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
              T_ab (p_a * a') (p_b * b') := fun a' p_a =>
        activeProducts_dyadic_sum hsep hwin_le hY fun b hb => hTab_zero_b (p_a * a') b hb
      have hrew_b :
          (∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
            ∑ b ∈ A_Y, T_ab (p_a * a') b) =
          ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
            ∑ d_b ∈ activeDyadicIndices hk cfg N,
              ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
                T_ab (p_a * a') (p_b * b') :=
        Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun p_a _ => hinner_b a' p_a
      rw [hrew_b]
      trans ∑ a' ∈ dyadicRestSet hk cfg N Y d_a, ∑ d_b ∈ activeDyadicIndices hk cfg N,
          ∑ p_a ∈ dyadicPrimeSet hk cfg N d_a,
          ∑ b' ∈ dyadicRestSet hk cfg N Y d_b, ∑ p_b ∈ dyadicPrimeSet hk cfg N d_b,
            T_ab (p_a * a') (p_b * b')
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hS_dyadic]
    have hD_card := activeDyadicIndices_card_le (hk := hk) (cfg := cfg) hN2
    calc _ ≤ ∑ d_a ∈ activeDyadicIndices hk cfg N, ∑ d_b ∈ activeDyadicIndices hk cfg N, B_dyadic := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_a hd_a =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b hd_b => ?_))
          exact major_arc_dyadic_pair_bound hq_eq hrad hc'N hM hM' hN₀ hN₀' hMN_le hq₁c'_le_z
            j j₁ j₂ hj_split hY hV hBη hBβ hCM0 hCG0 hE₁_le hE₂_le hJb hη_bdd ξ v β₁ β₂ hβ₁ hβ₂
            (fun p hp => ((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp (Finset.mem_filter.mp hp).1).1.one_le)
            (fun p hp => ((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk⟩).mp (Finset.mem_filter.mp hp).1).1.one_le)
            (hpb_cop d_b) (hpb_cop d_a) (hM_approx u_f hu_f) hG_approx
            (fun ϑ ψ u hu => (hJ_all d_b hd_b ϑ ψ u hu).1)
            (fun ϑ ψ u hu => (hJ_all d_a hd_a ϑ ψ u hu).2)
      _ = ((activeDyadicIndices hk cfg N).card : ℝ) ^ 2 * B_dyadic := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * Real.log (N : ℝ)) ^ 2 * B_dyadic :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_card 2) hB_nn
      _ = (4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic := by ring
  -- Step 3: Bound `‖∫ u_f in (-U_F)..U_F, 𝓕 ψ₁C u_f * S_freq u_f‖` using `hS_freq_bdd`!
  have hF_main :
      ‖∫ u_f in (-U_F)..U_F, 𝓕 ψ₁C u_f * S_freq u_f‖ ≤
      (∫ u_f : ℝ, ‖𝓕 ψ₁C u_f‖) * (4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic := by
    have hUF_le : -U_F ≤ U_F := by linarith
    have hint_norm_le :
        (∫ u_f in (-U_F)..U_F, ‖𝓕 ψ₁C u_f‖) ≤ ∫ u_f : ℝ, ‖𝓕 ψ₁C u_f‖ := by
      rw [intervalIntegral.integral_of_le hUF_le]
      exact MeasureTheory.setIntegral_le_integral hψF_int.norm (ae_of_all _ fun _ => norm_nonneg _)
    calc ‖∫ u_f in (-U_F)..U_F, 𝓕 ψ₁C u_f * S_freq u_f‖
        ≤ ∫ u_f in (-U_F)..U_F, ‖𝓕 ψ₁C u_f‖ * ((4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hUF_le
            (Filter.Eventually.of_forall fun u_f hu_f => ?_)
            ((hψF_cont.norm.mul continuous_const).intervalIntegrable (-U_F) U_F)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hS_freq_bdd u_f ⟨hu_f.1.le, hu_f.2⟩) (norm_nonneg _)
      _ = (∫ u_f in (-U_F)..U_F, ‖𝓕 ψ₁C u_f‖) * ((4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ u_f : ℝ, ‖𝓕 ψ₁C u_f‖) * ((4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic) :=
          mul_le_mul_of_nonneg_right hint_norm_le (mul_nonneg (mul_nonneg (nn_ofNat 4) (sq_nonneg _)) hB_nn)
      _ = (∫ u_f : ℝ, ‖𝓕 ψ₁C u_f‖) * (4 * (Real.log (N : ℝ)) ^ 2) * B_dyadic := by ring
  -- Combine Fourier error + main integral via triangle inequality!
  set S_orig : ℂ := ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
    majArcTerm N q j Y ω ψ₁ C₆ a b m r n s
  set I_main : ℂ := ∫ u_f in (-U_F)..U_F, 𝓕 ψ₁C u_f * S_freq u_f
  have htri : ‖S_orig‖ ≤ ‖S_orig - I_main‖ + ‖I_main‖ := by
    have := norm_add_le (S_orig - I_main) I_main; rwa [sub_add_cancel] at this
  exact htri.trans (add_le_add hF_err hF_main)

/-- Algebraic combination of the three single-arc bounds in `major_arc_prop41_single_arc_bound`. -/
private lemma major_arc_prop41_combine_terms
    {N M N₀ q c c' M_F M_M : ℕ}
    {A₀R C_β A H Y L C_F C_M0 C_MM C_G0 C_GM B_η C_L1 : ℝ}
    (hN3 : 3 ≤ N) (hL2 : 2 ≤ L) (hH_eq : H = A + 10 * A₀R + 10)
    (hMF_ge : A + 3 * A₀R + 2 * C_β + 7 ≤ ((M_F - 1 : ℕ) : ℝ))
    (hMM_ge : (A + 4 * A₀R + 2 * C_β + 10) / 2 + 2 ≤ (M_M : ℝ))
    (hlog4N : 1 + Real.log (4 * (N : ℝ)) ≤ 2 * L)
    (hM1 : 1 ≤ M) (hN₀1 : 1 ≤ N₀) (hMN_le : M * N₀ ≤ N)
    (hc1 : 1 ≤ c) (hq_eq : q = c * c') (hq_le : (q : ℝ) ≤ L ^ A₀R)
    (hCF_nn : 0 ≤ C_F) (hCMM_nn : 0 ≤ C_MM) (hCGM_nn : 0 ≤ C_GM)
    (hC_L1_nn : 0 ≤ C_L1) :
    let V : ℝ := L ^ (A₀R + 2)
    let E_F : ℝ := C_F / L ^ (M_F - 1)
    let E₁ : ℝ := C_MM * (4 : ℝ) ^ M_M * L ^ (A₀R + 2 - 2 * (M_M : ℝ))
    let E₂ : ℝ := C_GM * (9 : ℝ) ^ M_M * L ^ (A₀R + 2 - 2 * (M_M : ℝ))
    let J_bound : ℝ := ((Nat.totient (c * N) : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H)
    let C_t1 : ℝ := 4 * (320 * B_η ^ 2 * C_F * 8)
    let C_t2 : ℝ := 4 * (C_L1 * 4 * (10240 * (B_η + 1) ^ 2 * (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M) * 8))
    let C_t3 : ℝ := 4 * (C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8))
    320 * B_η ^ 2 * (L ^ C_β) ^ 2 * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 +
      C_L1 * (4 * L ^ 2) *
        (10240 * (B_η + 1) ^ 2 * (L ^ C_β) ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 *
            (1 + Real.log (4 * (N : ℝ))) ^ 3 +
          ((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
            ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
              ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound)) ≤
      (1 / 4 : ℝ) * (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by
  intro V E_F E₁ E₂ J_bound C_t1 C_t2 C_t3
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog4N_nn : 0 ≤ 1 + Real.log (4 * (N : ℝ)) := by
    have : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    linarith [Real.log_nonneg this]
  have ht1 :
      320 * B_η ^ 2 * (L ^ C_β) ^ 2 * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3 ≤
      (1 / 4 : ℝ) * C_t1 * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by
    have hexp1 : 2 * C_β + 3 - ((M_F - 1 : ℕ) : ℝ) ≤ -A - 3 * A₀R := by linarith
    have hpow1 : (L ^ C_β) ^ 2 * (1 / L ^ (M_F - 1)) * (2 * L) ^ 3 ≤ 8 * L ^ (-A - 3 * A₀R) := by
      have h1 : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      have h2 : (1 / L ^ (M_F - 1) : ℝ) = L ^ (-((M_F - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hL_pos.le, Real.rpow_natCast, one_div]
      have h3 : (2 * L) ^ 3 = 8 * L ^ (3 : ℝ) := by
        rw [mul_pow, two_pow_threeR, rpow_threeR L]
      rw [h1, h2, h3]
      calc L ^ (2 * C_β) * L ^ (-((M_F - 1 : ℕ) : ℝ)) * (8 * L ^ (3 : ℝ))
          = 8 * (L ^ (2 * C_β) * L ^ (-((M_F - 1 : ℕ) : ℝ)) * L ^ (3 : ℝ)) := by ring
        _ = 8 * L ^ (2 * C_β + 3 - ((M_F - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 2; ring
        _ ≤ 8 * L ^ (-A - 3 * A₀R) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hexp1) (nn_ofNat 8)
    have hcoeff1_nn : 0 ≤ 320 * B_η ^ 2 * C_F :=
      mul_nonneg (mul_nonneg (nn_ofNat 320) (sq_nonneg B_η)) hCF_nn
    calc 320 * B_η ^ 2 * (L ^ C_β) ^ 2 * E_F * (N : ℝ) * Y ^ 2 * (1 + Real.log (4 * (N : ℝ))) ^ 3
        ≤ 320 * B_η ^ 2 * (L ^ C_β) ^ 2 * (C_F / L ^ (M_F - 1)) * (N : ℝ) * Y ^ 2 * (2 * L) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4N_nn hlog4N 3)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 320) (sq_nonneg B_η))
              (sq_nonneg _)) (div_nonneg hCF_nn (pow_nonneg hL_pos.le _))) hN_pos.le) (sq_nonneg Y))
      _ = 320 * B_η ^ 2 * C_F * ((L ^ C_β) ^ 2 * (1 / L ^ (M_F - 1)) * (2 * L) ^ 3) * (N : ℝ) * Y ^ 2 := by ring
      _ ≤ 320 * B_η ^ 2 * C_F * (8 * L ^ (-A - 3 * A₀R)) * (N : ℝ) * Y ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow1 hcoeff1_nn) hN_pos.le) (sq_nonneg _)
      _ = (1 / 4 : ℝ) * C_t1 * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by dsimp only [C_t1]; ring
  have ht2 :
      C_L1 * (4 * L ^ 2) *
        (10240 * (B_η + 1) ^ 2 * (L ^ C_β) ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 *
          (1 + Real.log (4 * (N : ℝ))) ^ 3) ≤
      (1 / 4 : ℝ) * C_t2 * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by
    have hexp2 : 2 + 2 * C_β + (A₀R + 2 - 2 * (M_M : ℝ)) + 3 ≤ -A - 3 * A₀R := by linarith
    have hE_sum : E₁ + E₂ = (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M) * L ^ (A₀R + 2 - 2 * (M_M : ℝ)) := by
      dsimp only [E₁, E₂]; ring
    have hpow2 : L ^ 2 * (L ^ C_β) ^ 2 * L ^ (A₀R + 2 - 2 * (M_M : ℝ)) * (2 * L) ^ 3 ≤
        8 * L ^ (-A - 3 * A₀R) := by
      have h1 : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      have h2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := rpow_twoR L
      have h3 : (2 * L) ^ 3 = 8 * L ^ (3 : ℝ) := by
        rw [mul_pow, two_pow_threeR, rpow_threeR L]
      rw [h1, h2, h3]
      calc L ^ (2 : ℝ) * L ^ (2 * C_β) * L ^ (A₀R + 2 - 2 * (M_M : ℝ)) * (8 * L ^ (3 : ℝ))
          = 8 * (L ^ (2 : ℝ) * L ^ (2 * C_β) * L ^ (A₀R + 2 - 2 * (M_M : ℝ)) * L ^ (3 : ℝ)) := by ring
        _ = 8 * L ^ (2 + 2 * C_β + (A₀R + 2 - 2 * (M_M : ℝ)) + 3) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        _ ≤ 8 * L ^ (-A - 3 * A₀R) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hexp2) (nn_ofNat 8)
    have hCMG_nn : 0 ≤ C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M :=
      add_nonneg (mul_nonneg hCMM_nn (pow_nonneg (nn_ofNat 4) _))
        (mul_nonneg hCGM_nn (pow_nonneg (nn_ofNat 9) _))
    have hE12_nn : 0 ≤ E₁ + E₂ := by
      rw [hE_sum]; exact mul_nonneg hCMG_nn (Real.rpow_nonneg hL_pos.le _)
    have hcoeff2_nn : 0 ≤ C_L1 * 4 * (10240 * (B_η + 1) ^ 2 * (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M)) :=
      mul_nonneg (mul_nonneg hC_L1_nn (nn_ofNat 4))
        (mul_nonneg (mul_nonneg (nn_ofNat 10240) (sq_nonneg _)) hCMG_nn)
    calc C_L1 * (4 * L ^ 2) *
          (10240 * (B_η + 1) ^ 2 * (L ^ C_β) ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 *
            (1 + Real.log (4 * (N : ℝ))) ^ 3)
        ≤ C_L1 * (4 * L ^ 2) *
          (10240 * (B_η + 1) ^ 2 * (L ^ C_β) ^ 2 * (E₁ + E₂) * (N : ℝ) * Y ^ 2 * (2 * L) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4N_nn hlog4N 3)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 10240) (sq_nonneg _))
                  (sq_nonneg _)) hE12_nn) hN_pos.le) (sq_nonneg Y)))
              (mul_nonneg hC_L1_nn (mul_nonneg (nn_ofNat 4) (sq_nonneg L)))
      _ = C_L1 * 4 * (10240 * (B_η + 1) ^ 2 * (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M)) *
          (L ^ 2 * (L ^ C_β) ^ 2 * L ^ (A₀R + 2 - 2 * (M_M : ℝ)) * (2 * L) ^ 3) * (N : ℝ) * Y ^ 2 := by
          rw [hE_sum]; ring
      _ ≤ C_L1 * 4 * (10240 * (B_η + 1) ^ 2 * (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M)) *
          (8 * L ^ (-A - 3 * A₀R)) * (N : ℝ) * Y ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow2 hcoeff2_nn) hN_pos.le) (sq_nonneg _)
      _ = (1 / 4 : ℝ) * C_t2 * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by dsimp only [C_t2]; ring
  have ht3 :
      C_L1 * (4 * L ^ 2) *
        (((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
          ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
            ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound)) ≤
      (1 / 4 : ℝ) * C_t3 * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by
    have hφ_pos : (0 : ℝ) < (Nat.totient (c * N) : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hc1 (by omega)))
    have hMN_pos : (0 : ℝ) < ((M * N₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hM1 hN₀1)
    have hq4 : (c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 = (q : ℝ) ^ 4 := by
      have hqC : (q : ℝ) = (c : ℝ) * (c' : ℝ) := by exact_mod_cast hq_eq
      rw [hqC]; ring
    have hq4_le : (q : ℝ) ^ 4 ≤ L ^ (4 * A₀R) := by
      calc (q : ℝ) ^ 4 ≤ (L ^ A₀R) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 4
        _ = L ^ (4 * A₀R) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    have hV3 : (2 * V) ^ 3 = 8 * L ^ (3 * A₀R + 6) := by
      dsimp only [V]
      rw [mul_pow, two_pow_threeR, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      congr 2; push_cast; ring
    have hcancel :
        ((q : ℝ) ^ 4 / (Nat.totient (c * N) : ℝ)) * (((M * N₀ : ℕ) : ℝ) ^ 2 * J_bound) =
        (q : ℝ) ^ 4 * ((M * N₀ : ℕ) : ℝ) * L ^ (-H) := by
      dsimp only [J_bound]
      rw [show ((q : ℝ) ^ 4 / (Nat.totient (c * N) : ℝ)) *
            (((M * N₀ : ℕ) : ℝ) ^ 2 * ((Nat.totient (c * N) : ℝ) / ((M * N₀ : ℕ) : ℝ) * L ^ (-H))) =
          (q : ℝ) ^ 4 * ((M * N₀ : ℕ) : ℝ) * L ^ (-H) *
            ((Nat.totient (c * N) : ℝ) / (Nat.totient (c * N) : ℝ)) *
            (((M * N₀ : ℕ) : ℝ) / ((M * N₀ : ℕ) : ℝ)) by ring,
        div_self hφ_pos.ne', div_self hMN_pos.ne', mul_one, mul_one]
    have hpow3 : L ^ 2 * L ^ (4 * A₀R) * L ^ (3 * A₀R + 6) * L ^ (-H) ≤ L ^ (-A - 3 * A₀R) := by
      rw [rpow_twoR L, ← Real.rpow_add hL_pos,
        ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hMN_le_N : ((M * N₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
    have hpref3_nn : 0 ≤ C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8) * Y ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hC_L1_nn (nn_ofNat 4))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (nn_ofNat 16)) (nn_ofNat 8))) (sq_nonneg Y)
    have hL3A6_nn : 0 ≤ L ^ (3 * A₀R + 6) := Real.rpow_nonneg hL_pos.le _
    have hLmH_nn : 0 ≤ L ^ (-H) := Real.rpow_nonneg hL_pos.le _
    calc C_L1 * (4 * L ^ 2) *
          (((c : ℝ) ^ 2 * (c' : ℝ) ^ 2 * (q : ℝ) ^ 2 / (Nat.totient (c * N) : ℝ)) *
            ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * (16 * Y ^ 2) *
              ((M * N₀ : ℕ) : ℝ) ^ 2 * (2 * V) ^ 3 * J_bound))
        = C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16) * Y ^ 2 *
            L ^ 2 * (2 * V) ^ 3 *
            (((q : ℝ) ^ 4 / (Nat.totient (c * N) : ℝ)) * (((M * N₀ : ℕ) : ℝ) ^ 2 * J_bound)) := by
            rw [hq4]; ring
      _ = C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8) * Y ^ 2 *
            ((M * N₀ : ℕ) : ℝ) * (L ^ 2 * (q : ℝ) ^ 4 * L ^ (3 * A₀R + 6) * L ^ (-H)) := by
            rw [hcancel, hV3]; ring
      _ ≤ C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8) * Y ^ 2 *
            (N : ℝ) * (L ^ 2 * L ^ (4 * A₀R) * L ^ (3 * A₀R + 6) * L ^ (-H)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMN_le_N hpref3_nn)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hq4_le (sq_nonneg _)) hL3A6_nn) hLmH_nn)
              (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg L) (pow_nonneg (Nat.cast_nonneg q) 4)) hL3A6_nn) hLmH_nn)
              (mul_nonneg hpref3_nn hN_pos.le)
      _ ≤ C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8) * Y ^ 2 *
            (N : ℝ) * L ^ (-A - 3 * A₀R) :=
            mul_le_mul_of_nonneg_left hpow3 (mul_nonneg hpref3_nn hN_pos.le)
      _ = (1 / 4 : ℝ) * C_t3 * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by dsimp only [C_t3]; ring
  rw [mul_add]
  linarith [ht1, ht2, ht3]

/-- Single-arc `(q, j, ω)` bound helper for `major_arc_proposition_4_1`: applies
`major_arc_single_arc_omega_bound` with the `L`-power truncation choices and simplifies
all exponents to `L ^ (-A - 3 * A₀R)`. -/
private lemma major_arc_prop41_single_arc_bound
    {k : ℕ} {hk0 : 0 < k} {cfg : WindowConfig k}
    {N M M' N₀ N₀' q₁ q j M_F M_M : ℕ} [NeZero N] [NeZero q₁]
    {αR ζR A₀R δ₁ C_β A H Y ω v C_F C_M0 C_MM C_G0 C_GM B_η : ℝ}
    (hN3 : 3 ≤ N) (hL2 : 2 ≤ Real.log (N : ℝ))
    (hA₀_pos : 0 < A₀R) (hA₀_gt2 : 2 < A₀R)
    (hH_eq : H = A + 10 * A₀R + 10)
    (hMF_ge : A + 3 * A₀R + 2 * C_β + 7 ≤ ((M_F - 1 : ℕ) : ℝ))
    (hMM2 : 2 ≤ M_M) (hMM_ge : (A + 4 * A₀R + 2 * C_β + 10) / 2 + 2 ≤ (M_M : ℝ))
    (hsep : cfg.WindowsSeparated N)
    (hwin_le : ∀ r ∈ cfg.primeWindow N ⟨0, hk0⟩, r ≤ N)
    (hlam0_ge : (Real.log (N : ℝ)) ^ αR ≤ cfg.lam N ⟨0, hk0⟩)
    (h4L3_lt : 4 * (Real.log (N : ℝ)) ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ αR))
    (hq1_le_expζ : (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀R + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζR))
    (hlog4N : 1 + Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ))
    (hE1_le1 : C_MM * (4 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1)
    (hE2_le1 : C_GM * (9 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1)
    (hM1 : 1 ≤ M) (hM_lo : (N : ℝ) ^ δ₁ ≤ (M : ℝ)) (hMM' : M ≤ M') (hM'2M : M' ≤ 2 * M)
    (hN₀1 : 1 ≤ N₀) (hN₀_lo : (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ)) (hN₀N₀' : N₀ ≤ N₀') (hN₀'2N₀ : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N)
    (hY_pos : 0 < Y) (hv : |v| ≤ (Real.log (N : ℝ)) ^ 10)
    (hCF_nn : 0 ≤ C_F) (hCM0_nn : 0 ≤ C_M0) (hCMM_nn : 0 ≤ C_MM)
    (hCG0_nn : 0 ≤ C_G0) (hCGM_nn : 0 ≤ C_GM) (hBη_nn : 0 ≤ B_η)
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A₀R)
    (hω : ω ∈ Set.Icc (-2 * (Real.log (N : ℝ)) ^ A₀R) (2 * (Real.log (N : ℝ)) ^ A₀R))
    {ψ₁ η_bump : ℝ → ℝ}
    (hψF_cont : Continuous (𝓕 (fun t : ℝ => (ψ₁ t : ℂ))))
    (hψF_int : Integrable (𝓕 (fun t : ℝ => (ψ₁ t : ℂ))))
    (hψ_approx : ∀ x : ℝ,
      ‖(ψ₁ x : ℂ) -
        ∫ u_f in (-(Real.log (N : ℝ)))..(Real.log (N : ℝ)),
          𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f *
            Complex.exp (2 * Real.pi * Complex.I * (u_f : ℂ) * (x : ℂ))‖ ≤
        C_F / (Real.log (N : ℝ)) ^ (M_F - 1))
    (hη_supp : Function.support η_bump ⊆ Set.Icc (1 : ℝ) 4)
    (hBη : ∀ x, |η_bump x| ≤ B_η)
    (hM_mell : ∀ ρ ∈ Set.Icc (1 : ℝ) 1, ∀ lam : ℝ,
      Continuous (mellinExpHat smoothBumpHalf32 ρ lam) ∧
      (∀ t, ‖mellinExpHat smoothBumpHalf32 ρ lam t‖ ≤ C_M0) ∧
      (∀ x ∈ Set.Icc ((1 / 4 : ℝ) / (1 : ℝ)) ((64 : ℝ) / (1 : ℝ)), ∀ V > 0,
        ‖(smoothBumpHalf32 (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-V)..V, mellinExpHat smoothBumpHalf32 ρ lam (-t) * (x : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
          C_MM * (1 + |lam|) ^ M_M / V ^ (M_M - 1)))
    (hG_mell : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 4, ∀ lam : ℝ,
      Continuous (mellinExpHat η_bump ρ lam) ∧
      (∀ t, ‖mellinExpHat η_bump ρ lam t‖ ≤ C_G0) ∧
      (∀ x ∈ Set.Icc ((1 : ℝ) / (4 : ℝ)) ((4 : ℝ) / (1 / 2 : ℝ)), ∀ V > 0,
        ‖(η_bump (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-V)..V, mellinExpHat η_bump ρ lam (-t) * (x : ℂ) ^ (Complex.I * (t : ℂ))‖ ≤
          C_GM * (1 + |lam|) ^ M_M / V ^ (M_M - 1)))
    (ξ : DirichletCharacter ℂ q₁) (β₁ β₂ : ℕ → ℂ)
    (hβ₁ : ∀ n, ‖β₁ n‖ ≤ (Real.log (N : ℝ)) ^ C_β)
    (hβ₂ : ∀ n, ‖β₂ n‖ ≤ (Real.log (N : ℝ)) ^ C_β)
    (hJ_thm_N :
      ∀ (Q : ℕ) [NeZero Q], N ≤ Q → (Q : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ A₀R →
      (∀ p : ℕ, p.Prime → p ∣ Q → p ∣ N) →
      ∀ (q_ext : ℕ) [NeZero q_ext], (q_ext : ℝ) ≤ (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀R →
      ∀ (ξ_ext : DirichletCharacter ℂ q_ext),
      ∀ (M M' N₀ N₀' : ℕ),
        (N : ℝ) ^ δ₁ ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ) → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ →
        M * N₀ ≤ N →
      ∀ (P_scale : ℕ) (P_set : Finset ℕ),
        2 ≤ P_scale →
        Real.exp ((Real.log (N : ℝ)) ^ αR) ≤ 2 * (P_scale : ℝ) →
        P_scale ≤ N →
        (∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale) →
      ∀ (θ_char : ℕ → ℂ), (∀ p, ‖θ_char p‖ ≤ 1) →
      ∀ (β_seq : ℕ → ℂ), (∀ n ∈ Finset.Ioc N₀ N₀', ‖β_seq n‖ ≤ (Real.log (N : ℝ)) ^ C_β) →
      ∀ (T_int u v : ℝ), 0 ≤ T_int → T_int ≤ 2 * (Real.log (N : ℝ)) ^ (A₀R + 4) →
        |u| ≤ 2 * (Real.log (N : ℝ)) ^ (A₀R + 4) → |v| ≤ (Real.log (N : ℝ)) ^ 10 →
        ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int,
            ‖P_tilde P_scale P_set θ_char χ (τ + u) *
              M_tilde_twisted M M' ⌊Real.exp ((Real.log (N : ℝ)) ^ ζR)⌋₊ N ξ_ext χ (τ - v) *
              N_tilde N₀ N₀' β_seq χ τ‖ ^ 2 ≤
          ((Nat.totient Q : ℝ) / ((M * N₀ : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ (-H)) :
    let L : ℝ := Real.log (N : ℝ)
    let z : ℕ := ⌊Real.exp (L ^ ζR)⌋₊
    let C_L1 : ℝ := ∫ u_f : ℝ, ‖𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f‖
    let C_t1 : ℝ := 4 * (320 * B_η ^ 2 * C_F * 8)
    let C_t2 : ℝ := 4 * (C_L1 * 4 * (10240 * (B_η + 1) ^ 2 * (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M) * 8))
    let C_t3 : ℝ := 4 * (C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8))
    let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    let MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
    let NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
    ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
      majArcTerm N q (j : ℤ) Y ω ψ₁ (majCoeff η_bump Y z ξ v β₁ β₂) a b m r n s‖ ≤
      (1 / 4 : ℝ) * (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by
  intro L z C_L1 C_t1 C_t2 C_t3 A_Y MF NF
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hC_L1_nn : 0 ≤ C_L1 := integral_nonneg fun _ => norm_nonneg _
  set V : ℝ := L ^ (A₀R + 2)
  have hV_int_pos : 0 < V := Real.rpow_pos_of_pos hL_pos _
  have hLA_ge1 : 1 ≤ L ^ A₀R := Real.one_le_rpow hL1 hA₀_pos.le
  have hL_le_LA : L ≤ L ^ A₀R := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ A₀R := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hV_le_Tmax : V ≤ 2 * L ^ (A₀R + 4) := by
    have h1 : L ^ (A₀R + 2) ≤ L ^ (A₀R + 4) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith [Real.rpow_pos_of_pos hL_pos (A₀R + 4)]
  set E_F : ℝ := C_F / L ^ (M_F - 1)
  set E₁ : ℝ := C_MM * (4 : ℝ) ^ M_M * L ^ (A₀R + 2 - 2 * (M_M : ℝ))
  set E₂ : ℝ := C_GM * (9 : ℝ) ^ M_M * L ^ (A₀R + 2 - 2 * (M_M : ℝ))
  obtain ⟨c, c', j₁, j₂, hc1, hc'1, hq_eq, hrad, hc'N, hj_split⟩ :=
    exists_rad_dvd_coprime_split hq1 (j : ℤ)
  have : NeZero q := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  have : NeZero c' := ⟨by omega⟩
  have : NeZero (c * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have : NeZero (q₁ * c') := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩
  have hc_le_q : c ≤ q := Nat.le_of_dvd (by omega) ⟨c', hq_eq⟩
  have hc'_le_q : c' ≤ q := Nat.le_of_dvd (by omega) ⟨c, by rw [mul_comm, hq_eq]⟩
  have hq₁c'_le_z : q₁ * c' ≤ z := by
    have h1 : ((q₁ * c' : ℕ) : ℝ) ≤ (q₁ : ℝ) * L ^ A₀R := by
      push_cast; exact mul_le_mul_of_nonneg_left ((by exact_mod_cast hc'_le_q : (c' : ℝ) ≤ q).trans hq_le) (Nat.cast_nonneg _)
    have h2 : Real.exp (L ^ ζR) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    exact_mod_cast (show ((q₁ * c' : ℕ) : ℝ) ≤ (z : ℝ) by linarith)
  have hq_lt_exp : (q : ℝ) < Real.exp (cfg.lam N ⟨0, hk0⟩) := by
    have hLA_lt : L ^ A₀R ≤ 4 * L ^ (3 * A₀R) := by
      have h1 : L ^ A₀R ≤ L ^ (3 * A₀R) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith [Real.rpow_pos_of_pos hL_pos A₀R]
    calc (q : ℝ) ≤ L ^ A₀R := hq_le
      _ ≤ 4 * L ^ (3 * A₀R) := hLA_lt
      _ < (1 / 4 : ℝ) * Real.exp (L ^ αR) := h4L3_lt
      _ < Real.exp (L ^ αR) := by linarith [Real.exp_pos (L ^ αR)]
      _ ≤ Real.exp (cfg.lam N ⟨0, hk0⟩) := Real.exp_le_exp.mpr hlam0_ge
  have hω_abs : |ω| ≤ 2 * L ^ A₀R := abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hV_pow : (V ^ (M_M - 1) : ℝ) = L ^ ((A₀R + 2) * ((M_M : ℝ) - 1)) := by
    dsimp only [V]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le, Nat.cast_sub (by omega : 1 ≤ M_M), Nat.cast_one]
  have hM_ap : ∀ u_f ∈ Set.Icc (-L) L,
      let lam : ℝ := (u_f + ω) * (((M * N₀ : ℕ) : ℝ) / (N : ℝ))
      Continuous (mellinExpHat smoothBumpHalf32 1 lam) ∧
      (∀ t, ‖mellinExpHat smoothBumpHalf32 1 lam t‖ ≤ C_M0) ∧
      (∀ x ∈ Set.Icc (1 / 4 : ℝ) 64,
        ‖(smoothBumpHalf32 (1 * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (lam : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ τ in (-V)..V, mellinExpHat smoothBumpHalf32 1 lam (-τ) * (x : ℂ) ^ (Complex.I * (τ : ℂ))‖ ≤ E₁) := by
    intro u_f hu_f lam
    have hbase := hM_mell 1 ⟨le_rfl, le_rfl⟩ lam
    refine ⟨hbase.1, hbase.2.1, fun x hx => ?_⟩
    have h1 := hbase.2.2 x (by simpa only [div_one] using hx) V hV_int_pos
    have hκ_le : ((M * N₀ : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast hMN_le)
    have hlam_abs : |lam| ≤ 3 * L ^ A₀R := by
      dsimp only [lam]
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((M * N₀ : ℕ) : ℝ) / (N : ℝ) from
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have hu_abs : |u_f| ≤ L := abs_le.mpr hu_f
      have hadd : |u_f + ω| ≤ 3 * L ^ A₀R := (abs_add_le u_f ω).trans (by linarith)
      exact (mul_le_mul hadd hκ_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (nn_ofNat 3) (Real.rpow_nonneg hL_pos.le _))).trans_eq (mul_one _)
    have h1lam : 1 + |lam| ≤ 4 * L ^ A₀R := by linarith
    have hpow_num : (1 + |lam|) ^ M_M ≤ (4 : ℝ) ^ M_M * L ^ (A₀R * (M_M : ℝ)) := by
      calc (1 + |lam|) ^ M_M ≤ (4 * L ^ A₀R) ^ M_M :=
            pow_le_pow_left₀ (by linarith [abs_nonneg lam]) h1lam M_M
        _ = (4 : ℝ) ^ M_M * (L ^ A₀R) ^ (M_M : ℕ) := mul_pow _ _ _
        _ = (4 : ℝ) ^ M_M * L ^ (A₀R * (M_M : ℝ)) := by
            rw [← Real.rpow_natCast (L ^ A₀R) M_M, ← Real.rpow_mul hL_pos.le]
    calc _ ≤ C_MM * (1 + |lam|) ^ M_M / V ^ (M_M - 1) := h1
      _ ≤ C_MM * ((4 : ℝ) ^ M_M * L ^ (A₀R * (M_M : ℝ))) / L ^ ((A₀R + 2) * ((M_M : ℝ) - 1)) := by
          rw [hV_pow]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_num hCMM_nn)
            (Real.rpow_nonneg hL_pos.le _)
      _ = C_MM * (4 : ℝ) ^ M_M * (L ^ (A₀R * (M_M : ℝ)) / L ^ ((A₀R + 2) * ((M_M : ℝ) - 1))) := by ring
      _ = E₁ := by
          dsimp only [E₁]; rw [← Real.rpow_sub hL_pos]; congr 2; ring
  have hG_ap : ∀ ρ ∈ Set.Icc (1 / 2 : ℝ) 4,
      Continuous (mellinExpHat η_bump ρ (-ω * ρ)) ∧
      (∀ t, ‖mellinExpHat η_bump ρ (-ω * ρ) t‖ ≤ C_G0) ∧
      (∀ x ∈ Set.Icc (1 / 4 : ℝ) 8,
        ‖(η_bump (ρ * x) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((-ω * ρ : ℝ) : ℂ) * (x : ℂ)) -
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ u in (-V)..V, mellinExpHat η_bump ρ (-ω * ρ) (-u) * (x : ℂ) ^ (Complex.I * (u : ℂ))‖ ≤ E₂) := by
    intro ρ hρ
    have hbase := hG_mell ρ hρ (-ω * ρ)
    refine ⟨hbase.1, hbase.2.1, fun x hx => ?_⟩
    have h1 := hbase.2.2 x ⟨hx.1, hx.2.trans eight_le_four_div_half⟩ V hV_int_pos
    have hρ_pos : 0 < ρ := by linarith [hρ.1]
    have hlam_abs : |-ω * ρ| ≤ 8 * L ^ A₀R := by
      rw [abs_mul, abs_neg, abs_of_pos hρ_pos]
      exact (mul_le_mul hω_abs hρ.2 hρ_pos.le
        (mul_nonneg (nn_ofNat 2) (Real.rpow_nonneg hL_pos.le _))).trans_eq (by ring)
    have h1lam : 1 + |-ω * ρ| ≤ 9 * L ^ A₀R := by linarith
    have hpow_num : (1 + |-ω * ρ|) ^ M_M ≤ (9 : ℝ) ^ M_M * L ^ (A₀R * (M_M : ℝ)) := by
      calc (1 + |-ω * ρ|) ^ M_M ≤ (9 * L ^ A₀R) ^ M_M :=
            pow_le_pow_left₀ (by linarith [abs_nonneg (-ω * ρ)]) h1lam M_M
        _ = (9 : ℝ) ^ M_M * (L ^ A₀R) ^ (M_M : ℕ) := mul_pow _ _ _
        _ = (9 : ℝ) ^ M_M * L ^ (A₀R * (M_M : ℝ)) := by
            rw [← Real.rpow_natCast (L ^ A₀R) M_M, ← Real.rpow_mul hL_pos.le]
    calc _ ≤ C_GM * (1 + |-ω * ρ|) ^ M_M / V ^ (M_M - 1) := h1
      _ ≤ C_GM * ((9 : ℝ) ^ M_M * L ^ (A₀R * (M_M : ℝ))) / L ^ ((A₀R + 2) * ((M_M : ℝ) - 1)) := by
          rw [hV_pow]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_num hCGM_nn)
            (Real.rpow_nonneg hL_pos.le _)
      _ = C_GM * (9 : ℝ) ^ M_M * (L ^ (A₀R * (M_M : ℝ)) / L ^ ((A₀R + 2) * ((M_M : ℝ) - 1))) := by ring
      _ = E₂ := by
          dsimp only [E₂]; rw [← Real.rpow_sub hL_pos]; congr 2; ring
  set J_bound : ℝ := ((Nat.totient (c * N) : ℝ) / ((M * N₀ : ℕ) : ℝ)) * L ^ (-H)
  have hJ_all : ∀ d ∈ activeDyadicIndices hk0 cfg N,
      ∀ (ϑ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ c') (u : ℝ),
        u ∈ Set.Icc (-V) V →
        (∑ χ : DirichletCharacter ℂ (c * N),
          ∫ τ in (-V)..V,
            ‖P_tilde (2 ^ d) (dyadicPrimeSet hk0 cfg N d) (fun p => ϑ p * ψ p) χ (τ + u) *
              M_tilde_twisted M M' z N
                (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                  DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
              N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₁ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
          J_bound) ∧
        (∑ χ : DirichletCharacter ℂ (c * N),
          ∫ τ in (-V)..V,
            ‖P_tilde (2 ^ d) (dyadicPrimeSet hk0 cfg N d) (fun p => ϑ p * ψ p) χ (τ + u) *
              M_tilde_twisted M M' z N
                (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
                  DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ) χ (τ - v) *
              N_tilde N₀ N₀' (fun n => if Nat.Coprime n N then β₂ n * OmegaChar c' N j₂ ψ n else 0) χ τ‖ ^ 2 ≤
          J_bound) := by
    intro d hd ϑ ψ u hu
    have hd_p := activeDyadicIndices_props hd hwin_le
    have hQ_rad : ∀ r : ℕ, r.Prime → r ∣ c * N → r ∣ N := fun r hr hrdvd => by
      rcases hr.dvd_mul.mp hrdvd with hrc | hrN
      · exact hrad r hr hrc
      · exact hrN
    have hQ_le : ((c * N : ℕ) : ℝ) ≤ (N : ℝ) * L ^ A₀R := by
      push_cast
      have hc_le : (c : ℝ) ≤ L ^ A₀R := (by exact_mod_cast hc_le_q : (c : ℝ) ≤ q).trans hq_le
      calc (c : ℝ) * (N : ℝ) ≤ L ^ A₀R * (N : ℝ) := mul_le_mul_of_nonneg_right hc_le hN_pos.le
        _ = (N : ℝ) * L ^ A₀R := mul_comm _ _
    have hqext_le : ((q₁ * c' : ℕ) : ℝ) ≤ (q₁ : ℝ) * L ^ A₀R := by
      push_cast
      exact mul_le_mul_of_nonneg_left ((by exact_mod_cast hc'_le_q : (c' : ℝ) ≤ q).trans hq_le) (Nat.cast_nonneg _)
    have hP_lo : Real.exp (L ^ αR) ≤ 2 * ((2 ^ d : ℕ) : ℝ) :=
      (Real.exp_le_exp.mpr hlam0_ge).trans hd_p.2.2.1
    have hθ_bdd : ∀ r : ℕ, ‖ϑ r * ψ r‖ ≤ 1 := fun r => by
      rw [norm_mul]
      exact (mul_le_mul (DirichletCharacter.norm_le_one ϑ _) (DirichletCharacter.norm_le_one ψ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hu_abs : |u| ≤ 2 * L ^ (A₀R + 4) := (abs_le.mpr hu).trans hV_le_Tmax
    have hβ_bdd : ∀ (β : ℕ → ℂ), (∀ n, ‖β n‖ ≤ L ^ C_β) →
        ∀ n ∈ Finset.Ioc N₀ N₀', ‖(if Nat.Coprime n N then β n * OmegaChar c' N j₂ ψ n else 0)‖ ≤ L ^ C_β := by
      intro β hβ n _
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul (hβ n) (norm_OmegaChar_le_one c' N j₂ ψ n) (norm_nonneg _)
          (Real.rpow_nonneg hL_pos.le C_β)).trans_eq (mul_one _)
      · rw [norm_zero]; exact Real.rpow_nonneg hL_pos.le C_β
    constructor
    · exact hJ_thm_N (c * N) (Nat.le_mul_of_pos_left N hc1) hQ_le hQ_rad (q₁ * c') hqext_le
        (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
          DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ)
        M M' N₀ N₀' hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le
        (2 ^ d) (dyadicPrimeSet hk0 cfg N d) hd_p.1 hP_lo hd_p.2.1 hd_p.2.2.2
        (fun r => ϑ r * ψ r) hθ_bdd _ (hβ_bdd β₁ hβ₁) V u v hV_int_pos.le hV_le_Tmax hu_abs hv
    · exact hJ_thm_N (c * N) (Nat.le_mul_of_pos_left N hc1) hQ_le hQ_rad (q₁ * c') hqext_le
        (DirichletCharacter.changeLevel (dvd_mul_right q₁ c') ξ *
          DirichletCharacter.changeLevel (dvd_mul_left c' q₁) ψ)
        M M' N₀ N₀' hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le
        (2 ^ d) (dyadicPrimeSet hk0 cfg N d) hd_p.1 hP_lo hd_p.2.1 hd_p.2.2.2
        (fun r => ϑ r * ψ r) hθ_bdd _ (hβ_bdd β₂ hβ₂) V u v hV_int_pos.le hV_le_Tmax hu_abs hv
  have hsingle := major_arc_single_arc_omega_bound hsep hwin_le (by omega) hq_eq hrad hc'N
    hM1 hM'2M hN₀1 hN₀'2N₀ hMN_le hq₁c'_le_z hq_lt_exp (j : ℤ) j₁ j₂ hj_split
    hY_pos hL_pos hV_int_pos hBη_nn (Real.rpow_nonneg hL_pos.le C_β)
    (div_nonneg hCF_nn (pow_nonneg hL_pos.le _))
    hCM0_nn hCG0_nn hE1_le1 hE2_le1
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hL_pos.le _))
    hψF_cont hψF_int
    hψ_approx hη_supp hBη ξ v β₁ β₂ hβ₁ hβ₂ hM_ap hG_ap hJ_all
  exact hsingle.trans (major_arc_prop41_combine_terms hN3 hL2 hH_eq hMF_ge hMM_ge
    hlog4N hM1 hN₀1 hMN_le hc1 hq_eq hq_le hCF_nn hCMM_nn hCGM_nn hC_L1_nn)

/-- Exact arc decomposition of the 6-fold major-arc bilinear sum with abstract coefficients `C₆`. -/
private lemma Q_Y_maj_inner_eq_sum_arcs
    {A_Y MF NF : Finset ℕ} {N : ℕ} {L A₀R Y : ℝ}
    (hL1 : 1 ≤ L) (hA₀ : 0 ≤ A₀R) (hY_pos : 0 < Y) (hsep_arc : 4 * L ^ (3 * A₀R) < Y)
    (ψ₁ : ℝ → ℝ) (C₆ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
      if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
        C₆ a b m r n s * H_maj L A₀R Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
      else 0) =
    ∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
      ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
        (1 / (Y : ℂ)) * ∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R),
          ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
            majArcTerm N q (j : ℤ) Y ω ψ₁ C₆ a b m r n s := by
  let Q_set := Finset.Icc 1 ⌊L ^ A₀R⌋₊
  let J_set : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun j => Nat.Coprime j q)
  let F_arc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s q j =>
    (1 / (Y : ℂ)) * ∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R),
      majArcTerm N q (j : ℤ) Y ω ψ₁ C₆ a b m r n s
  have hrew : ∀ a b m r n s : ℕ,
      (if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
        C₆ a b m r n s * H_maj L A₀R Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
      else 0) =
      ∑ q ∈ Q_set, ∑ j ∈ J_set q, F_arc a b m r n s q j := by
    intro a b m r n s
    by_cases hdvd : (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s)
    · rw [ite_eq_left hdvd, H_maj_eq_sum_arc_integral hL1 hA₀ hY_pos hsep_arc ψ₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [F_arc, majArcTerm]
      rw [← mul_assoc, mul_comm _ (1 / (Y : ℂ)), mul_assoc, ← intervalIntegral.integral_const_mul]
      refine congrArg (fun z => (1 / (Y : ℂ)) * z) ?_
      refine intervalIntegral.integral_congr fun ω _ => ?_
      rw [ite_eq_left hdvd]
      simp only [Int.cast_natCast]
    · rw [ite_eq_right hdvd]
      symm
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun j _ => ?_
      dsimp only [F_arc, majArcTerm]
      rw [intervalIntegral.integral_congr fun ω _ => ite_eq_right hdvd,
        intervalIntegral.integral_zero, mul_zero]
  have h1 :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
        if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
          C₆ a b m r n s * H_maj L A₀R Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
        else 0) =
      ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
        ∑ q ∈ Q_set, ∑ j ∈ J_set q, F_arc a b m r n s q j :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hrew _ _ _ _ _ _
  refine h1.trans ((sum6_comm_inner A_Y A_Y MF MF NF NF Q_set
    (fun a b m r n s q => ∑ j ∈ J_set q, F_arc a b m r n s q j)).trans ?_)
  refine Finset.sum_congr rfl fun q _ => ?_
  refine (sum6_comm_inner A_Y A_Y MF MF NF NF (J_set q)
    (fun a b m r n s j => F_arc a b m r n s q j)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [F_arc]
  rw [sum6_const_mul]
  refine congrArg (fun z => (1 / (Y : ℂ)) * z) ?_
  exact (integral_sum6_continuous A_Y A_Y MF MF NF NF
    (fun a b m r n s ω => majArcTerm N q (j : ℤ) Y ω ψ₁ C₆ a b m r n s)
    fun _ _ _ _ _ _ _ _ _ _ _ _ => by
      dsimp only [majArcTerm]
      split_ifs
      · exact continuous_const.mul
          (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul
              (continuous_const.add (Complex.continuous_ofReal.div_const _))).mul
              continuous_const)))
      · exact continuous_const).symm

/-- Eventual threshold bundle for `major_arc_proposition_4_1`. -/
private lemma major_arc_prop41_thresholds {σ₀ : ℝ} (hQRH : QRH σ₀)
    {k : ℕ} (cfg : WindowConfig k) (N_J q₁ M_M : ℕ) (hq₁ : 1 ≤ q₁)
    {αR ζR A₀R δ₁ C_MM C_GM : ℝ}
    (hα_pos : 0 < αR) (hζ_pos : 0 < ζR) (hA₀_pos : 0 < A₀R) (hδ₁_pos : 0 < δ₁)
    (hexp_neg : A₀R + 2 - 2 * (M_M : ℝ) < 0) :
    ∃ N_thr : ℕ, ∀ N : ℕ, N_thr ≤ N →
      N_J ≤ N ∧ 3 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      cfg.windowConstant / 2 ≤ V_active cfg N ∧
      cfg.WindowsSeparated N ∧
      cfg.activeScaleUpper N < (N : ℝ) ^ (1 / 2 : ℝ) ∧
      4 * (Real.log (N : ℝ)) ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ αR) ∧
      (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀R + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζR) ∧
      1 + Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ₁ ∧
      C_MM * (4 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1 ∧
      C_GM * (9 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1 := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_N : ∀ᶠ N : ℕ in atTop,
      N_J ≤ N ∧ 3 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      cfg.windowConstant / 2 ≤ V_active cfg N ∧
      cfg.WindowsSeparated N ∧
      cfg.activeScaleUpper N < (N : ℝ) ^ (1 / 2 : ℝ) ∧
      4 * (Real.log (N : ℝ)) ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ αR) ∧
      (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀R + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζR) ∧
      1 + Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ₁ ∧
      C_MM * (4 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1 ∧
      C_GM * (9 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1 := by
    have h1 := Filter.eventually_ge_atTop N_J
    have h2 := Filter.eventually_ge_atTop (3 : ℕ)
    have h3 := hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    have h4 := eventually_V_active_ge hQRH cfg
    have h5 := WindowConfig.eventually_windowsSeparated cfg
    have h6 := WindowConfig.eventually_activeScaleUpper_lt_rpow cfg pos_half
    have h7 : ∀ᶠ N : ℕ in atTop,
        4 * (Real.log (N : ℝ)) ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ αR) := by
      filter_upwards [eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one hα_pos (3 * A₀R) 17,
        hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N h hL
      rw [neg_mul, one_mul, Real.exp_neg] at h
      have hle : 17 * (Real.log (N : ℝ)) ^ (3 * A₀R) ≤ Real.exp ((Real.log (N : ℝ)) ^ αR) := by
        simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos _)).mp h
      have hpos : 0 < (Real.log (N : ℝ)) ^ (3 * A₀R) := Real.rpow_pos_of_pos (by linarith) _
      linarith
    have h8 : ∀ᶠ N : ℕ in atTop,
        (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀R + 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ ζR) := by
      filter_upwards [eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one hζ_pos A₀R (2 * (q₁ : ℝ)),
        hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ))] with N h hL
      rw [neg_mul, one_mul, Real.exp_neg] at h
      have hle : 2 * (q₁ : ℝ) * (Real.log (N : ℝ)) ^ A₀R ≤ Real.exp ((Real.log (N : ℝ)) ^ ζR) := by
        simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos _)).mp h
      have hLA1 : 1 ≤ (Real.log (N : ℝ)) ^ A₀R := Real.one_le_rpow (by linarith) hA₀_pos.le
      have hq1 : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
      nlinarith
    have h9 : ∀ᶠ N : ℕ in atTop, 1 + Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 + Real.log 4)),
        Filter.eventually_ge_atTop (1 : ℕ)] with N hL hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [Real.log_mul (ne_zero_ofNat 4) hN_pos.ne']; linarith
    have h10 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) ^ δ₁ :=
      ((tendsto_rpow_atTop hδ₁_pos).comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop (2 : ℝ))
    have h11 : ∀ᶠ N : ℕ in atTop,
        C_MM * (4 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1 := by
      have ht : Tendsto (fun N : ℕ =>
          C_MM * (4 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (-(2 * (M_M : ℝ) - A₀R - 2))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (M_M : ℝ) - A₀R - 2)).comp hlog_top).const_mul
            (C_MM * (4 : ℝ) ^ M_M)
      filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with N hN
      have heq : A₀R + 2 - 2 * (M_M : ℝ) = -(2 * (M_M : ℝ) - A₀R - 2) := by ring
      rw [heq]; exact hN.le
    have h12 : ∀ᶠ N : ℕ in atTop,
        C_GM * (9 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (A₀R + 2 - 2 * (M_M : ℝ)) ≤ 1 := by
      have ht : Tendsto (fun N : ℕ =>
          C_GM * (9 : ℝ) ^ M_M * (Real.log (N : ℝ)) ^ (-(2 * (M_M : ℝ) - A₀R - 2))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (M_M : ℝ) - A₀R - 2)).comp hlog_top).const_mul
            (C_GM * (9 : ℝ) ^ M_M)
      filter_upwards [ht.eventually (Iio_mem_nhds zero_lt_one)] with N hN
      have heq : A₀R + 2 - 2 * (M_M : ℝ) = -(2 * (M_M : ℝ) - A₀R - 2) := by ring
      rw [heq]; exact hN.le
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] with
      N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact Filter.eventually_atTop.mp hev_N

/-- Abstract triangle-inequality + arc-count bound for summing `S_arc q j ω` over all major arcs. -/
private lemma norm_sum_arcs_integral_le {L A₀R Y B_arc : ℝ}
    (hL_pos : 0 < L) (hY_pos : 0 < Y) (hB_nn : 0 ≤ B_arc)
    (S_arc : ℕ → ℕ → ℝ → ℂ)
    (hS : ∀ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
      ∀ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
      ∀ ω ∈ Set.Icc (-2 * L ^ A₀R) (2 * L ^ A₀R), ‖S_arc q j ω‖ ≤ B_arc) :
    ‖∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
      ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
        (1 / (Y : ℂ)) * ∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R), S_arc q j ω‖ ≤
      (L ^ A₀R) ^ 2 * ((4 * L ^ A₀R / Y) * B_arc) := by
  have hsum_q : ∀ n : ℕ, ∑ q ∈ Finset.Icc 1 n, q ≤ n ^ 2 := by
    intro n; induction n with
    | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact Nat.zero_le _
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]; nlinarith
  have hLA_pos : 0 < L ^ A₀R := Real.rpow_pos_of_pos hL_pos A₀R
  have hLA_neg_le : -2 * L ^ A₀R ≤ 2 * L ^ A₀R := by linarith
  have harc_each : ∀ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
      ∀ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
        ‖(1 / (Y : ℂ)) * ∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R), S_arc q j ω‖ ≤
          (4 * L ^ A₀R / Y) * B_arc := by
    intro q hq j hj
    rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY_pos]
    have hint_le : ‖∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R), S_arc q j ω‖ ≤ B_arc * (4 * L ^ A₀R) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B_arc)
        (f := S_arc q j) (a := -2 * L ^ A₀R) (b := 2 * L ^ A₀R) (fun ω hω => by
          rw [Set.uIoc_of_le hLA_neg_le] at hω
          exact hS q hq j hj ω ⟨hω.1.le, hω.2⟩)
      have habs : |2 * L ^ A₀R - (-2 * L ^ A₀R)| = 4 * L ^ A₀R := by
        rw [show 2 * L ^ A₀R - (-2 * L ^ A₀R) = 4 * L ^ A₀R by ring, abs_of_pos (by linarith)]
      rwa [habs] at h
    calc Y⁻¹ * ‖∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R), S_arc q j ω‖
        ≤ Y⁻¹ * (B_arc * (4 * L ^ A₀R)) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hY_pos.le)
      _ = (4 * L ^ A₀R / Y) * B_arc := by ring
  have hcount_le :
      (∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
        (((Finset.range q).filter (fun j => Nat.Coprime j q)).card : ℝ)) ≤ (L ^ A₀R) ^ 2 := by
    have hnat : ∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
        ((Finset.range q).filter (fun j => Nat.Coprime j q)).card ≤ ⌊L ^ A₀R⌋₊ ^ 2 := by
      calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊, q :=
            Finset.sum_le_sum fun q _ => (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range q)
        _ ≤ ⌊L ^ A₀R⌋₊ ^ 2 := hsum_q _
    calc (∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
            (((Finset.range q).filter (fun j => Nat.Coprime j q)).card : ℝ))
        ≤ ((⌊L ^ A₀R⌋₊ : ℝ) ^ 2) := by exact_mod_cast hnat
      _ ≤ (L ^ A₀R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hLA_pos.le) 2
  calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
            ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
              ‖(1 / (Y : ℂ)) * ∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R), S_arc q j ω‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
          ∑ _j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
            ((4 * L ^ A₀R / Y) * B_arc) :=
        Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj => harc_each q hq j hj
    _ = (∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
          (((Finset.range q).filter (fun j => Nat.Coprime j q)).card : ℝ)) *
          ((4 * L ^ A₀R / Y) * B_arc) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L ^ A₀R) ^ 2 * ((4 * L ^ A₀R / Y) * B_arc) :=
        mul_le_mul_of_nonneg_right hcount_le (mul_nonneg (div_nonneg (by linarith) hY_pos.le) hB_nn)

/-- **Proposition 4.1 (Generalized Major-Arc Bound under `QRH σ₀`)**
(`final-paper.md` §4 & `rev1` §§5.2–5.5):
Under `QRH σ₀`, uniformly over fine boxes `(M, M'] × (N₀, N₀']`, dyadic scales `Y`,
Dirichlet twists `ξ (mod q₁)`, Mellin twists `m^{-i v}, r^{-i v}` (`|v| ≤ (log N)^10`),
and sequences `β₁, β₂` with `‖β_i n‖ ≤ (log N)^{C_β}`, for every `A > 0`:
`‖Q_Y_maj ...‖ ≤ C * N * Y * (log N)^{-A}`. -/
theorem major_arc_proposition_4_1 {σ₀ : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k)
    (hcfg_α : (p.α : ℝ) ≤ cfg.α ⟨0, by have := p.hk; omega⟩)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁)
    {C_β δ₁ C_ψ A : ℝ}
    (hC_β : 0 ≤ C_β) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 4) (hA_pos : 0 < A)
    {ψ₁ η_bump : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁)
    (hψ_supp : Function.support ψ₁ ⊆ Set.Icc (-C_ψ) C_ψ)
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η_bump)
    (hη_supp : Function.support η_bump ⊆ Set.Icc (1 : ℝ) 4) :
    ∃ (C : ℝ) (N_thr : ℕ), 0 < C ∧
      ∀ (N : ℕ), N_thr ≤ N →
        ∀ (M M' N₀ N₀' : ℕ),
          (N : ℝ) ^ δ₁ ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
          (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ) → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ →
          M * N₀ ≤ N →
        ∀ (Y : ℝ),
          (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, by have := p.hk; omega⟩) ≤ Y →
          Y ≤ cfg.activeScaleUpper N →
        ∀ (ξ : DirichletCharacter ℂ q₁) (v : ℝ),
          |v| ≤ (Real.log (N : ℝ)) ^ 10 →
        ∀ (β₁ β₂ : ℕ → ℂ),
          (∀ n, ‖β₁ n‖ ≤ (Real.log (N : ℝ)) ^ C_β) →
          (∀ n, ‖β₂ n‖ ≤ (Real.log (N : ℝ)) ^ C_β) →
          ‖Q_Y_maj cfg N ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊ M M' N₀ N₀' q₁
            (Real.log (N : ℝ)) (p.A₀ : ℝ) Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂‖ ≤
            C * (N : ℝ) * Y * (Real.log (N : ℝ)) ^ (-A) := by
  have hk0 : 0 < p.k := by have := p.hk; omega
  have : NeZero q₁ := ⟨by omega⟩
  have hα_pos : (0 : ℝ) < (p.α : ℝ) := by exact_mod_cast p.hα_pos
  have hα_lt : (p.α : ℝ) < 1 := by
    have : p.α < 1 := lt_trans (lt_of_le_of_lt p.hα_le_β p.hβ_lt_half) (by linarith)
    exact_mod_cast this
  have hζ_pos : (0 : ℝ) < (p.ζ : ℝ) := by
    have : 0 < p.ζ := lt_trans (lt_of_lt_of_le p.hα_pos p.hα_le_β) p.hβ_lt_ζ
    exact_mod_cast this
  have hζ_lt : (p.ζ : ℝ) < 1 := by exact_mod_cast p.hζ_lt_one
  have hA₀_pos : (0 : ℝ) < (p.A₀ : ℝ) := by exact_mod_cast p.A₀_pos
  have hA₀_gt2 : (2 : ℝ) < (p.A₀ : ℝ) := by
    have h1 : (2 : ℚ) < p.A₀ := by linarith [p.hA₀_gt, p.E₁_pos, p.β_pos]
    exact_mod_cast h1
  set αR : ℝ := (p.α : ℝ)
  set ζR : ℝ := (p.ζ : ℝ)
  set A₀R : ℝ := (p.A₀ : ℝ)
  -- Choose truncation orders `M_F`, `M_M` and `J`-integral exponent `H`.
  set M_F : ℕ := ⌈A + 3 * A₀R + 2 * C_β + 6⌉₊ + 2
  set M_M : ℕ := ⌈(A + 4 * A₀R + 2 * C_β + 10) / 2⌉₊ + 2
  set H : ℝ := A + 10 * A₀R + 10
  have hMF2 : 2 ≤ M_F := by omega
  have hMM2 : 2 ≤ M_M := by omega
  have hH_pos : 0 < H := by dsimp only [H]; linarith
  -- Gather analytic bounds: Fourier truncation, two Mellin truncations, sup bound on `η_bump`, `J`-bound.
  obtain ⟨hψF_cont, hψF_int, C_F, hCF_nn, hψ_approx⟩ :=
    smooth_fourier_inversion_truncated hψ_smooth hψ_supp hMF2
  obtain ⟨C_M0, C_MM, hCM0_nn, hCMM_nn, hM_mell⟩ :=
    smooth_exp_mellin_truncated (a₀ := 1 / 4) (b₀ := 64) (ρ_lo := 1) (ρ_hi := 1)
      pos_quarter quarter_lt_64R zero_lt_one le_rfl
      smoothBumpHalf32_contDiff smoothBumpHalf32_support_subset hMM2
  obtain ⟨C_G0, C_GM, hCG0_nn, hCGM_nn, hG_mell⟩ :=
    smooth_exp_mellin_truncated (a₀ := 1) (b₀ := 4) (ρ_lo := 1 / 2) (ρ_hi := 4)
      zero_lt_one one_lt_fourR pos_half half_le_fourR
      hη_smooth hη_supp hMM2
  obtain ⟨B_η, hBη_nn, hBη⟩ := exists_abs_le_of_compact_support hη_smooth.continuous hη_supp
  obtain ⟨N_J, hNJ3, hJ_thm⟩ :=
    major_arc_J_bound hQRH hα_pos hα_lt hζ_pos hζ_lt hδ₁_pos hδ₁_le hA₀_pos hC_β hH_pos q₁ hq₁
  set C_L1 : ℝ := ∫ u_f : ℝ, ‖𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) u_f‖
  have hC_L1_nn : 0 ≤ C_L1 := integral_nonneg fun _ => norm_nonneg _
  have hexp_neg : A₀R + 2 - 2 * (M_M : ℝ) < 0 := by
    have hceil : (A + 4 * A₀R + 2 * C_β + 10) / 2 ≤ (⌈(A + 4 * A₀R + 2 * C_β + 10) / 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hMM_ge : (A + 4 * A₀R + 2 * C_β + 10) / 2 + 2 ≤ (M_M : ℝ) := by
      dsimp only [M_M]; push_cast; linarith
    linarith
  obtain ⟨N_thr, hN_thr⟩ :=
    major_arc_prop41_thresholds hQRH cfg N_J q₁ M_M hq₁ hα_pos hζ_pos hA₀_pos hδ₁_pos hexp_neg
      (C_MM := C_MM) (C_GM := C_GM)
  -- Choose the uniform constant `C > 0`.
  set C_V : ℝ := (2 / cfg.windowConstant) ^ 2
  set C_t1 : ℝ := 4 * (320 * B_η ^ 2 * C_F * 8)
  set C_t2 : ℝ := 4 * (C_L1 * 4 * (10240 * (B_η + 1) ^ 2 * (C_MM * (4 : ℝ) ^ M_M + C_GM * (9 : ℝ) ^ M_M) * 8))
  set C_t3 : ℝ := 4 * (C_L1 * 4 * ((C_M0 * C_G0 / (2 * Real.pi) ^ 2) ^ 2 * 16 * 8))
  have hCt1_nn0 : 0 ≤ C_t1 := mul_nonneg (nn_ofNat 4) (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 320) (sq_nonneg _)) hCF_nn) (nn_ofNat 8))
  have hCt2_nn0 : 0 ≤ C_t2 := mul_nonneg (nn_ofNat 4) (mul_nonneg (mul_nonneg hC_L1_nn (nn_ofNat 4))
    (mul_nonneg (mul_nonneg (mul_nonneg (nn_ofNat 10240) (sq_nonneg _))
      (add_nonneg (mul_nonneg hCMM_nn (pow_nonneg (nn_ofNat 4) _)) (mul_nonneg hCGM_nn (pow_nonneg (nn_ofNat 9) _)))) (nn_ofNat 8)))
  have hCt3_nn0 : 0 ≤ C_t3 := mul_nonneg (nn_ofNat 4) (mul_nonneg (mul_nonneg hC_L1_nn (nn_ofNat 4))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (nn_ofNat 16)) (nn_ofNat 8)))
  refine ⟨C_V * (C_t1 + C_t2 + C_t3) + 1, N_thr,
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg hCt1_nn0 hCt2_nn0) hCt3_nn0)) zero_lt_one,
    fun N hN M M' N₀ N₀' hM_lo hMM' hM'2M
    hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le Y hY_lo _hY_hi ξ v hv β₁ β₂ hβ₁ hβ₂ => ?_⟩
  obtain ⟨hNJ, hN3, hL2, hV_ge, hsep, hSA_lt, h4L3_lt, hq1_le_expζ, hlog4N, hNδ_ge2,
    hE1_le1, hE2_le1⟩ := hN_thr N hN
  have : NeZero N := ⟨by omega⟩
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := ⌊Real.exp (L ^ ζR)⌋₊
  have hL_pos : 0 < L := lt_of_lt_of_le (pos_ofNat 2) hL2
  have hL1 : 1 ≤ L := le_trans one_le_two hL2
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans one_le_two (hNδ_ge2.trans hM_lo)
    exact_mod_cast this
  have hN₀1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := le_trans one_le_two (hNδ_ge2.trans hN₀_lo)
    exact_mod_cast this
  have hlam0_ge : L ^ αR ≤ cfg.lam N ⟨0, hk0⟩ := by
    have h1 := cfg.lam_ge_log_rpow hL1 ⟨0, hk0⟩
    have h2 : L ^ αR ≤ L ^ (cfg.α ⟨0, hk0⟩) := Real.rpow_le_rpow_of_exponent_le hL1 hcfg_α
    exact h2.trans h1
  have hY_pos : 0 < Y := lt_of_lt_of_le (mul_pos pos_quarter (Real.exp_pos _)) hY_lo
  have hsep_arc : 4 * L ^ (3 * A₀R) < Y := by
    calc 4 * L ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp (L ^ αR) := h4L3_lt
      _ ≤ (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, hk0⟩) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam0_ge) nn_quarter
      _ ≤ Y := hY_lo
  have hwin_le : ∀ r ∈ cfg.primeWindow N ⟨0, hk0⟩, r ≤ N := by
    intro r hr
    have hrm := (WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk0⟩).mp hr
    have hr_le_SA : (r : ℝ) ≤ cfg.activeScaleUpper N := by
      unfold WindowConfig.activeScaleUpper
      have hprod_ge1 :
          (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase (⟨0, hk0⟩ : Fin p.k), Real.exp (cfg.c i * cfg.lam N i) := by
        rw [← Real.exp_sum]
        exact Real.one_le_exp (Finset.sum_nonneg fun i _ =>
          mul_nonneg (zero_le_one.trans (cfg.hc i).le) (hsep.1 i).le)
      calc (r : ℝ) ≤ Real.exp (cfg.c ⟨0, hk0⟩ * cfg.lam N ⟨0, hk0⟩) := hrm.2.2.1
        _ ≤ ∏ i : Fin p.k, Real.exp (cfg.c i * cfg.lam N i) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hk0⟩ : Fin p.k))]
            exact le_mul_of_one_le_right (Real.exp_pos _).le hprod_ge1
    have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) half_le_oneR
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast (hr_le_SA.trans (hSA_lt.le.trans hNhalf))
  -- Step 1: Bound front factor `‖(V_active cfg N : ℂ)⁻¹ ^ 2‖ ≤ C_V`.
  unfold Q_Y_maj
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hV_pos : 0 < V_active cfg N := lt_of_lt_of_le (half_pos cfg.windowConstant_pos) hV_ge
  have hV_inv : (|V_active cfg N|)⁻¹ ^ 2 ≤ C_V := by
    rw [abs_of_pos hV_pos]
    have h1 : (V_active cfg N)⁻¹ ≤ 2 / cfg.windowConstant := by
      rw [inv_le_comm₀ hV_pos (div_pos two_pos cfg.windowConstant_pos), inv_div]
      exact hV_ge
    exact pow_le_pow_left₀ (inv_nonneg.mpr hV_pos.le) h1 2
  -- Step 2: Expand `H_maj` using `H_maj_eq_sum_arc_integral`, pull sums inside `∑ q, ∑ j, (1 / Y) * ∫ ω`.
  set A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
  set MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
  set NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
  -- Exact arc decomposition of the 6-fold sum.
  let C₆ := majCoeff η_bump Y z ξ v β₁ β₂
  let S_arc : ℕ → ℕ → ℝ → ℂ := fun q j ω =>
    ∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
      majArcTerm N q (j : ℤ) Y ω ψ₁ C₆ a b m r n s
  have hQ_expand :
      (∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
        if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
          C₆ a b m r n s * H_maj L A₀R Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
        else 0) =
      ∑ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
        ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
          (1 / (Y : ℂ)) * ∫ ω in (-2 * L ^ A₀R)..(2 * L ^ A₀R), S_arc q j ω :=
    Q_Y_maj_inner_eq_sum_arcs hL1 hA₀_pos.le hY_pos hsep_arc ψ₁ C₆
  -- Step 3: Uniform bound on `‖S_arc q j ω‖` for every `q ∈ [1, L^{A₀}]`, `j`, `|ω| ≤ 2 L^{A₀}`.
  have hMF_ge : A + 3 * A₀R + 2 * C_β + 7 ≤ ((M_F - 1 : ℕ) : ℝ) := by
    have hceil : A + 3 * A₀R + 2 * C_β + 6 ≤ (⌈A + 3 * A₀R + 2 * C_β + 6⌉₊ : ℝ) := Nat.le_ceil _
    have hMF1 : ((M_F - 1 : ℕ) : ℝ) = (⌈A + 3 * A₀R + 2 * C_β + 6⌉₊ : ℝ) + 1 := by
      dsimp only [M_F]; push_cast; ring
    linarith
  have hMM_ge : (A + 4 * A₀R + 2 * C_β + 10) / 2 + 2 ≤ (M_M : ℝ) := by
    have hceil : (A + 4 * A₀R + 2 * C_β + 10) / 2 ≤ (⌈(A + 4 * A₀R + 2 * C_β + 10) / 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    dsimp only [M_M]; push_cast; linarith
  have hS_arc_bdd : ∀ q ∈ Finset.Icc 1 ⌊L ^ A₀R⌋₊,
      ∀ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
      ∀ ω ∈ Set.Icc (-2 * L ^ A₀R) (2 * L ^ A₀R),
        ‖S_arc q j ω‖ ≤
          (1 / 4 : ℝ) * (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R) := by
    intro q hq j _ ω hω
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_le : (q : ℝ) ≤ L ^ A₀R :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (Nat.floor_le (Real.rpow_nonneg hL_pos.le _))
    exact major_arc_prop41_single_arc_bound (hk0 := hk0) (cfg := cfg) (q := q) (j := j)
      (M_F := M_F) (M_M := M_M) (αR := αR) (ζR := ζR) (A₀R := A₀R) (δ₁ := δ₁) (C_β := C_β) (A := A) (H := H)
      hN3 hL2 hA₀_pos hA₀_gt2 rfl hMF_ge hMM2 hMM_ge hsep hwin_le hlam0_ge h4L3_lt
      hq1_le_expζ hlog4N hE1_le1 hE2_le1 hM1 hM_lo hMM' hM'2M hN₀1 hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le
      hY_pos hv hCF_nn hCM0_nn hCMM_nn hCG0_nn hCGM_nn hBη_nn hq1 hq_le hω
      hψF_cont hψF_int (hψ_approx L hL_pos) hη_supp hBη hM_mell hG_mell ξ β₁ β₂ hβ₁ hβ₂
      (hJ_thm N hNJ)
  -- Step 4: Sum `hS_arc_bdd` over all arcs `(q, j)` and integrate over `ω ∈ [-2 L^{A₀}, 2 L^{A₀}]`!
  have hinner_tot :
      ‖∑ a ∈ A_Y, ∑ b ∈ A_Y, ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
        if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
          C₆ a b m r n s * H_maj L A₀R Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
        else 0‖ ≤
      (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y * L ^ (-A) := by
    rw [hQ_expand]
    set B_arc : ℝ := (1 / 4 : ℝ) * (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R)
    have hB_arc_nn : 0 ≤ B_arc :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg nn_quarter (add_nonneg (add_nonneg hCt1_nn0 hCt2_nn0) hCt3_nn0))
        (Nat.cast_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg hL_pos.le _)
    have hpow3 : (L ^ A₀R) ^ 2 * L ^ A₀R * L ^ (-A - 3 * A₀R) = L ^ (-A) := by
      have h2 : (L ^ A₀R) ^ (2 : ℕ) = L ^ (2 * A₀R) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
      rw [h2, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
    calc _ ≤ (L ^ A₀R) ^ 2 * ((4 * L ^ A₀R / Y) * B_arc) :=
          norm_sum_arcs_integral_le hL_pos hY_pos hB_arc_nn S_arc hS_arc_bdd
      _ = (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y * ((L ^ A₀R) ^ 2 * L ^ A₀R * L ^ (-A - 3 * A₀R)) := by
          dsimp only [B_arc]
          rw [show (L ^ A₀R) ^ 2 * (4 * L ^ A₀R / Y *
              ((1 / 4 : ℝ) * (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y ^ 2 * L ^ (-A - 3 * A₀R))) =
            (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y * ((L ^ A₀R) ^ 2 * L ^ A₀R * L ^ (-A - 3 * A₀R)) * (Y / Y) by ring,
            div_self hY_pos.ne', mul_one]
      _ = (C_t1 + C_t2 + C_t3) * (N : ℝ) * Y * L ^ (-A) := by rw [hpow3]
  calc (|V_active cfg N|)⁻¹ ^ 2 * _
      ≤ C_V * ((C_t1 + C_t2 + C_t3) * (N : ℝ) * Y * L ^ (-A)) :=
        mul_le_mul hV_inv hinner_tot (norm_nonneg _) (sq_nonneg _)
    _ ≤ (C_V * (C_t1 + C_t2 + C_t3) + 1) * (N : ℝ) * Y * L ^ (-A) := by
        have hnn : 0 ≤ (N : ℝ) * Y * L ^ (-A) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hY_pos.le) (Real.rpow_nonneg hL_pos.le _)
        nlinarith

/-- Shared-prime difference bound `‖Q_Y_maj - Q_Y_maj_coprime‖ ≤ N * Y * L^{-A}` for Proposition 4.1. -/
private lemma major_arc_prop41_coprime_diff_le
    {k : ℕ} {hk0 : 0 < k} {cfg : WindowConfig k}
    {N z M M' N₀ N₀' q₁ : ℕ}
    {αR A₀R C_β A Y L B_ψ B_η v : ℝ}
    (hN3 : 3 ≤ N) (hL2 : 2 ≤ L) (hA₀_pos : 0 < A₀R)
    (hV_ge : cfg.windowConstant / 2 ≤ V_active cfg N)
    (hsep : cfg.WindowsSeparated N)
    (hM1 : 1 ≤ M) (hM'2M : M' ≤ 2 * M) (hN₀1 : 1 ≤ N₀) (hN₀'2N₀ : N₀' ≤ 2 * N₀)
    (hMN_le : M * N₀ ≤ N)
    (hY_pos : 0 < Y) (hlam0_ge : L ^ αR ≤ cfg.lam N ⟨0, hk0⟩)
    (hsep_arc : 4 * L ^ (3 * A₀R) < Y)
    (hlog4N : 1 + Real.log (4 * (N : ℝ)) ≤ 2 * L)
    (hBψ_nn : 0 ≤ B_ψ) (hBη_nn : 0 ≤ B_η)
    {ψ₁ η_bump : ℝ → ℝ}
    (hBψ : ∀ x, |ψ₁ x| ≤ B_ψ) (hBη : ∀ x, |η_bump x| ≤ B_η)
    (ξ : DirichletCharacter ℂ q₁) (β₁ β₂ : ℕ → ℂ)
    (hβ₁ : ∀ n, ‖β₁ n‖ ≤ L ^ C_β) (hβ₂ : ∀ n, ‖β₂ n‖ ≤ L ^ C_β)
    (hCerr_le : ((2 / cfg.windowConstant) ^ 2 * (32 * 4 * B_ψ * B_η ^ 2 * 20 * 8)) *
        L ^ (A + 3 * A₀R + 2 * C_β + 3) * Real.exp (-1 * L ^ αR) ≤ 1) :
    ‖Q_Y_maj cfg N z M M' N₀ N₀' q₁ L A₀R Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂ -
     Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀R Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂‖ ≤
      (N : ℝ) * Y * L ^ (-A) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (pos_ofNat 2) hL2
  have hL1 : 1 ≤ L := le_trans one_le_two hL2
  set C_V : ℝ := (2 / cfg.windowConstant) ^ 2
  set C_err : ℝ := C_V * (32 * 4 * B_ψ * B_η ^ 2 * 20 * 8)
  set A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
  set MF := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N)
  set NF := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N)
  let T₆ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a b m r n s =>
    if (N : ℤ) ∣ ((b : ℤ) * m * n - (a : ℤ) * r * s) then
      majCoeff η_bump Y z ξ v β₁ β₂ a b m r n s *
      H_maj L A₀R Y ψ₁ (((b : ℤ) * m * n - (a : ℤ) * r * s) / (N : ℤ)) a b
    else 0
  have hH_norm : ∀ (t_tilde a b : ℤ), ‖H_maj L A₀R Y ψ₁ t_tilde a b‖ ≤ B_ψ * (4 * L ^ (3 * A₀R) / Y) := by
    intro t_tilde a b
    unfold H_maj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hvol := volume_majorArcs_le hL1 hA₀_pos.le hY_pos hsep_arc
    have hlt_top : volume (majorArcs L A₀R Y) < ⊤ := lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
    have hint_le : ‖∫ θ in majorArcs L A₀R Y,
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)))‖ ≤
        1 * volume.real (majorArcs L A₀R Y) := by
      refine norm_setIntegral_le_of_norm_le_const hlt_top fun θ _ => ?_
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) =
          (((2 * Real.pi * θ * ((t_tilde : ℝ) - (b : ℝ) + (a : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hvol_real : volume.real (majorArcs L A₀R Y) ≤ 4 * L ^ (3 * A₀R) / Y := by
      rw [Measure.real_def]
      calc (volume (majorArcs L A₀R Y)).toReal
          ≤ (ENNReal.ofReal (4 * L ^ (3 * A₀R) / Y)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
        _ = 4 * L ^ (3 * A₀R) / Y :=
            ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (nn_ofNat 4) (Real.rpow_nonneg hL_pos.le _)) hY_pos.le)
    rw [one_mul] at hint_le
    exact mul_le_mul (hBψ _) (hint_le.trans hvol_real) (norm_nonneg _) hBψ_nn
  have hdiff_eq :
      Q_Y_maj cfg N z M M' N₀ N₀' q₁ L A₀R Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂ -
      Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀R Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂ =
      ((V_active cfg N : ℂ)⁻¹ ^ 2) *
        ∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
          ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, T₆ ab.1 ab.2 m r n s := by
    unfold Q_Y_maj Q_Y_maj_coprime
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib, Finset.sum_filter (s := A_Y ×ˢ A_Y), Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit := Finset.sum_filter_add_sum_filter_not A_Y (fun b => Nat.Coprime a b)
      (fun b => ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, T₆ a b m r n s)
    rw [← Finset.sum_filter]
    exact sub_eq_of_eq_add' hsplit.symm
  rw [hdiff_eq, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hV_pos : 0 < V_active cfg N := lt_of_lt_of_le (half_pos cfg.windowConstant_pos) hV_ge
  have hV_inv : (|V_active cfg N|)⁻¹ ^ 2 ≤ C_V := by
    rw [abs_of_pos hV_pos]
    have h1 : (V_active cfg N)⁻¹ ≤ 2 / cfg.windowConstant := by
      rw [inv_le_comm₀ hV_pos (div_pos two_pos cfg.windowConstant_pos), inv_div]
      exact hV_ge
    exact pow_le_pow_left₀ (inv_nonneg.mpr hV_pos.le) h1 2
  have hpairs := (shared_prime_pairs_card_le_windows hk0 cfg hsep hY_pos).2
  have hpairs_le : ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ)) ≤
      32 * Y ^ 2 * Real.exp (-1 * L ^ αR) := by
    refine hpairs.trans ?_
    rw [neg_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlam0_ge))
      (mul_nonneg (nn_ofNat 32) (sq_nonneg Y))
  have hlog4N_nn : 0 ≤ 1 + Real.log (4 * (N : ℝ)) := by
    have h4N1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    exact add_nonneg zero_le_one (Real.log_nonneg h4N1)
  have hC_fac_nn : 0 ≤ B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hBψ_nn (div_nonneg (mul_nonneg (nn_ofNat 4) (Real.rpow_nonneg hL_pos.le _)) hY_pos.le))
  have hsum_noncop :
      ‖∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
        ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF, T₆ ab.1 ab.2 m r n s‖ ≤
      (32 * Y ^ 2 * Real.exp (-1 * L ^ αR)) *
        ((B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
          (20 * (N : ℝ) * (2 * L) ^ 3)) := by
    calc _ ≤ ∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
              ((B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
                (20 * (N : ℝ) * (2 * L) ^ 3)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab hab => ?_)
          have ⟨ha_mem, hb_mem⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
          have haN := WindowConfig.activeProduct_coprime_N (Finset.mem_filter.mp ha_mem).1
          have hbN := WindowConfig.activeProduct_coprime_N (Finset.mem_filter.mp hb_mem).1
          have hfiber := bounded_fiber_bilinear_count_coprime hM1 hM'2M hN₀1 hN₀'2N₀ hMN_le haN hbN
          calc _ ≤ ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                    (B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
                      (if (N : ℤ) ∣ ((ab.2 : ℤ) * m * n - (ab.1 : ℤ) * r * s) then (1 : ℝ) else 0) := by
                refine (norm_sum4_le _ _ _ _ _).trans (Finset.sum_le_sum fun m hm =>
                  Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun n _ =>
                    Finset.sum_le_sum fun s _ => ?_)
                dsimp only [T₆, majCoeff]
                split_ifs with hdvd
                · rw [mul_one, norm_mul]
                  have hc := norm_majCoeff_le (z := z) (m := m) (r := r)
                    (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; omega)
                    (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega)
                    hBη_nn (Real.rpow_nonneg hL_pos.le C_β)
                    (hBη ((ab.1 : ℝ) / Y)) (hBη ((ab.2 : ℝ) / Y)) ξ v (hβ₁ n) (hβ₂ s)
                  exact mul_le_mul hc (hH_norm _ ab.1 ab.2) (norm_nonneg _)
                    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                · rw [norm_zero, mul_zero]
            _ = (B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
                  ∑ m ∈ MF, ∑ r ∈ MF, ∑ n ∈ NF, ∑ s ∈ NF,
                    (if (N : ℤ) ∣ ((ab.2 : ℤ) * m * n - (ab.1 : ℤ) * r * s) then (1 : ℝ) else 0) :=
                sum4_const_mul MF MF NF NF _ _
            _ ≤ (B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
                  (20 * (N : ℝ) * (1 + Real.log (4 * (N : ℝ))) ^ 3) :=
                mul_le_mul_of_nonneg_left hfiber hC_fac_nn
            _ ≤ (B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
                  (20 * (N : ℝ) * (2 * L) ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4N_nn hlog4N 3)
                    (mul_nonneg (nn_ofNat 20) (Nat.cast_nonneg N)))
                  hC_fac_nn
      _ = ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ)) *
            ((B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
              (20 * (N : ℝ) * (2 * L) ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (32 * Y ^ 2 * Real.exp (-1 * L ^ αR)) *
            ((B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
              (20 * (N : ℝ) * (2 * L) ^ 3)) :=
          mul_le_mul_of_nonneg_right hpairs_le
            (mul_nonneg hC_fac_nn
              (mul_nonneg (mul_nonneg (nn_ofNat 20) (Nat.cast_nonneg N))
                (pow_nonneg (mul_nonneg (nn_ofNat 2) hL_pos.le) 3)))
  have hpow_comb : (L ^ C_β) ^ 2 * L ^ (3 * A₀R) * (2 * L) ^ 3 =
      8 * L ^ (A + 3 * A₀R + 2 * C_β + 3) * L ^ (-A) := by
    have h1 : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; push_cast; ring
    have h3 : (2 * L) ^ 3 = 8 * L ^ (3 : ℝ) := by
      rw [mul_pow, two_pow_threeR, rpow_threeR L]
    rw [h1, h3]
    calc L ^ (2 * C_β) * L ^ (3 * A₀R) * (8 * L ^ (3 : ℝ))
        = 8 * (L ^ (2 * C_β) * L ^ (3 * A₀R) * L ^ (3 : ℝ)) := by ring
      _ = 8 * L ^ ((A + 3 * A₀R + 2 * C_β + 3) + (-A)) := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 2; ring
      _ = 8 * L ^ (A + 3 * A₀R + 2 * C_β + 3) * L ^ (-A) := by
          rw [Real.rpow_add hL_pos]; ring
  calc (|V_active cfg N|)⁻¹ ^ 2 * _
      ≤ C_V * ((32 * Y ^ 2 * Real.exp (-1 * L ^ αR)) *
          ((B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
            (20 * (N : ℝ) * (2 * L) ^ 3))) :=
        mul_le_mul hV_inv hsum_noncop (norm_nonneg _) (sq_nonneg _)
    _ = C_V * (32 * 4 * B_ψ * B_η ^ 2 * 20) * (N : ℝ) * Y * Real.exp (-1 * L ^ αR) *
          ((L ^ C_β) ^ 2 * L ^ (3 * A₀R) * (2 * L) ^ 3) := by
        rw [show C_V * ((32 * Y ^ 2 * Real.exp (-1 * L ^ αR)) *
            ((B_η ^ 2 * (L ^ C_β) ^ 2 * (B_ψ * (4 * L ^ (3 * A₀R) / Y))) *
              (20 * (N : ℝ) * (2 * L) ^ 3))) =
          C_V * (32 * 4 * B_ψ * B_η ^ 2 * 20) * (N : ℝ) * Y * Real.exp (-1 * L ^ αR) *
            ((L ^ C_β) ^ 2 * L ^ (3 * A₀R) * (2 * L) ^ 3) * (Y / Y) by ring,
          div_self hY_pos.ne', mul_one]
    _ = (C_err * L ^ (A + 3 * A₀R + 2 * C_β + 3) * Real.exp (-1 * L ^ αR)) *
          ((N : ℝ) * Y * L ^ (-A)) := by
        rw [hpow_comb]; dsimp only [C_err]; ring
    _ ≤ 1 * ((N : ℝ) * Y * L ^ (-A)) :=
        mul_le_mul_of_nonneg_right hCerr_le
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hY_pos.le) (Real.rpow_nonneg hL_pos.le _))
    _ = (N : ℝ) * Y * L ^ (-A) := one_mul _

/-- **Proposition 4.1 (Coprime `(a, b) = 1` Variant under `QRH σ₀`)**:
Same bound as `major_arc_proposition_4_1` with the `(a, b) = 1` restriction (`Q_Y_maj_coprime`),
obtained by bounding the shared-prime pairs via `shared_prime_pairs_card_le_windows`,
`volume_majorArcs_le`, and `bounded_fiber_bilinear_count`. -/
theorem major_arc_proposition_4_1_coprime {σ₀ : ℝ} (hQRH : QRH σ₀)
    (p : ParamSet) (cfg : WindowConfig p.k)
    (hcfg_α : (p.α : ℝ) ≤ cfg.α ⟨0, by have := p.hk; omega⟩)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁)
    {C_β δ₁ C_ψ A : ℝ}
    (hC_β : 0 ≤ C_β) (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 4) (hA_pos : 0 < A)
    {ψ₁ η_bump : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ₁)
    (hψ_supp : Function.support ψ₁ ⊆ Set.Icc (-C_ψ) C_ψ)
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η_bump)
    (hη_supp : Function.support η_bump ⊆ Set.Icc (1 : ℝ) 4) :
    ∃ (C : ℝ) (N_thr : ℕ), 0 < C ∧
      ∀ (N : ℕ), N_thr ≤ N →
        ∀ (M M' N₀ N₀' : ℕ),
          (N : ℝ) ^ δ₁ ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
          (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ) → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ →
          M * N₀ ≤ N →
        ∀ (Y : ℝ),
          (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, by have := p.hk; omega⟩) ≤ Y →
          Y ≤ cfg.activeScaleUpper N →
        ∀ (ξ : DirichletCharacter ℂ q₁) (v : ℝ),
          |v| ≤ (Real.log (N : ℝ)) ^ 10 →
        ∀ (β₁ β₂ : ℕ → ℂ),
          (∀ n, ‖β₁ n‖ ≤ (Real.log (N : ℝ)) ^ C_β) →
          (∀ n, ‖β₂ n‖ ≤ (Real.log (N : ℝ)) ^ C_β) →
          ‖Q_Y_maj_coprime cfg N ⌊Real.exp ((Real.log (N : ℝ)) ^ (p.ζ : ℝ))⌋₊ M M' N₀ N₀' q₁
            (Real.log (N : ℝ)) (p.A₀ : ℝ) Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂‖ ≤
            C * (N : ℝ) * Y * (Real.log (N : ℝ)) ^ (-A) := by
  have hk0 : 0 < p.k := by have := p.hk; omega
  have hα_pos : (0 : ℝ) < (p.α : ℝ) := by exact_mod_cast p.hα_pos
  have hA₀_pos : (0 : ℝ) < (p.A₀ : ℝ) := by exact_mod_cast p.A₀_pos
  set αR : ℝ := (p.α : ℝ)
  set A₀R : ℝ := (p.A₀ : ℝ)
  obtain ⟨C₁, N₁, hC₁_pos, h41⟩ :=
    major_arc_proposition_4_1 hQRH p cfg hcfg_α q₁ hq₁ hC_β hδ₁_pos hδ₁_le hA_pos
      hψ_smooth hψ_supp hη_smooth hη_supp
  obtain ⟨B_ψ, hBψ_nn, hBψ⟩ := exists_abs_le_of_compact_support hψ_smooth.continuous hψ_supp
  obtain ⟨B_η, hBη_nn, hBη⟩ := exists_abs_le_of_compact_support hη_smooth.continuous hη_supp
  set C_V : ℝ := (2 / cfg.windowConstant) ^ 2
  set C_err : ℝ := C_V * (32 * 4 * B_ψ * B_η ^ 2 * 20 * 8)
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      N₁ ≤ N ∧ 3 ≤ N ∧ 2 ≤ Real.log (N : ℝ) ∧
      cfg.windowConstant / 2 ≤ V_active cfg N ∧
      cfg.WindowsSeparated N ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ₁ ∧
      1 + Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) ∧
      4 * (Real.log (N : ℝ)) ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ αR) ∧
      C_err * (Real.log (N : ℝ)) ^ (A + 3 * A₀R + 2 * C_β + 3) *
        Real.exp (-1 * (Real.log (N : ℝ)) ^ αR) ≤ 1 := by
    have h7 : ∀ᶠ N : ℕ in atTop,
        4 * (Real.log (N : ℝ)) ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp ((Real.log (N : ℝ)) ^ αR) := by
      filter_upwards [eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one hα_pos (3 * A₀R) 17,
        hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N h hL
      rw [neg_mul, one_mul, Real.exp_neg] at h
      have hle : 17 * (Real.log (N : ℝ)) ^ (3 * A₀R) ≤ Real.exp ((Real.log (N : ℝ)) ^ αR) := by
        simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos _)).mp h
      have hpos : 0 < (Real.log (N : ℝ)) ^ (3 * A₀R) := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) _
      linarith
    have h8 : ∀ᶠ N : ℕ in atTop, 1 + Real.log (4 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 + Real.log 4)),
        Filter.eventually_ge_atTop (1 : ℕ)] with N hL hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [Real.log_mul (ne_zero_ofNat 4) hN_pos.ne']; linarith
    filter_upwards [Filter.eventually_ge_atTop N₁, Filter.eventually_ge_atTop (3 : ℕ),
      hlog_top.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      eventually_V_active_ge hQRH cfg, WindowConfig.eventually_windowsSeparated cfg,
      ((tendsto_rpow_atTop hδ₁_pos).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      h8, h7,
      eventually_log_rpow_mul_exp_neg_rpow_le zero_lt_one hα_pos (A + 3 * A₀R + 2 * C_β + 3) C_err] with
      N h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N_thr, hN_thr⟩ := hev
  refine ⟨C₁ + 1, N_thr, add_pos hC₁_pos zero_lt_one, fun N hN M M' N₀ N₀' hM_lo hMM' hM'2M
    hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le Y hY_lo hY_hi ξ v hv β₁ β₂ hβ₁ hβ₂ => ?_⟩
  obtain ⟨hN1, hN3, hL2, hV_ge, hsep, hNδ_ge2, hlog4N, h4L3_lt, hCerr_le⟩ := hN_thr N hN
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := ⌊Real.exp (L ^ (p.ζ : ℝ))⌋₊
  have hL1 : 1 ≤ L := le_trans one_le_two hL2
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans one_le_two (hNδ_ge2.trans hM_lo)
    exact_mod_cast this
  have hN₀1 : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := le_trans one_le_two (hNδ_ge2.trans hN₀_lo)
    exact_mod_cast this
  have hlam0_ge : L ^ αR ≤ cfg.lam N ⟨0, hk0⟩ :=
    (Real.rpow_le_rpow_of_exponent_le hL1 hcfg_α).trans (cfg.lam_ge_log_rpow hL1 ⟨0, hk0⟩)
  have hY_pos : 0 < Y := lt_of_lt_of_le (mul_pos pos_quarter (Real.exp_pos _)) hY_lo
  have hsep_arc : 4 * L ^ (3 * A₀R) < Y := by
    calc 4 * L ^ (3 * A₀R) < (1 / 4 : ℝ) * Real.exp (L ^ αR) := h4L3_lt
      _ ≤ (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, hk0⟩) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlam0_ge) nn_quarter
      _ ≤ Y := hY_lo
  have hdiff_le := major_arc_prop41_coprime_diff_le (hk0 := hk0) (z := z) (A := A) (v := v)
    hN3 hL2 hA₀_pos hV_ge hsep hM1 hM'2M hN₀1 hN₀'2N₀ hMN_le hY_pos hlam0_ge hsep_arc hlog4N
    hBψ_nn hBη_nn hBψ hBη ξ β₁ β₂ hβ₁ hβ₂ hCerr_le
  have hmain := h41 N hN1 M M' N₀ N₀' hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le
    Y hY_lo hY_hi ξ v hv β₁ β₂ hβ₁ hβ₂
  set Q₁ := Q_Y_maj cfg N z M M' N₀ N₀' q₁ L A₀R Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂
  set Q₂ := Q_Y_maj_coprime cfg N z M M' N₀ N₀' q₁ L A₀R Y ψ₁ (fun a => η_bump ((a : ℝ) / Y)) ξ v β₁ β₂
  have htri : ‖Q₂‖ ≤ ‖Q₁‖ + ‖Q₁ - Q₂‖ := by
    have h := norm_sub_le Q₁ (Q₁ - Q₂); rwa [sub_sub_cancel] at h
  calc ‖Q₂‖ ≤ C₁ * (N : ℝ) * Y * L ^ (-A) + (N : ℝ) * Y * L ^ (-A) :=
        htri.trans (add_le_add hmain hdiff_le)
    _ = (C₁ + 1) * (N : ℝ) * Y * L ^ (-A) := by ring

end Proposition41

end GoldbachE9
