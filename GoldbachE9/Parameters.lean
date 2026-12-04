import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Certified Rational Parameters for Exact Band-Restricted `1 + E_r` (`r ≥ 9`)

This module formalizes the exact rational parameter inequalities from Section 5.1,
Lemma 2.1, Good-State Test 2, and Section 5.3 of the `1 + E_9` manuscript:

- `ParamSet`: bundled rational parameters `(k, α, β, j, ρ, ζ, E₀, E₁, A₀, r_sep, c_max)`
  with all strict inequalities proved.
- `canonicalK8`: the canonical `k = 8` (`1 + E_9`) instance with
  `α = 1/500, β = 1/200, j = 24/25, ρ = 97/100, ζ = 49/50, E₀ = 153/50, E₁ = 77/25, A₀ = 6`,
  yielding `δ_* = 1/200` and `γ_sep = 5/28`.
- `mkGeneralParamSet`: exact symbolic construction for every `k ≥ 8` and
  `0 < α_min ≤ α_max < (k - 7) / (2k + 3)`.
- Exact mesh constants for Lemma 2.1 (`≤ 259` choices of `j₀`) and fine-box containment.
-/

namespace GoldbachE9

/-- Certified rational parameter bundle for the `k`-window reflected operator engine. -/
structure ParamSet where
  k : ℕ
  α : ℚ
  β : ℚ
  j : ℚ
  ρ : ℚ
  ζ : ℚ
  E₀ : ℚ
  E₁ : ℚ
  A₀ : ℚ
  r_sep : ℚ
  c_max : ℚ
  hk : 8 ≤ k
  hα_pos : 0 < α
  hα_le_β : α ≤ β
  hβ_lt_half : β < 1 / 2
  hβ_lt_ζ : β < ζ
  hζ_lt_one : ζ < 1
  hj_pos : 0 < j
  hβj_lt_ρ : β + j < ρ
  hρ_lt : ρ < 1 - β
  hc_max_gt_one : 1 < c_max
  hr_sep_gt : 1 + (8 / 3 : ℚ) * c_max < r_sep
  hE₀_req : 5 + 2 * β - 2 * ζ < E₀
  hE₀_lt_E₁ : E₀ < E₁
  hE₁_lt_link : E₁ < (j * (k : ℚ) - ρ) / 2
  hA₀_gt : E₁ + β + 2 < A₀

namespace ParamSet

/-- Required minor-arc exponent threshold `E₀^{req} = 5 + 2β - 2ζ`. -/
def E₀Req (p : ParamSet) : ℚ := 5 + 2 * p.β - 2 * p.ζ

/-- Good-State Test 2 separation exponent `γ_sep = 3/4 - 2 c_max / (r_sep - 1)`. -/
def gammaSep (p : ParamSet) : ℚ := 3 / 4 - 2 * p.c_max / (p.r_sep - 1)

/-- Type II Vaughan exponent `1 + β + (1 - 2ζ - E₀) / 2`. -/
def T3Exponent (p : ParamSet) : ℚ := 1 + p.β + (1 - 2 * p.ζ - p.E₀) / 2

/-- Power-of-log saving `δ_* = min(1 - β, (E₀ - E₀^{req}) / 2)`. -/
def deltaStar (p : ParamSet) : ℚ := min (1 - p.β) ((p.E₀ - p.E₀Req) / 2)

lemma β_pos (p : ParamSet) : 0 < p.β := lt_of_lt_of_le p.hα_pos p.hα_le_β

lemma ρ_pos (p : ParamSet) : 0 < p.ρ := by
  have := p.β_pos
  linarith [p.hβj_lt_ρ, p.hj_pos]

lemma ρ_add_β_lt_one (p : ParamSet) : p.ρ + p.β < 1 := by
  linarith [p.hρ_lt]

lemma j_lt_one (p : ParamSet) : p.j < 1 := by
  have := p.β_pos
  linarith [p.hβj_lt_ρ, p.hρ_lt]

lemma r_sep_sub_one_pos (p : ParamSet) : 0 < p.r_sep - 1 := by
  linarith [p.hc_max_gt_one, p.hr_sep_gt]

lemma gammaSep_pos (p : ParamSet) : 0 < p.gammaSep := by
  unfold gammaSep
  have hden : 0 < p.r_sep - 1 := p.r_sep_sub_one_pos
  rw [sub_pos, div_lt_iff₀ hden]
  linarith [p.hr_sep_gt]

lemma T3Exponent_eq (p : ParamSet) :
    p.T3Exponent = -1 - (p.E₀ - p.E₀Req) / 2 := by
  unfold T3Exponent E₀Req
  ring

lemma T3Exponent_lt_neg_one (p : ParamSet) : p.T3Exponent < -1 := by
  rw [T3Exponent_eq]
  unfold E₀Req
  linarith [p.hE₀_req]

lemma deltaStar_pos (p : ParamSet) : 0 < p.deltaStar := by
  unfold deltaStar E₀Req
  apply lt_min
  · linarith [p.hβ_lt_half]
  · linarith [p.hE₀_req]

lemma E₀_pos (p : ParamSet) : 0 < p.E₀ := by
  have := p.β_pos
  linarith [p.hE₀_req, p.hζ_lt_one]

lemma E₁_pos (p : ParamSet) : 0 < p.E₁ := lt_trans p.E₀_pos p.hE₀_lt_E₁

lemma A₀_pos (p : ParamSet) : 0 < p.A₀ := by
  have := p.β_pos
  have := p.E₁_pos
  linarith [p.hA₀_gt]

end ParamSet

/-- Canonical certified parameter set for `k = 8` (`1 + E_9`) with `c_i = 2, r_sep = 8, α₀ = 1/500`. -/
def canonicalK8 : ParamSet where
  k := 8
  α := 1 / 500
  β := 1 / 200
  j := 24 / 25
  ρ := 97 / 100
  ζ := 49 / 50
  E₀ := 153 / 50
  E₁ := 77 / 25
  A₀ := 6
  r_sep := 8
  c_max := 2
  hk := by norm_num
  hα_pos := by norm_num
  hα_le_β := by norm_num
  hβ_lt_half := by norm_num
  hβ_lt_ζ := by norm_num
  hζ_lt_one := by norm_num
  hj_pos := by norm_num
  hβj_lt_ρ := by norm_num
  hρ_lt := by norm_num
  hc_max_gt_one := by norm_num
  hr_sep_gt := by norm_num
  hE₀_req := by norm_num
  hE₀_lt_E₁ := by norm_num
  hE₁_lt_link := by norm_num
  hA₀_gt := by norm_num

lemma canonicalK8_gammaSep : canonicalK8.gammaSep = 5 / 28 := by
  unfold ParamSet.gammaSep canonicalK8
  norm_num

lemma canonicalK8_deltaStar : canonicalK8.deltaStar = 1 / 200 := by
  unfold ParamSet.deltaStar ParamSet.E₀Req canonicalK8
  norm_num

lemma canonicalK8_T3Exponent : canonicalK8.T3Exponent = -201 / 200 := by
  unfold ParamSet.T3Exponent canonicalK8
  norm_num

lemma canonicalK8_link_margin :
    (canonicalK8.j * (canonicalK8.k : ℚ) - canonicalK8.ρ) / 2 = 671 / 200 := by
  unfold canonicalK8
  norm_num

/-- Critical band-exponent upper bound `(k - 7) / (2k + 3)` from Equation (1.1). -/
def criticalAlpha (k : ℕ) : ℚ := ((k : ℚ) - 7) / (2 * (k : ℚ) + 3)

lemma criticalAlpha_pos {k : ℕ} (hk : 8 ≤ k) : 0 < criticalAlpha k := by
  unfold criticalAlpha
  have hk' : (8 : ℚ) ≤ k := by exact_mod_cast hk
  apply div_pos <;> linarith

lemma criticalAlpha_lt_half (k : ℕ) : criticalAlpha k < 1 / 2 := by
  unfold criticalAlpha
  have hden : (0 : ℚ) < 2 * (k : ℚ) + 3 := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℚ) < 2)]
  linarith

/-- Exact symbolic parameter constructor from Equations (5.1)–(5.2) for any `k ≥ 8`. -/
def mkGeneralParamSet (k : ℕ) (hk : 8 ≤ k) (α_min α_max c_max r_sep : ℚ)
    (hα_pos : 0 < α_min) (hα_le : α_min ≤ α_max)
    (hα_lt : α_max < criticalAlpha k)
    (hc_max : 1 < c_max) (hr_sep : 1 + (8 / 3 : ℚ) * c_max < r_sep) : ParamSet :=
  let Δ₀ : ℚ := criticalAlpha k - α_max
  let ε : ℚ := Δ₀ / 20
  let β : ℚ := α_max + ε
  let ρ : ℚ := 1 - β - ε
  let j : ℚ := 1 - 2 * β - 2 * ε
  let ζ : ℚ := 1 - ε
  let E₀ : ℚ := (5 + 2 * β - 2 * ζ) + ε / 2
  let E₁ : ℚ := E₀ + ε / 2
  let A₀ : ℚ := E₁ + β + 3
  have hk' : (8 : ℚ) ≤ k := by exact_mod_cast hk
  have hden : (0 : ℚ) < 2 * (k : ℚ) + 3 := by linarith
  have hΔ₀_pos : 0 < Δ₀ := sub_pos.mpr hα_lt
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hΔ₀_lt_half : Δ₀ < 1 / 2 := by
    have hc : criticalAlpha k < 1 / 2 := criticalAlpha_lt_half k
    have hα_max_pos : 0 < α_max := lt_of_lt_of_le hα_pos hα_le
    dsimp only [Δ₀]; linarith
  have hβ_lt_crit : β < criticalAlpha k := by
    dsimp only [β, ε, Δ₀]; linarith
  have hβ_lt_half : β < 1 / 2 := lt_trans hβ_lt_crit (criticalAlpha_lt_half k)
  have hβ_add_ε_lt_half : β + ε < 1 / 2 := by
    have hc : criticalAlpha k < 1 / 2 := criticalAlpha_lt_half k
    dsimp only [β, ε, Δ₀]
    linarith
  have hj_pos : 0 < j := by
    dsimp only [j]
    linarith
  have hgap : (j * (k : ℚ) - ρ) / 2 - (5 + 2 * β - 2 * ζ) = ((k : ℚ) + 3 / 2) * (Δ₀ - 2 * ε) := by
    dsimp only [j, ρ, ζ, β, Δ₀, criticalAlpha]
    field_simp [hden.ne']
    ring
  have hE₁_lt_link : E₁ < (j * (k : ℚ) - ρ) / 2 := by
    have h1 : ((k : ℚ) + 3 / 2) * (Δ₀ - 2 * ε) > ε := by
      have hsub : Δ₀ - 2 * ε = 18 * ε := by dsimp only [ε]; ring
      rw [hsub]
      nlinarith
    dsimp only [E₁, E₀]
    linarith
  { k := k
    α := α_min
    β := β
    j := j
    ρ := ρ
    ζ := ζ
    E₀ := E₀
    E₁ := E₁
    A₀ := A₀
    r_sep := r_sep
    c_max := c_max
    hk := hk
    hα_pos := hα_pos
    hα_le_β := by dsimp only [β]; linarith
    hβ_lt_half := hβ_lt_half
    hβ_lt_ζ := by dsimp only [ζ]; linarith
    hζ_lt_one := by dsimp only [ζ]; linarith
    hj_pos := hj_pos
    hβj_lt_ρ := by dsimp only [j, ρ]; linarith
    hρ_lt := by dsimp only [ρ]; linarith
    hc_max_gt_one := hc_max
    hr_sep_gt := hr_sep
    hE₀_req := by dsimp only [E₀]; linarith
    hE₀_lt_E₁ := by dsimp only [E₁]; linarith
    hE₁_lt_link := hE₁_lt_link
    hA₀_gt := by dsimp only [A₀]; linarith }

/-! ### Lemma 2.1 Patched Primitive 1D-Mesh Constants -/

section MeshConstants

lemma mesh_tau_lo {C_psi : ℝ} (hC : 4 ≤ C_psi) :
    (1 : ℝ) / 20 < 1 / 16 - 1 / (2000 * C_psi) := by
  have h1 : (8000 : ℝ) ≤ 2000 * C_psi := by linarith
  have h2 : 1 / (2000 * C_psi) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) h1
  linarith

lemma mesh_tau_hi {C_psi : ℝ} (hC : 4 ≤ C_psi) :
    (16 : ℝ) + 1 / (2000 * C_psi) < 17 := by
  have h1 : (8000 : ℝ) ≤ 2000 * C_psi := by linarith
  have h2 : 1 / (2000 * C_psi) ≤ 1 / 8000 := one_div_le_one_div_of_le (by norm_num) h1
  linarith

lemma mesh_perturb_le {C_pos R : ℝ} (hC : 1 ≤ C_pos) (hR : 1 ≤ R) :
    (800 : ℝ) / (2000 * C_pos * R) ≤ 2 / 5 := by
  have hden : (2000 : ℝ) ≤ 2000 * C_pos * R := by nlinarith
  have hpos : (0 : ℝ) < 2000 * C_pos * R := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 5)]
  linarith

/-- If `j₀ + x ∈ [1/256, 256]` and `|x - x₀| ≤ 2/5`, then `j₀` lies in `[⌈-1 - x₀⌉, ⌊257 - x₀⌋]`,
giving at most `259` admissible integer choices for `j₀`. -/
lemma mesh_j0_bounds {x x₀ : ℝ} {j₀ : ℤ}
    (hlo : (1 : ℝ) / 256 ≤ (j₀ : ℝ) + x)
    (hhi : (j₀ : ℝ) + x ≤ 256)
    (hpert : |x - x₀| ≤ 2 / 5) :
    -1 - x₀ ≤ (j₀ : ℝ) ∧ (j₀ : ℝ) ≤ 257 - x₀ := by
  rw [abs_le] at hpert
  constructor <;> linarith

lemma mesh_j0_int_interval_card (x₀ : ℝ) :
    (Finset.Icc (⌈-1 - x₀⌉ : ℤ) (⌊257 - x₀⌋ : ℤ)).card ≤ 259 := by
  rw [Int.card_Icc]
  have h1 : -1 - x₀ ≤ (⌈-1 - x₀⌉ : ℝ) := Int.le_ceil _
  have h2 : (⌊257 - x₀⌋ : ℝ) ≤ 257 - x₀ := Int.floor_le _
  have hdiff : ((⌊257 - x₀⌋ - ⌈-1 - x₀⌉ : ℤ) : ℝ) ≤ 258 := by
    push_cast
    linarith
  have hdiff_int : (⌊257 - x₀⌋ : ℤ) - (⌈-1 - x₀⌉ : ℤ) ≤ 258 := by exact_mod_cast hdiff
  omega

end MeshConstants

/-! ### Fine-Box Containment for Section 5.3 -/

section FineBox

lemma fine_box_sq_lt_two {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10) :
    (1 + η / 10) ^ 2 < 2 := by
  nlinarith

lemma fine_box_interior_containment {η : ℝ} (hη_pos : 0 < η) :
    (1 - η / 2) * (1 + η / 10) ^ 2 < 1 - η / 4 := by
  have h : (1 - η / 4) - (1 - η / 2) * (1 + η / 10) ^ 2 =
      η * (1 / 20 + 9 / 100 * η + 1 / 200 * η ^ 2) := by ring
  have hpos : 0 < η * (1 / 20 + 9 / 100 * η + 1 / 200 * η ^ 2) := by positivity
  linarith

end FineBox

end GoldbachE9
