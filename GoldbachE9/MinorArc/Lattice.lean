import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Int.GCD
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Class-Decomposed State Space, Reflected Lattice Basis `G^+`, and Primitive Correspondence

This module formalizes Section 2.1 of the final paper (`rev1` Lemmas 4.2, C, and 4.7):
1. `Vec2 := ℤ × ℤ`, `det2`, `IsPrimitive`, and `IsPhysical h v`.
2. Class decomposition `vecClass h v : (ZMod h)ˣ` and lattice `classLattice h κ`.
3. Integer lattice basis `G_h` (`det = -h`) and orientation-reversed basis `G^+` (`det = +h`).
4. Bijection `G^+ : ℤ² ≃ classLattice h κ` and exact determinant scaling
   `det2 (G^+ w) (G^+ w') = h * det2 w w'`.
5. **Key Primitive Correspondence**: `IsLatticePrimitive h κ (G^+ w) ↔ IsPrimitive w`,
   independent of basepoint `v₀` (closing Gap G2 and the non-primitive counterexample of Remark 2.2).
6. Real coordinate formulas `τ_+(w) = w₁ + r_+ w₂`, phase invariance, and mod-`p` line correspondence.
-/

namespace GoldbachE9

/-- 2D integer vector. -/
abbrev Vec2 := ℤ × ℤ

/-- 2×2 integer determinant `u₁ v₂ - u₂ v₁`. -/
def det2 (u v : Vec2) : ℤ := u.1 * v.2 - u.2 * v.1

lemma det2_antisymm (u v : Vec2) : det2 u v = -det2 v u := by
  unfold det2; ring

lemma det2_self (u : Vec2) : det2 u u = 0 := by
  unfold det2; ring

lemma det2_smul_left (c : ℤ) (u v : Vec2) : det2 (c * u.1, c * u.2) v = c * det2 u v := by
  unfold det2; ring

lemma det2_smul_right (c : ℤ) (u v : Vec2) : det2 u (c * v.1, c * v.2) = c * det2 u v := by
  unfold det2; ring

lemma det2_add_left (u₁ u₂ v : Vec2) :
    det2 (u₁.1 + u₂.1, u₁.2 + u₂.2) v = det2 u₁ v + det2 u₂ v := by
  unfold det2; ring

lemma det2_add_right (u v₁ v₂ : Vec2) :
    det2 u (v₁.1 + v₂.1, v₁.2 + v₂.2) = det2 u v₁ + det2 u v₂ := by
  unfold det2; ring

/-- Primitive integer vector `w ∈ C`, i.e., `gcd(w₁, w₂) = 1`. -/
def IsPrimitive (w : Vec2) : Prop := Int.gcd w.1 w.2 = 1

/-- Every primitive integer vector `w` admits a Bézout complement `ŵ` with `det2 w ŵ = 1`. -/
lemma IsPrimitive.exists_bezout {w : Vec2} (hw : IsPrimitive w) :
    ∃ w_hat : Vec2, det2 w w_hat = 1 := by
  refine ⟨(-Int.gcdB w.1 w.2, Int.gcdA w.1 w.2), ?_⟩
  unfold det2
  dsimp only
  have hbez := Int.gcd_eq_gcd_ab w.1 w.2
  rw [hw] at hbez
  push_cast at hbez
  linarith

/-- Parametrization of all integer solutions `w'` to `det2 w w' = j₁` when `det2 w ŵ = 1`:
`w' = j₁ * ŵ + j₀ * w` for a unique integer `j₀`. -/
lemma det2_eq_iff_linear_comb {w w_hat w' : Vec2} (hbez : det2 w w_hat = 1) (j₁ : ℤ) :
    det2 w w' = j₁ ↔ ∃ j₀ : ℤ, w' = (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2) := by
  constructor
  · intro hdet
    refine ⟨det2 w' w_hat, ?_⟩
    ext <;> dsimp only <;> unfold det2 at hbez hdet ⊢
    · linear_combination -w'.1 * hbez + w_hat.1 * hdet
    · linear_combination -w'.2 * hbez + w_hat.2 * hdet
  · rintro ⟨j₀, rfl⟩
    unfold det2 at hbez ⊢
    dsimp only
    linear_combination j₁ * hbez

lemma det2_linear_comb_unique {w w_hat : Vec2} (hbez : det2 w w_hat = 1) {j₁ j₀ j₀' : ℤ}
    (h : (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2) =
         (j₁ * w_hat.1 + j₀' * w.1, j₁ * w_hat.2 + j₀' * w.2)) : j₀ = j₀' := by
  have h1 : (j₀ - j₀') * w.1 = 0 := by
    have := congrArg Prod.fst h; dsimp at this; linarith
  have h2 : (j₀ - j₀') * w.2 = 0 := by
    have := congrArg Prod.snd h; dsimp at this; linarith
  have h3 : (j₀ - j₀') * det2 w w_hat = 0 := by
    unfold det2; linear_combination w_hat.2 * h1 - w_hat.1 * h2
  rw [hbez, mul_one] at h3
  omega

/-- Physical vector with respect to shift `h`: primitive, both coordinates coprime to `h`, `x ≥ 2`. -/
def IsPhysical (h : ℕ) (v : Vec2) : Prop :=
  IsPrimitive v ∧ Int.gcd v.1 h = 1 ∧ Int.gcd v.2 h = 1 ∧ 2 ≤ v.1

/-- Class `κ(v) = y * x⁻¹ mod h ∈ (ZMod h)ˣ` of a physical vector. -/
noncomputable def vecClass (h : ℕ) (v : Vec2) (_hv : IsPhysical h v) : ZMod h :=
  (v.2 : ZMod h) * (v.1 : ZMod h)⁻¹

lemma vecClass_isUnit {h : ℕ} [NeZero h] {v : Vec2} (hv : IsPhysical h v) :
    IsUnit (vecClass h v hv) := by
  have hx : IsUnit (v.1 : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime v.1 h).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hv.2.1))
  have hy : IsUnit (v.2 : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime v.2 h).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hv.2.2.1))
  have hx_inv : IsUnit (v.1 : ZMod h)⁻¹ :=
    ⟨⟨(v.1 : ZMod h)⁻¹, (v.1 : ZMod h),
      by rw [mul_comm, ZMod.mul_inv_of_unit _ hx], ZMod.mul_inv_of_unit _ hx⟩, rfl⟩
  unfold vecClass
  exact hy.mul hx_inv

/-- Class lattice `L_κ = {u ∈ ℤ² : u₂ ≡ κ u₁ (mod h)}`. -/
def classLattice (h : ℕ) (κ : ZMod h) : Set Vec2 :=
  {u : Vec2 | (u.2 : ZMod h) = κ * (u.1 : ZMod h)}

/-- Lemma C(a): for two physical vectors, `h ∣ det2 v v'` iff `κ(v) = κ(v')`. -/
lemma dvd_det2_iff_vecClass_eq {h : ℕ} [NeZero h] {v v' : Vec2}
    (hv : IsPhysical h v) (hv' : IsPhysical h v') :
    (h : ℤ) ∣ det2 v v' ↔ vecClass h v hv = vecClass h v' hv' := by
  have hx : IsUnit (v.1 : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime v.1 h).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hv.2.1))
  have hx' : IsUnit (v'.1 : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime v'.1 h).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hv'.2.1))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold det2 vecClass
  push_cast
  have hmul : (v.1 : ZMod h) * (v.1 : ZMod h)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hx
  have hmul' : (v'.1 : ZMod h) * (v'.1 : ZMod h)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hx'
  constructor
  · intro h0
    have heq : (v.1 : ZMod h) * (v'.2 : ZMod h) = (v.2 : ZMod h) * (v'.1 : ZMod h) := sub_eq_zero.mp h0
    calc (v.2 : ZMod h) * (v.1 : ZMod h)⁻¹
        = (v.2 : ZMod h) * ((v'.1 : ZMod h) * (v'.1 : ZMod h)⁻¹) * (v.1 : ZMod h)⁻¹ := by rw [hmul', mul_one]
      _ = ((v.2 : ZMod h) * (v'.1 : ZMod h)) * (v'.1 : ZMod h)⁻¹ * (v.1 : ZMod h)⁻¹ := by ring
      _ = ((v.1 : ZMod h) * (v'.2 : ZMod h)) * (v'.1 : ZMod h)⁻¹ * (v.1 : ZMod h)⁻¹ := by rw [← heq]
      _ = ((v.1 : ZMod h) * (v.1 : ZMod h)⁻¹) * ((v'.2 : ZMod h) * (v'.1 : ZMod h)⁻¹) := by ring
      _ = (v'.2 : ZMod h) * (v'.1 : ZMod h)⁻¹ := by rw [hmul, one_mul]
  · intro hcls
    have heq : (v.1 : ZMod h) * (v'.2 : ZMod h) = (v.2 : ZMod h) * (v'.1 : ZMod h) := by
      calc (v.1 : ZMod h) * (v'.2 : ZMod h)
          = (v.1 : ZMod h) * ((v'.2 : ZMod h) * ((v'.1 : ZMod h) * (v'.1 : ZMod h)⁻¹)) := by rw [hmul', mul_one]
        _ = (v.1 : ZMod h) * ((v'.2 : ZMod h) * (v'.1 : ZMod h)⁻¹) * (v'.1 : ZMod h) := by ring
        _ = (v.1 : ZMod h) * ((v.2 : ZMod h) * (v.1 : ZMod h)⁻¹) * (v'.1 : ZMod h) := by rw [← hcls]
        _ = ((v.1 : ZMod h) * (v.1 : ZMod h)⁻¹) * (v.2 : ZMod h) * (v'.1 : ZMod h) := by ring
        _ = (v.2 : ZMod h) * (v'.1 : ZMod h) := by rw [hmul, one_mul]
    exact sub_eq_zero.mpr heq

/-- `L_κ`-primitivity (Lemma C(b)): `u ∈ L_κ \ {0}` is not a `j`-multiple (`|j| ≥ 2`) of any `u' ∈ L_κ`. -/
def IsLatticePrimitive (h : ℕ) (κ : ZMod h) (u : Vec2) : Prop :=
  u ∈ classLattice h κ ∧ u ≠ (0, 0) ∧
    ∀ (j : ℤ) (u' : Vec2), u' ∈ classLattice h κ → u = (j * u'.1, j * u'.2) → |j| = 1

/-- Integer 2×2 matrix representation of a lattice basis with determinant `±h`. -/
structure Basis2 where
  a11 : ℤ
  a12 : ℤ
  a21 : ℤ
  a22 : ℤ

namespace Basis2

def det (M : Basis2) : ℤ := M.a11 * M.a22 - M.a12 * M.a21

def apply (M : Basis2) (w : Vec2) : Vec2 :=
  (M.a11 * w.1 + M.a12 * w.2, M.a21 * w.1 + M.a22 * w.2)

lemma det2_apply (M : Basis2) (w w' : Vec2) :
    det2 (M.apply w) (M.apply w') = M.det * det2 w w' := by
  unfold det2 apply det
  ring

lemma apply_e1 (M : Basis2) : M.apply (1, 0) = (M.a11, M.a21) := by
  unfold apply; ext <;> ring

lemma apply_smul (M : Basis2) (j : ℤ) (w : Vec2) :
    M.apply (j * w.1, j * w.2) = (j * (M.apply w).1, j * (M.apply w).2) := by
  unfold apply; ext <;> ring

lemma apply_injective {M : Basis2} (hdet : M.det ≠ 0) : Function.Injective M.apply := by
  intro w₁ w₂ heq
  have h1 : M.a11 * (w₁.1 - w₂.1) + M.a12 * (w₁.2 - w₂.2) = 0 := by
    have := congrArg Prod.fst heq; unfold apply at this; dsimp at this; linarith
  have h2 : M.a21 * (w₁.1 - w₂.1) + M.a22 * (w₁.2 - w₂.2) = 0 := by
    have := congrArg Prod.snd heq; unfold apply at this; dsimp at this; linarith
  have hx : M.det * (w₁.1 - w₂.1) = 0 := by
    unfold det; linear_combination M.a22 * h1 - M.a12 * h2
  have hy : M.det * (w₁.2 - w₂.2) = 0 := by
    unfold det; linear_combination -M.a21 * h1 + M.a11 * h2
  have dx : w₁.1 - w₂.1 = 0 := (mul_eq_zero.mp hx).resolve_left hdet
  have dy : w₁.2 - w₂.2 = 0 := (mul_eq_zero.mp hy).resolve_left hdet
  ext <;> omega

end Basis2

/-- Basepoint data for constructing `G_h` and `G^+` (`rev1` Lemma 4.2 & Lemma 4.7). -/
structure ReflectedBasis (h : ℕ) where
  v₀ : Vec2
  hv₀ : IsPhysical h v₀
  x₀ : ℤ
  hx₀_lo : 0 ≤ x₀
  hx₀_hi : x₀ < v₀.1
  hy₀ : ℤ
  hdet_unit : v₀.1 * hy₀ - v₀.2 * x₀ = -1

/-- Every physical vector `v₀` admits a unique canonical `ReflectedBasis h`. -/
noncomputable def mkReflectedBasis (h : ℕ) (v₀ : Vec2) (hv₀ : IsPhysical h v₀) : ReflectedBasis h := by
  have hx_pos : 0 < v₀.1 := by linarith [hv₀.2.2.2]
  have hbez := Int.gcd_eq_gcd_ab v₀.1 v₀.2
  rw [hv₀.1] at hbez
  push_cast at hbez
  let x₀ : ℤ := Int.gcdB v₀.1 v₀.2 % v₀.1
  have hx₀_lo : 0 ≤ x₀ := Int.emod_nonneg _ hx_pos.ne'
  have hx₀_hi : x₀ < v₀.1 := Int.emod_lt_of_pos _ hx_pos
  have hdvd : v₀.1 ∣ v₀.2 * x₀ - 1 := by
    have hmod : v₀.1 ∣ Int.gcdB v₀.1 v₀.2 - x₀ := by
      dsimp only [x₀]
      exact ⟨Int.gcdB v₀.1 v₀.2 / v₀.1, by linarith [Int.mul_ediv_add_emod (Int.gcdB v₀.1 v₀.2) v₀.1]⟩
    obtain ⟨q, hq⟩ := hmod
    refine ⟨-Int.gcdA v₀.1 v₀.2 - v₀.2 * q, ?_⟩
    linear_combination -hbez - v₀.2 * hq
  let y₀ : ℤ := (v₀.2 * x₀ - 1) / v₀.1
  have hdet_unit : v₀.1 * y₀ - v₀.2 * x₀ = -1 := by
    have hmul : v₀.1 * y₀ = v₀.2 * x₀ - 1 := Int.mul_ediv_cancel' hdvd
    linarith
  exact ⟨v₀, hv₀, x₀, hx₀_lo, hx₀_hi, y₀, hdet_unit⟩

namespace ReflectedBasis

variable {h : ℕ} (B : ReflectedBasis h)

/-- Quotient `c₀ = ⌊h x₀ / x⌋`. -/
def c₀ : ℤ := ((h : ℤ) * B.x₀) / B.v₀.1

/-- Remainder `w_r = h x₀ - c₀ x = x r̃ ∈ [0, x)`. -/
def wr : ℤ := (h : ℤ) * B.x₀ - B.c₀ * B.v₀.1

/-- Second-row entry `k_r = h y₀ - c₀ y = (y w_r - h) / x`. -/
def kr : ℤ := (h : ℤ) * B.hy₀ - B.c₀ * B.v₀.2

/-- Phase `r̃ = w_r / x ∈ [0, 1)`. -/
noncomputable def rTilde : ℝ := (B.wr : ℝ) / (B.v₀.1 : ℝ)

/-- Reflected phase `r_+ = 1 - r̃ ∈ (0, 1]`. -/
noncomputable def rPlus : ℝ := 1 - B.rTilde

/-- Matrix `G_h` of determinant `-h` (Lemma 4.2). -/
def Gh : Basis2 where
  a11 := B.v₀.1
  a12 := B.wr
  a21 := B.v₀.2
  a22 := B.kr

/-- Orientation-reversed matrix `G^+ = G_h * [[1, 1], [0, -1]]` of determinant `+h` (Lemma 4.7). -/
def Gplus : Basis2 where
  a11 := B.v₀.1
  a12 := B.v₀.1 - B.wr
  a21 := B.v₀.2
  a22 := B.v₀.2 - B.kr

lemma Gh_det : B.Gh.det = -(h : ℤ) := by
  unfold Gh Basis2.det wr kr
  dsimp only
  linear_combination (h : ℤ) * B.hdet_unit

lemma Gplus_det : B.Gplus.det = (h : ℤ) := by
  unfold Gplus Basis2.det wr kr
  dsimp only
  linear_combination -(h : ℤ) * B.hdet_unit

lemma Gplus_e1 : B.Gplus.apply (1, 0) = B.v₀ := by
  unfold Gplus Basis2.apply
  ext <;> dsimp only <;> ring

lemma wr_nonneg : 0 ≤ B.wr := by
  unfold wr c₀
  have hx : 0 < B.v₀.1 := by linarith [B.hv₀.2.2.2]
  have hdiv := Int.mul_ediv_add_emod ((h : ℤ) * B.x₀) B.v₀.1
  have hmod := Int.emod_nonneg ((h : ℤ) * B.x₀) hx.ne'
  linarith

lemma wr_lt_x : B.wr < B.v₀.1 := by
  unfold wr c₀
  have hx : 0 < B.v₀.1 := by linarith [B.hv₀.2.2.2]
  have hdiv := Int.mul_ediv_add_emod ((h : ℤ) * B.x₀) B.v₀.1
  have hmod := Int.emod_lt_of_pos ((h : ℤ) * B.x₀) hx
  linarith

/-- If `h > 0`, `w_r > 0`, so `r̃ ∈ (0, 1)` and `r_+ ∈ (0, 1)` (Appendix C.7 item 2). -/
lemma wr_pos [NeZero h] : 0 < B.wr := by
  have hge := B.wr_nonneg
  by_contra hle
  have h0 : B.wr = 0 := by omega
  have hdvd_hx : B.v₀.1 ∣ (h : ℤ) * B.x₀ := ⟨B.c₀, by unfold wr at h0; linarith⟩
  have hcop : IsCoprime B.v₀.1 (h : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr B.hv₀.2.1
  have hdvd_x0 : B.v₀.1 ∣ B.x₀ := hcop.dvd_of_dvd_mul_left hdvd_hx
  obtain ⟨m, hm⟩ := hdvd_x0
  have h1 : B.v₀.1 ∣ (1 : ℤ) := ⟨B.v₀.2 * m - B.hy₀, by linear_combination B.hdet_unit + B.v₀.2 * hm⟩
  have hx2 : 2 ≤ B.v₀.1 := B.hv₀.2.2.2
  have hle1 : B.v₀.1 ≤ 1 := Int.le_of_dvd (by norm_num) h1
  omega

lemma rTilde_mem_Ioo [NeZero h] : 0 < B.rTilde ∧ B.rTilde < 1 := by
  unfold rTilde
  have hx : (0 : ℝ) < B.v₀.1 := by exact_mod_cast (show (0 : ℤ) < B.v₀.1 by linarith [B.hv₀.2.2.2])
  have hw0 : (0 : ℝ) < B.wr := by exact_mod_cast B.wr_pos
  have hw1 : (B.wr : ℝ) < B.v₀.1 := by exact_mod_cast B.wr_lt_x
  exact ⟨div_pos hw0 hx, (div_lt_one hx).mpr hw1⟩

lemma rPlus_mem_Ioo [NeZero h] : 0 < B.rPlus ∧ B.rPlus < 1 := by
  unfold rPlus
  have ⟨h1, h2⟩ := B.rTilde_mem_Ioo
  exact ⟨by linarith, by linarith⟩

/-- Coordinate identity: `det2 v₀ (G^+ w) = h * w₂`. -/
lemma det2_v0_Gplus (w : Vec2) : det2 B.v₀ (B.Gplus.apply w) = (h : ℤ) * w.2 := by
  have h1 := B.Gplus.det2_apply (1, 0) w
  rw [B.Gplus_e1, B.Gplus_det] at h1
  have h2 : det2 (1, 0) w = w.2 := by unfold det2; dsimp only; ring
  rw [h2] at h1
  exact h1

/-- Lemma 4.7(1): `G^+ w ∈ classLattice h (vecClass h v₀ hv₀)` for every `w ∈ ℤ²`. -/
lemma Gplus_mem_classLattice [NeZero h] (w : Vec2) :
    B.Gplus.apply w ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
  unfold classLattice vecClass
  have hx : IsUnit (B.v₀.1 : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime B.v₀.1 h).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact B.hv₀.2.1))
  have hmul : (B.v₀.1 : ZMod h) * (B.v₀.1 : ZMod h)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hx
  have hdet0 : ((det2 B.v₀ (B.Gplus.apply w) : ℤ) : ZMod h) = 0 := by
    rw [B.det2_v0_Gplus]
    simp
  unfold det2 at hdet0
  push_cast at hdet0
  have heq : (B.v₀.1 : ZMod h) * ((B.Gplus.apply w).2 : ZMod h) =
      (B.v₀.2 : ZMod h) * ((B.Gplus.apply w).1 : ZMod h) := sub_eq_zero.mp hdet0
  calc ((B.Gplus.apply w).2 : ZMod h)
      = ((B.v₀.1 : ZMod h)⁻¹ * (B.v₀.1 : ZMod h)) * ((B.Gplus.apply w).2 : ZMod h) := by
          rw [mul_comm (B.v₀.1 : ZMod h)⁻¹, hmul, one_mul]
    _ = (B.v₀.1 : ZMod h)⁻¹ * ((B.v₀.1 : ZMod h) * ((B.Gplus.apply w).2 : ZMod h)) := by ring
    _ = (B.v₀.1 : ZMod h)⁻¹ * ((B.v₀.2 : ZMod h) * ((B.Gplus.apply w).1 : ZMod h)) := by rw [heq]
    _ = (B.v₀.2 : ZMod h) * (B.v₀.1 : ZMod h)⁻¹ * ((B.Gplus.apply w).1 : ZMod h) := by ring

/-- Lemma 4.7(1): Every `u ∈ classLattice h (vecClass h v₀ hv₀)` has a unique preimage `w ∈ ℤ²`
under `G^+`. -/
lemma exists_Gplus_eq_of_mem_classLattice [NeZero h] {u : Vec2}
    (hu : u ∈ classLattice h (vecClass h B.v₀ B.hv₀)) :
    ∃! w : Vec2, B.Gplus.apply w = u := by
  have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hdet_dvd : (h : ℤ) ∣ det2 B.v₀ u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold classLattice vecClass at hu
    have hx : IsUnit (B.v₀.1 : ZMod h) :=
      (ZMod.coe_int_isUnit_iff_isCoprime B.v₀.1 h).mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact B.hv₀.2.1))
    have hmul : (B.v₀.1 : ZMod h) * (B.v₀.1 : ZMod h)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hx
    unfold det2; push_cast
    rw [hu]
    calc (B.v₀.1 : ZMod h) * ((B.v₀.2 : ZMod h) * (B.v₀.1 : ZMod h)⁻¹ * (u.1 : ZMod h)) -
          (B.v₀.2 : ZMod h) * (u.1 : ZMod h)
        = ((B.v₀.1 : ZMod h) * (B.v₀.1 : ZMod h)⁻¹) * ((B.v₀.2 : ZMod h) * (u.1 : ZMod h)) -
          (B.v₀.2 : ZMod h) * (u.1 : ZMod h) := by ring
      _ = 0 := by rw [hmul, one_mul, sub_self]
  let w₂ : ℤ := det2 B.v₀ u / (h : ℤ)
  have hw₂ : (h : ℤ) * w₂ = det2 B.v₀ u := Int.mul_ediv_cancel' hdet_dvd
  have hnum : (h : ℤ) ∣ (B.Gplus.a22 * u.1 - B.Gplus.a12 * u.2) := by
    refine ⟨(1 + B.c₀) * (-w₂) + B.x₀ * u.2 - B.hy₀ * u.1, ?_⟩
    unfold Gplus wr kr
    dsimp only
    unfold det2 at hw₂
    linear_combination (1 + B.c₀) * hw₂
  let w₁ : ℤ := (B.Gplus.a22 * u.1 - B.Gplus.a12 * u.2) / (h : ℤ)
  have hw₁ : (h : ℤ) * w₁ = B.Gplus.a22 * u.1 - B.Gplus.a12 * u.2 := Int.mul_ediv_cancel' hnum
  have hdet' : B.v₀.1 * (B.v₀.2 - B.kr) - (B.v₀.1 - B.wr) * B.v₀.2 = (h : ℤ) := by
    have := B.Gplus_det; unfold Gplus Basis2.det at this; exact this
  have h1 : (h : ℤ) * (B.Gplus.apply (w₁, w₂)).1 = (h : ℤ) * u.1 := by
    unfold Basis2.apply Gplus at hw₁ ⊢
    dsimp only at hw₁ ⊢
    unfold det2 at hw₂
    linear_combination B.v₀.1 * hw₁ + (B.v₀.1 - B.wr) * hw₂ + u.1 * hdet'
  have h2 : (h : ℤ) * (B.Gplus.apply (w₁, w₂)).2 = (h : ℤ) * u.2 := by
    unfold Basis2.apply Gplus at hw₁ ⊢
    dsimp only at hw₁ ⊢
    unfold det2 at hw₂
    linear_combination B.v₀.2 * hw₁ + (B.v₀.2 - B.kr) * hw₂ + u.2 * hdet'
  have hu_eq : B.Gplus.apply (w₁, w₂) = u := by
    ext
    · exact mul_left_cancel₀ hh0 h1
    · exact mul_left_cancel₀ hh0 h2
  refine ⟨(w₁, w₂), hu_eq, fun w' hw' => ?_⟩
  have hinj := B.Gplus.apply_injective (by rw [B.Gplus_det]; exact hh0)
  exact hinj (hw'.trans hu_eq.symm)

/-- **Key Primitive Correspondence (Lemma C(b) & Lemma 4.7(3))**:
`G^+ w` is `L_κ`-primitive if and only if `w` is primitive (`gcd(w₁, w₂) = 1`),
completely independent of the basepoint `v₀`. -/
theorem isLatticePrimitive_Gplus_iff [NeZero h] (w : Vec2) :
    IsLatticePrimitive h (vecClass h B.v₀ B.hv₀) (B.Gplus.apply w) ↔ IsPrimitive w := by
  have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hinj := B.Gplus.apply_injective (by rw [B.Gplus_det]; exact hh0)
  have happ0 : B.Gplus.apply (0, 0) = (0, 0) := by unfold Basis2.apply; simp
  constructor
  · rintro ⟨_, hne0, hprim⟩
    unfold IsPrimitive
    let g : ℕ := Int.gcd w.1 w.2
    have hdvd1 : (g : ℤ) ∣ w.1 := Int.gcd_dvd_left w.1 w.2
    have hdvd2 : (g : ℤ) ∣ w.2 := Int.gcd_dvd_right w.1 w.2
    obtain ⟨a, ha⟩ := hdvd1
    obtain ⟨b, hb⟩ := hdvd2
    have hmul : B.Gplus.apply w = ((g : ℤ) * (B.Gplus.apply (a, b)).1, (g : ℤ) * (B.Gplus.apply (a, b)).2) := by
      rw [← B.Gplus.apply_smul]
      congr 1
      ext <;> dsimp <;> linarith
    have habs : |(g : ℤ)| = 1 := hprim (g : ℤ) (B.Gplus.apply (a, b)) (B.Gplus_mem_classLattice _) hmul
    rw [abs_of_nonneg (Nat.cast_nonneg g)] at habs
    exact_mod_cast habs
  · intro hw
    refine ⟨B.Gplus_mem_classLattice w, ?_, ?_⟩
    · intro h0
      have hw0 : w = (0, 0) := hinj (h0.trans happ0.symm)
      rw [hw0] at hw
      simp [IsPrimitive] at hw
    · intro j u' hu' heq
      obtain ⟨w', hw', _⟩ := B.exists_Gplus_eq_of_mem_classLattice hu'
      rw [← hw', ← B.Gplus.apply_smul] at heq
      have hweq : w = (j * w'.1, j * w'.2) := hinj heq
      have hj1 : j ∣ w.1 := ⟨w'.1, congrArg Prod.fst hweq⟩
      have hj2 : j ∣ w.2 := ⟨w'.2, congrArg Prod.snd hweq⟩
      have hjdvd : j.natAbs ∣ Int.gcd w.1 w.2 :=
        Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hj1) (Int.natAbs_dvd_natAbs.mpr hj2)
      rw [hw] at hjdvd
      have habs1 : j.natAbs = 1 := Nat.eq_one_of_dvd_one hjdvd
      rw [← Int.natCast_natAbs, habs1]
      norm_num

/-- Real linear functional `τ_+(w) = w₁ + r_+ w₂`. -/
noncomputable def tauPlus (w : Vec2) : ℝ := (w.1 : ℝ) + B.rPlus * (w.2 : ℝ)

/-- Lemma 4.7(1): real coordinate identities for `G^+ w`. -/
lemma Gplus_fst_real (w : Vec2) :
    ((B.Gplus.apply w).1 : ℝ) = (B.v₀.1 : ℝ) * B.tauPlus w := by
  unfold Gplus Basis2.apply tauPlus rPlus rTilde
  dsimp only
  have hx : (B.v₀.1 : ℝ) ≠ 0 := by
    exact_mod_cast (show B.v₀.1 ≠ 0 by linarith [B.hv₀.2.2.2])
  push_cast
  field_simp [hx]

lemma Gplus_snd_real (w : Vec2) :
    ((B.Gplus.apply w).2 : ℝ) =
      (B.v₀.2 : ℝ) * B.tauPlus w + (h : ℝ) * (w.2 : ℝ) / (B.v₀.1 : ℝ) := by
  unfold Gplus Basis2.apply tauPlus rPlus rTilde
  dsimp only
  have hx : (B.v₀.1 : ℝ) ≠ 0 := by
    exact_mod_cast (show B.v₀.1 ≠ 0 by linarith [B.hv₀.2.2.2])
  have hdetZ : B.v₀.1 * B.kr - B.wr * B.v₀.2 = -(h : ℤ) := by
    have h1 := B.Gh_det
    unfold Gh Basis2.det at h1
    exact h1
  have hdetR : (B.v₀.1 : ℝ) * (B.kr : ℝ) - (B.wr : ℝ) * (B.v₀.2 : ℝ) = -(h : ℝ) := by
    exact_mod_cast hdetZ
  push_cast
  field_simp [hx]
  linear_combination -(w.2 : ℝ) * hdetR

/-- Lemma 4.7(4): phase formula `(G^+ ŵ)₁ / (G^+ w)₁ = τ_+(ŵ) / τ_+(w)`. -/
lemma Gplus_phase_ratio {w w_hat : Vec2} (htau : B.tauPlus w ≠ 0) :
    ((B.Gplus.apply w_hat).1 : ℝ) / ((B.Gplus.apply w).1 : ℝ) =
      B.tauPlus w_hat / B.tauPlus w := by
  have hx : (B.v₀.1 : ℝ) ≠ 0 := by
    exact_mod_cast (show B.v₀.1 ≠ 0 by linarith [B.hv₀.2.2.2])
  rw [B.Gplus_fst_real, B.Gplus_fst_real]
  field_simp [hx, htau]

/-- Lemma 4.7(5): for prime `p ∤ h`, `p ∣ (G^+ w)₁` iff `w` lies on the mod-`p` line
`x w₁ + (x - w_r) w₂ ≡ 0 (mod p)`, which is nondegenerate since `det G^+ = h ≢ 0 (mod p)`. -/
lemma prime_dvd_Gplus_fst_iff {p : ℕ} (w : Vec2) :
    (p : ℤ) ∣ (B.Gplus.apply w).1 ↔
      ((B.v₀.1 : ZMod p) * (w.1 : ZMod p) + ((B.v₀.1 - B.wr : ℤ) : ZMod p) * (w.2 : ZMod p) = 0) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold Gplus Basis2.apply
  dsimp only
  push_cast
  rfl

lemma Gplus_line_nondegenerate {p : ℕ} (_hp : p.Prime) (hndvd : ¬ p ∣ h) :
    (B.v₀.1 : ZMod p) ≠ 0 ∨ ((B.v₀.1 - B.wr : ℤ) : ZMod p) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  have hdet0 : ((B.Gplus.det : ℤ) : ZMod p) = 0 := by
    unfold Gplus Basis2.det
    dsimp only
    have h1 : (B.v₀.1 : ZMod p) = 0 := hboth.1
    have h2 : ((B.v₀.1 - B.wr : ℤ) : ZMod p) = 0 := hboth.2
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, h1, h2]
    ring
  rw [B.Gplus_det] at hdet0
  have hdvd : p ∣ h := (ZMod.natCast_eq_zero_iff h p).mp (by simpa using hdet0)
  exact hndvd hdvd

end ReflectedBasis

end GoldbachE9
