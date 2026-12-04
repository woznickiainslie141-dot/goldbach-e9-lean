import GoldbachE9.Parameters
import GoldbachE9.Statement
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Reduction.BilinearSplit
import GoldbachE9.MinorArc.Lattice
import GoldbachE9.MinorArc.PathMesh
import GoldbachE9.MinorArc.Lifetimes
import GoldbachE9.MinorArc.Unlink
import GoldbachE9.MinorArc.Interpolation
import GoldbachE9.MinorArc.RootAverage
import GoldbachE9.MinorArc.PrimeLifetimeModel
import GoldbachE9.MinorArc.TransferOperator
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Good-State Predicates, Vertical Phase Slices, Continuous Model Space, and Single-Step Operator Norms

Submodule of the Minor-Arc Per-Box Engine (`final-paper.md` §§2–3):
- Canonical projective lines, reflected physical phase `physPhase`, concrete good-state predicates
  `isGoodPhase` / `isGoodPhysState`, bad-phase measure bound, and finite vertical slice points.
- Smooth compactly supported Fourier inversion & tail decay (`smooth_fourier_inversion_l1_tail`).
- Continuous prime-lifetime model space (`ModelState`, `modelMeasure`, `modelKernelBlock`,
  `modelKernelFull`) and single-step operator norm bounds (`model_step_crude_norm_le`,
  `model_step_norm_le_L_neg_E1`).
-/

set_option Elab.async false

open scoped BigOperators Classical ENNReal FourierTransform
open Finset Filter Topology MeasureTheory

namespace GoldbachE9

/-! ## Section 2: Canonical Projective Lines, Physical Phase, Good-State Predicates & Vertical Slices -/

section GoodStatesAndPhase

/-! ### 2.1 Canonical Projective Lines `CanProjLine p := Option (ZMod p)` -/

/-- Canonical representation of `ℙ¹(ℤ/pℤ)`: `none` is the line `w₁ ≡ 0 (mod p)`,
and `some m` is the line `m * w₁ + w₂ ≡ 0 (mod p)`. Automatic `Fintype` and `DecidableEq`. -/
abbrev CanProjLine (p : ℕ) := Option (ZMod p)

/-- Convert a canonical projective line to `Lifetimes.ProjLine p`. -/
def CanProjLine.toProjLine {p : ℕ} (hp : p.Prime) (ℓ : CanProjLine p) : ProjLine p :=
  haveI : Fact p.Prime := ⟨hp⟩
  match ℓ with
  | none => ⟨1, 0, Or.inl one_ne_zero⟩
  | some m => ⟨m, 1, Or.inr one_ne_zero⟩

/-- The canonical mod-`p` projective line spanned by `w ∈ ℤ²`. -/
noncomputable def lineOfVec (p : ℕ) (w : Vec2) : CanProjLine p :=
  if (w.1 : ZMod p) = 0 then none else some (-(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹)

lemma primitive_not_both_zero_mod {p : ℕ} (hp : p.Prime) {w : Vec2} (hw : IsPrimitive w) :
    (w.1 : ZMod p) ≠ 0 ∨ (w.2 : ZMod p) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  have hd1 : (p : ℤ) ∣ w.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd w.1 p).mp hboth.1
  have hd2 : (p : ℤ) ∣ w.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd w.2 p).mp hboth.2
  have hg : p ∣ Int.gcd w.1 w.2 :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
  rw [hw] at hg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hg)

lemma lineOfVec_mem {p : ℕ} (hp : p.Prime) (w : Vec2) :
    ((lineOfVec p w).toProjLine hp).mem w := by
  have : Fact p.Prime := ⟨hp⟩
  unfold lineOfVec
  by_cases h1 : (w.1 : ZMod p) = 0
  · simp only [h1, ↓reduceIte, CanProjLine.toProjLine, ProjLine.mem, one_mul, zero_mul, add_zero]
  · simp only [h1, ↓reduceIte, CanProjLine.toProjLine, ProjLine.mem, one_mul]
    calc (-(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w.1 : ZMod p) + (w.2 : ZMod p)
        = -(w.2 : ZMod p) * ((w.1 : ZMod p)⁻¹ * (w.1 : ZMod p)) + (w.2 : ZMod p) := by ring
      _ = -(w.2 : ZMod p) * 1 + (w.2 : ZMod p) := by rw [inv_mul_cancel₀ h1]
      _ = 0 := by ring

lemma mem_toProjLine_iff_eq_lineOfVec {p : ℕ} (hp : p.Prime) (ℓ : CanProjLine p)
    {w : Vec2} (hw : IsPrimitive w) :
    (ℓ.toProjLine hp).mem w ↔ ℓ = lineOfVec p w := by
  have : Fact p.Prime := ⟨hp⟩
  have hprim := primitive_not_both_zero_mod hp hw
  cases ℓ with
  | none =>
    simp only [CanProjLine.toProjLine, ProjLine.mem, one_mul, zero_mul, add_zero, lineOfVec]
    constructor
    · intro h1; simp [h1]
    · intro h; by_contra h1; simp [h1] at h
  | some m =>
    simp only [CanProjLine.toProjLine, ProjLine.mem, one_mul, lineOfVec]
    constructor
    · intro hm
      have h1 : (w.1 : ZMod p) ≠ 0 := by
        intro h1
        rw [h1, mul_zero, zero_add] at hm
        exact hprim.elim (fun h => h h1) (fun h => h hm)
      simp only [h1, ↓reduceIte, Option.some.injEq]
      have hm' : m * (w.1 : ZMod p) = -(w.2 : ZMod p) := eq_neg_of_add_eq_zero_left hm
      calc m = m * (w.1 : ZMod p) * (w.1 : ZMod p)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ h1, mul_one]
        _ = -(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹ := by rw [hm']
    · intro h
      by_cases h1 : (w.1 : ZMod p) = 0
      · simp [h1] at h
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h
        rw [h]
        calc (-(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w.1 : ZMod p) + (w.2 : ZMod p)
            = -(w.2 : ZMod p) * ((w.1 : ZMod p)⁻¹ * (w.1 : ZMod p)) + (w.2 : ZMod p) := by ring
          _ = 0 := by rw [inv_mul_cancel₀ h1]; ring

lemma lineOfVec_eq_iff_dvd_det2 {p : ℕ} (hp : p.Prime) {w w' : Vec2}
    (hw : IsPrimitive w) (hw' : IsPrimitive w') :
    lineOfVec p w = lineOfVec p w' ↔ (p : ℤ) ∣ det2 w w' := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← mem_toProjLine_iff_eq_lineOfVec hp (lineOfVec p w) hw',
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold det2 lineOfVec
  push_cast
  have hprim := primitive_not_both_zero_mod hp hw
  by_cases h1 : (w.1 : ZMod p) = 0
  · have h2 : (w.2 : ZMod p) ≠ 0 := hprim.resolve_left (not_not.mpr h1)
    simp only [h1, ↓reduceIte, CanProjLine.toProjLine, ProjLine.mem, one_mul, zero_mul, add_zero,
      zero_sub, neg_eq_zero]
    constructor
    · intro hw'1; rw [hw'1, mul_zero]
    · intro hmul; exact (mul_eq_zero.mp hmul).resolve_left h2
  · simp only [h1, ↓reduceIte, CanProjLine.toProjLine, ProjLine.mem, one_mul]
    constructor
    · intro hmem
      have hmul : (w.1 : ZMod p) * ((-(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w'.1 : ZMod p) + (w'.2 : ZMod p)) = 0 := by
        rw [hmem, mul_zero]
      have hsimp : (w.1 : ZMod p) * ((-(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w'.1 : ZMod p) + (w'.2 : ZMod p)) =
          (w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p) := by
        calc _ = -((w.1 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w.2 : ZMod p) * (w'.1 : ZMod p) +
                  (w.1 : ZMod p) * (w'.2 : ZMod p) := by ring
          _ = (w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p) := by
              rw [mul_inv_cancel₀ h1]; ring
      rw [← hsimp]; exact hmul
    · intro hdet
      have hmul : (w.1 : ZMod p) * ((-(w.2 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w'.1 : ZMod p) + (w'.2 : ZMod p)) = 0 := by
        calc _ = -((w.1 : ZMod p) * (w.1 : ZMod p)⁻¹) * (w.2 : ZMod p) * (w'.1 : ZMod p) +
                  (w.1 : ZMod p) * (w'.2 : ZMod p) := by ring
          _ = (w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p) := by
              rw [mul_inv_cancel₀ h1]; ring
          _ = 0 := hdet
      exact (mul_eq_zero.mp hmul).resolve_left h1

/-- For any reflected basis `B` and prime `p ∤ h`, if `p ∣ (G^+ w)₁`, then `p ∣ (G^+ w')₁`
iff `lineOfVec p w = lineOfVec p w'` (equivalently `p ∣ det2 w w'`). -/
lemma prime_dvd_Gplus_fst_iff_lineOfVec_eq {h p : ℕ} (B : ReflectedBasis h)
    (hp : p.Prime) (hndvd : ¬ p ∣ h) {w w' : Vec2}
    (hw : IsPrimitive w) (hw' : IsPrimitive w') (hdvd : (p : ℤ) ∣ (B.Gplus.apply w).1) :
    (p : ℤ) ∣ (B.Gplus.apply w').1 ↔ lineOfVec p w = lineOfVec p w' := by
  have : Fact p.Prime := ⟨hp⟩
  rw [lineOfVec_eq_iff_dvd_det2 hp hw hw', B.prime_dvd_Gplus_fst_iff,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hw_mem := (B.prime_dvd_Gplus_fst_iff w).mp hdvd
  have hnondeg := B.Gplus_line_nondegenerate hp hndvd
  set a : ZMod p := (B.v₀.1 : ZMod p)
  set b : ZMod p := ((B.v₀.1 - B.wr : ℤ) : ZMod p)
  unfold det2; push_cast
  constructor
  · intro hw'_mem
    have h1 : a * ((w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p)) = 0 := by
      calc a * ((w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p))
          = (w'.2 : ZMod p) * (a * (w.1 : ZMod p) + b * (w.2 : ZMod p)) -
            (w.2 : ZMod p) * (a * (w'.1 : ZMod p) + b * (w'.2 : ZMod p)) := by ring
        _ = 0 := by rw [hw_mem, hw'_mem]; ring
    have h2 : b * ((w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p)) = 0 := by
      calc b * ((w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p))
          = (w.1 : ZMod p) * (a * (w'.1 : ZMod p) + b * (w'.2 : ZMod p)) -
            (w'.1 : ZMod p) * (a * (w.1 : ZMod p) + b * (w.2 : ZMod p)) := by ring
        _ = 0 := by rw [hw_mem, hw'_mem]; ring
    rcases hnondeg with ha | hb
    · exact (mul_eq_zero.mp h1).resolve_left ha
    · exact (mul_eq_zero.mp h2).resolve_left hb
  · intro hdet
    have h1 : (w.1 : ZMod p) * (a * (w'.1 : ZMod p) + b * (w'.2 : ZMod p)) = 0 := by
      calc (w.1 : ZMod p) * (a * (w'.1 : ZMod p) + b * (w'.2 : ZMod p))
          = (w'.1 : ZMod p) * (a * (w.1 : ZMod p) + b * (w.2 : ZMod p)) +
            b * ((w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p)) := by ring
        _ = 0 := by rw [hw_mem, hdet]; ring
    have h2 : (w.2 : ZMod p) * (a * (w'.1 : ZMod p) + b * (w'.2 : ZMod p)) = 0 := by
      calc (w.2 : ZMod p) * (a * (w'.1 : ZMod p) + b * (w'.2 : ZMod p))
          = (w'.2 : ZMod p) * (a * (w.1 : ZMod p) + b * (w.2 : ZMod p)) -
            a * ((w.1 : ZMod p) * (w'.2 : ZMod p) - (w.2 : ZMod p) * (w'.1 : ZMod p)) := by ring
        _ = 0 := by rw [hw_mem, hdet]; ring
    rcases primitive_not_both_zero_mod hp hw with hw1 | hw2
    · exact (mul_eq_zero.mp h1).resolve_left hw1
    · exact (mul_eq_zero.mp h2).resolve_left hw2

/-! ### 2.2 Canonical Reflected Physical Phase `physPhase` -/

/-- Canonical physical phase `r_+(u; κ) ∈ [0, 1)` of an `L_κ`-primitive vector `u ∈ L_κ`:
`Int.fract (u_hat.1 / u.1)` for any `u_hat ∈ L_κ` with `det2 u u_hat = h`. -/
noncomputable def physPhase (h : ℕ) (κ : ZMod h) (u : Vec2) : ℝ :=
  if hEx : ∃ u_hat : Vec2, u_hat ∈ classLattice h κ ∧ det2 u u_hat = (h : ℤ) then
    Int.fract ((hEx.choose.1 : ℝ) / (u.1 : ℝ))
  else 0

lemma physPhase_mem_Ico (h : ℕ) (κ : ZMod h) (u : Vec2) :
    physPhase h κ u ∈ Set.Ico (0 : ℝ) 1 := by
  unfold physPhase
  split_ifs
  · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · exact ⟨le_rfl, zero_lt_one⟩

/-- Canonicality of `physPhase`: for any `L_κ`-primitive vector `u` with `u.1 ≠ 0`,
`physPhase h κ u` equals `Int.fract (u_hat.1 / u.1)` for EVERY `u_hat ∈ L_κ` with `det2 u u_hat = h`. -/
lemma physPhase_eq_fract_of_det2 {h : ℕ} [NeZero h] {κ : ZMod h} {u u_hat : Vec2}
    (hu : IsLatticePrimitive h κ u) (hu1 : u.1 ≠ 0)
    (hu_hat : u_hat ∈ classLattice h κ) (hdet : det2 u u_hat = (h : ℤ)) :
    physPhase h κ u = Int.fract ((u_hat.1 : ℝ) / (u.1 : ℝ)) := by
  have hEx : ∃ v : Vec2, v ∈ classLattice h κ ∧ det2 u v = (h : ℤ) := ⟨u_hat, hu_hat, hdet⟩
  unfold physPhase
  simp only [hEx, ↓reduceDIte]
  set v := hEx.choose
  have hv_lat : v ∈ classLattice h κ := hEx.choose_spec.1
  have hv_det : det2 u v = (h : ℤ) := hEx.choose_spec.2
  -- Use the standard basis `M_κ = [[1, 0], [κ.val, h]]` of `L_κ` (det = `h`).
  let M : Basis2 := ⟨1, 0, (κ.val : ℤ), (h : ℤ)⟩
  have hM_det : M.det = (h : ℤ) := by unfold M Basis2.det; ring
  have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hM_iff : ∀ z : Vec2, z ∈ classLattice h κ ↔ ∃ w : Vec2, M.apply w = z := by
    intro z
    constructor
    · intro hz
      unfold classLattice at hz
      have hdvd : (h : ℤ) ∣ z.2 - (κ.val : ℤ) * z.1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hz, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(z.1, q), ?_⟩
      unfold M Basis2.apply
      ext <;> dsimp only <;> linarith
    · rintro ⟨w, rfl⟩
      change (((κ.val : ℤ) * w.1 + (h : ℤ) * w.2 : ℤ) : ZMod h) =
        κ * ((1 * w.1 + 0 * w.2 : ℤ) : ZMod h)
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
      ring
  obtain ⟨w, hw⟩ := (hM_iff u).mp hu.1
  have hw_prim : IsPrimitive w := by
    unfold IsPrimitive
    let g : ℕ := Int.gcd w.1 w.2
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left w.1 w.2
    obtain ⟨b, hb⟩ := Int.gcd_dvd_right w.1 w.2
    have hmul : u = ((g : ℤ) * (M.apply (a, b)).1, (g : ℤ) * (M.apply (a, b)).2) := by
      rw [← hw, ← M.apply_smul]
      congr 1; ext <;> dsimp <;> linarith
    have habs := hu.2.2 (g : ℤ) (M.apply (a, b)) ((hM_iff _).mpr ⟨(a, b), rfl⟩) hmul
    rw [abs_of_nonneg (Nat.cast_nonneg g)] at habs
    exact_mod_cast habs
  have hdiff_lat : (v.1 - u_hat.1, v.2 - u_hat.2) ∈ classLattice h κ := by
    change ((v.2 - u_hat.2 : ℤ) : ZMod h) = κ * ((v.1 - u_hat.1 : ℤ) : ZMod h)
    unfold classLattice at hv_lat hu_hat
    push_cast; rw [hv_lat, hu_hat]; ring
  obtain ⟨d, hd⟩ := (hM_iff _).mp hdiff_lat
  have hdet0 : det2 w d = 0 := by
    have h1 : M.det * det2 w d = det2 u (v.1 - u_hat.1, v.2 - u_hat.2) := by
      rw [← M.det2_apply, hw, hd]
    have h2 : det2 u (v.1 - u_hat.1, v.2 - u_hat.2) = det2 u v - det2 u u_hat := by
      unfold det2; dsimp only; ring
    rw [hM_det, h2, hv_det, hdet, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left hh0
  obtain ⟨w_hat, hbez⟩ := hw_prim.exists_bezout
  obtain ⟨m, hm⟩ := (det2_eq_iff_linear_comb hbez 0).mp hdet0
  have hd_eq : d = (m * w.1, m * w.2) := by simpa using hm
  have hv_fst : v.1 = u_hat.1 + m * u.1 := by
    have h1 : (M.apply d).1 = v.1 - u_hat.1 := congrArg Prod.fst hd
    rw [hd_eq, M.apply_smul, hw] at h1
    linarith
  have hu1R : (u.1 : ℝ) ≠ 0 := by exact_mod_cast hu1
  have hratio : (v.1 : ℝ) / (u.1 : ℝ) = (u_hat.1 : ℝ) / (u.1 : ℝ) + (m : ℝ) := by
    rw [hv_fst]; push_cast; field_simp [hu1R]
  rw [hratio, Int.fract_add_intCast]

/-- Exact invariance of `physPhase` under `ReflectedBasis.Gplus`:
`physPhase h (vecClass h B.v₀ B.hv₀) (B.Gplus.apply w) = Int.fract (rhoRatio w w_hat B.rTilde)`. -/
lemma physPhase_Gplus_eq {h : ℕ} [NeZero h] (B : ReflectedBasis h)
    {w w_hat : Vec2} (hw : IsPrimitive w) (hbez : det2 w w_hat = 1)
    (htau : tauPlusR B.rTilde w ≠ 0) :
    physPhase h (vecClass h B.v₀ B.hv₀) (B.Gplus.apply w) =
      Int.fract (rhoRatio w w_hat B.rTilde) := by
  have hu_prim : IsLatticePrimitive h (vecClass h B.v₀ B.hv₀) (B.Gplus.apply w) :=
    (B.isLatticePrimitive_Gplus_iff w).mpr hw
  have htau_eq : B.tauPlus w = tauPlusR B.rTilde w := rfl
  have hu1_ne : (B.Gplus.apply w).1 ≠ 0 := by
    intro h0
    have hR := B.Gplus_fst_real w
    rw [h0, Int.cast_zero, htau_eq] at hR
    have hx_ne : (B.v₀.1 : ℝ) ≠ 0 := by exact_mod_cast (show B.v₀.1 ≠ 0 by linarith [B.hv₀.2.2.2])
    exact (mul_ne_zero hx_ne htau) hR.symm
  have hdet : det2 (B.Gplus.apply w) (B.Gplus.apply w_hat) = (h : ℤ) := by
    rw [B.Gplus.det2_apply, B.Gplus_det, hbez, mul_one]
  rw [physPhase_eq_fract_of_det2 hu_prim hu1_ne (B.Gplus_mem_classLattice w_hat) hdet,
    B.Gplus_phase_ratio (by rwa [htau_eq])]
  rfl

/-- At the basepoint `v₀ = G^+ (1, 0)`, `physPhase` equals `B.rPlus = 1 - B.rTilde`. -/
lemma physPhase_basepoint_eq {h : ℕ} [NeZero h] (B : ReflectedBasis h) :
    physPhase h (vecClass h B.v₀ B.hv₀) B.v₀ = B.rPlus := by
  have h1 := physPhase_Gplus_eq B (w := (1, 0)) (w_hat := (0, 1))
    (by unfold IsPrimitive; decide) (by unfold det2; decide)
    (by unfold tauPlusR; norm_num)
  rw [B.Gplus_e1] at h1
  rw [h1]
  have hrho : rhoRatio (1, 0) (0, 1) B.rTilde = B.rPlus := by
    unfold rhoRatio tauPlusR ReflectedBasis.rPlus
    norm_num
  rw [hrho]
  have ⟨hlo, hhi⟩ := B.rPlus_mem_Ioo
  exact Int.fract_eq_self.mpr ⟨hlo.le, hhi⟩

/-! ### 2.3 Concrete Good-State Predicate `isGoodPhase` & `isGoodPhysState` -/

/-- Set of co-divisors `d = c / b` obtained by removing one prime per window from `c`. -/
def D_set_of {k : ℕ} (c : Fin k → Finset ℕ) : Finset ℕ :=
  (Fintype.piFinset c).image fun b_vec => tupleProd fun i => (c i).erase (b_vec i)

lemma card_D_set_of_le {k : ℕ} {J : Fin k → ℕ} {c : Fin k → Finset ℕ}
    (hc : ∀ i, (c i).card = J i + 1) :
    (D_set_of c).card ≤ shimProd J := by
  unfold D_set_of shimProd
  calc ((Fintype.piFinset c).image _).card
      ≤ (Fintype.piFinset c).card := Finset.card_image_le
    _ = ∏ i : Fin k, (c i).card := Fintype.card_piFinset c
    _ = ∏ i : Fin k, (J i + 1) := Finset.prod_congr rfl fun i _ => hc i

lemma D_set_of_ne_zero {k : ℕ} {P c : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime) (hc_sub : ∀ i, c i ⊆ P i) :
    ∀ d ∈ D_set_of c, d ≠ 0 := by
  intro d hd
  obtain ⟨b_vec, _, rfl⟩ := Finset.mem_image.mp hd
  unfold tupleProd
  exact (Finset.prod_pos fun i _ => Finset.prod_pos fun p hp =>
    (hP_prime i p (hc_sub i (Finset.mem_of_mem_erase hp))).pos).ne'

/-- Product set `DZ(c, I) = {d * ∏_{i ∈ I \ {i_*}} q_i}` for Good-State Test 2. -/
def DZ_of {k : ℕ} (P c : Fin k → Finset ℕ) (I : Finset (Fin k)) : Finset ℕ :=
  if hI : I.Nonempty then
    let J_rem := I.erase (I.max' hI)
    ((D_set_of c) ×ˢ Fintype.piFinset (fun i : J_rem => P i.1)).image
      fun x => x.1 * ∏ i : J_rem, x.2 i
  else ∅

lemma card_DZ_of_le {k : ℕ} (hk : 0 < k) {J : Fin k → ℕ} {P c : Fin k → Finset ℕ}
    (hc_card : ∀ i, (c i).card = J i + 1)
    (lam c_win : Fin k → ℝ) {c_max r_sep : ℝ} (hc_max : 0 ≤ c_max) (hr_sep : 1 < r_sep)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hc_nn : ∀ i, 0 ≤ c_win i) (hc_le : ∀ i, c_win i ≤ c_max)
    (hgeom : ∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩)
    (hP_card : ∀ i, ((P i).card : ℝ) ≤ Real.exp (c_win i * lam i))
    (I : Finset (Fin k)) (hI : I.Nonempty) :
    ((DZ_of P c I).card : ℝ) ≤
      (shimProd J : ℝ) * Real.exp ((c_max / (r_sep - 1)) * lam (I.max' hI)) := by
  unfold DZ_of
  simp only [hI, ↓reduceDIte]
  exact card_DZ_le_exp_sep hk (D_set_of c) (card_D_set_of_le hc_card) P lam c_win
    hc_max hr_sep hlam_nn hc_nn hc_le hgeom hP_card I hI

/-- Fresh-birth product set `T_f ∈ Tf_set_of P I = {∏_{i ∉ I} a_i : a_i ∈ P i}`. -/
def Tf_set_of {k : ℕ} (P : Fin k → Finset ℕ) (I : Finset (Fin k)) : Finset ℕ :=
  (Fintype.piFinset (fun i : (Finset.univ \ I : Finset (Fin k)) => P i.1)).image
    fun x => ∏ i, x i

lemma Tf_set_of_ne_zero {k : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime) (I : Finset (Fin k)) :
    ∀ T_f ∈ Tf_set_of P I, T_f ≠ 0 := by
  intro T_f hT
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
  exact (Finset.prod_pos fun i _ =>
    (hP_prime i.1 (x i) (Fintype.mem_piFinset.mp hx i)).pos).ne'

/-- Normalized prime-birth probability weight on `Tf_set_of P I`:
sums to `1` over `Tf_set_of P I` and dominates `∏_{i ∉ I} primeWeight (V_i i) (a_i)`. -/
noncomputable def w_Tf {k : ℕ} (P : Fin k → Finset ℕ) (V_i : Fin k → ℝ)
    (I : Finset (Fin k)) (T_f : ℕ) : ℝ :=
  ∑ x ∈ (Fintype.piFinset (fun i : (Finset.univ \ I : Finset (Fin k)) => P i.1)).filter
      (fun x => (∏ i, x i) = T_f),
    ∏ i, primeWeight (V_i i.1) (x i) / (∑ q ∈ P i.1, primeWeight (V_i i.1) q)

lemma primeWeight_nonneg' {V : ℝ} (hV : 0 ≤ V) (p : ℕ) :
    0 ≤ primeWeight V p := by
  unfold primeWeight; positivity

lemma w_Tf_nonneg {k : ℕ} {P : Fin k → Finset ℕ} {V_i : Fin k → ℝ}
    (hV_pos : ∀ i, 0 < V_i i) (I : Finset (Fin k)) (T_f : ℕ) :
    0 ≤ w_Tf P V_i I T_f := by
  unfold w_Tf
  refine Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => ?_
  exact div_nonneg (primeWeight_nonneg' (hV_pos i.1).le _)
    (Finset.sum_nonneg fun q _ => primeWeight_nonneg' (hV_pos i.1).le q)

lemma sum_primeWeight_pos {V : ℝ} (hV : 0 < V) {S : Finset ℕ} (hS : S.Nonempty) :
    0 < ∑ q ∈ S, primeWeight V q :=
  Finset.sum_pos (fun q _ => by unfold primeWeight; positivity) hS

lemma sum_primeWeight_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p)
    (hV_pos : 0 < ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) :
    ∑ q ∈ S, primeWeight (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) q ≤ 1 := by
  set V : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hrew : ∑ q ∈ S, primeWeight V q = (∑ q ∈ S, (1 : ℝ) / ((q : ℝ) + 1)) / V := by
    unfold primeWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [hrew, div_le_one hV_pos]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hS q hq
  exact one_div_le_one_div_of_le hq_pos (by linarith)

lemma sum_w_Tf_eq_one {k : ℕ} {P : Fin k → Finset ℕ} {V_i : Fin k → ℝ}
    (hV_pos : ∀ i, 0 < V_i i) (hP_ne : ∀ i, (P i).Nonempty) (I : Finset (Fin k)) :
    ∑ T_f ∈ Tf_set_of P I, w_Tf P V_i I T_f = 1 := by
  unfold w_Tf Tf_set_of
  rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
  rw [← Finset.prod_univ_sum (fun i : (Finset.univ \ I : Finset (Fin k)) => P i.1)
    (fun i p => primeWeight (V_i i.1) p / ∑ q ∈ P i.1, primeWeight (V_i i.1) q)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.sum_div, div_self (sum_primeWeight_pos (hV_pos i.1) (hP_ne i.1)).ne']

lemma primeWeight_prod_le_w_Tf {k : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hVi_pos : ∀ i, 0 < ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (I : Finset (Fin k))
    (x : (i : (Finset.univ \ I : Finset (Fin k))) → ℕ)
    (hx : x ∈ Fintype.piFinset (fun i : (Finset.univ \ I : Finset (Fin k)) => P i.1)) :
    let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    (∏ i : (Finset.univ \ I : Finset (Fin k)), primeWeight (V_i i.1) (x i)) ≤
      w_Tf P V_i I (∏ i, x i) := by
  intro V_i
  unfold w_Tf
  have hmem : x ∈ (Fintype.piFinset (fun i : (Finset.univ \ I : Finset (Fin k)) => P i.1)).filter
      (fun y => (∏ i, y i) = ∏ i, x i) :=
    Finset.mem_filter.mpr ⟨hx, rfl⟩
  have hterm_nn : ∀ y ∈ (Fintype.piFinset (fun i : (Finset.univ \ I : Finset (Fin k)) => P i.1)).filter
      (fun y => (∏ i, y i) = ∏ i, x i),
      0 ≤ ∏ i, primeWeight (V_i i.1) (y i) / (∑ q ∈ P i.1, primeWeight (V_i i.1) q) := fun y _ =>
    Finset.prod_nonneg fun i _ =>
      div_nonneg (primeWeight_nonneg' (hVi_pos i.1).le _)
        (Finset.sum_nonneg fun q _ => primeWeight_nonneg' (hVi_pos i.1).le q)
  calc ∏ i, primeWeight (V_i i.1) (x i)
      ≤ ∏ i, primeWeight (V_i i.1) (x i) / (∑ q ∈ P i.1, primeWeight (V_i i.1) q) := by
        refine Finset.prod_le_prod₀ (fun i _ => primeWeight_nonneg' (hVi_pos i.1).le _) fun i _ => ?_
        have hP_ne : (P i.1).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 := hVi_pos i.1; rw [hemp] at h0; simp at h0
        have hW_pos : 0 < ∑ q ∈ P i.1, primeWeight (V_i i.1) q :=
          sum_primeWeight_pos (hVi_pos i.1) hP_ne
        have hW_le1 : ∑ q ∈ P i.1, primeWeight (V_i i.1) q ≤ 1 :=
          sum_primeWeight_le_one (fun p hp => (hP_prime i.1 p hp).one_le) (hVi_pos i.1)
        exact le_div_iff₀ hW_pos |>.mpr (mul_le_of_le_one_right (primeWeight_nonneg' (hVi_pos i.1).le _) hW_le1)
    _ ≤ _ := Finset.single_le_sum hterm_nn hmem

/-- **Concrete Good-State Predicate on a Phase `r ∈ ℝ`**: combines Good-State Test 1
(for all co-divisors `d ∈ D_set_of c`) and Good-State Test 2 (for all nonempty `I ⊆ Fin k`). -/
def isGoodPhase {k : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ) (Y : ℝ)
    (c : Fin k → Finset ℕ) (r : ℝ) : Prop :=
  (∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) r) ∧
  (∀ (I : Finset (Fin k)) (hI : I.Nonempty),
    ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) r,
      w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4))

lemma isGoodPhase_add_int {k : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ) (Y : ℝ)
    (c : Fin k → Finset ℕ) (r : ℝ) (m : ℤ) :
    isGoodPhase P V_i lam Y c (r + (m : ℝ)) ↔ isGoodPhase P V_i lam Y c r := by
  have hcd_nat : ∀ (q : ℤ), circDist ((q : ℝ) * (r + (m : ℝ))) = circDist ((q : ℝ) * r) := fun q => by
    have hEq : (q : ℝ) * (r + (m : ℝ)) = (q : ℝ) * r + ((q * m : ℤ) : ℝ) := by push_cast; ring
    rw [hEq, circDist_add_int]
  unfold isGoodPhase GoodStateTest1 badTfSet
  refine and_congr ?_ ?_
  · refine forall₂_congr fun d _ => forall_congr' fun l => imp_congr_right fun _ =>
      imp_congr_right fun _ => ?_
    have hEq : (l : ℝ) * (d : ℝ) * (r + (m : ℝ)) = (((l * d : ℕ) : ℤ) : ℝ) * (r + (m : ℝ)) := by
      push_cast; ring
    have hEq2 : (l : ℝ) * (d : ℝ) * r = (((l * d : ℕ) : ℤ) : ℝ) * r := by push_cast; ring
    rw [hEq, hEq2, hcd_nat]
  · refine forall₂_congr fun I hI => ?_
    have hfilt :
        (Tf_set_of P I).filter (fun T_f : ℕ =>
          ∃ u ∈ DZ_of P c I, ∃ v ∈ DZ_of P c I, u ≠ v ∧
            circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * ((T_f : ℕ) : ℝ) * (r + (m : ℝ))) <
              100 * Real.exp (-lam (I.max' hI))) =
        (Tf_set_of P I).filter (fun T_f : ℕ =>
          ∃ u ∈ DZ_of P c I, ∃ v ∈ DZ_of P c I, u ≠ v ∧
            circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * ((T_f : ℕ) : ℝ) * r) <
              100 * Real.exp (-lam (I.max' hI))) := by
      ext T_f
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      refine exists_congr fun u => and_congr_right fun _ =>
        exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ => ?_
      have h1 : (((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * (r + (m : ℝ)) =
          (((((u : ℤ) - (v : ℤ)) * (T_f : ℤ) : ℤ) : ℝ)) * (r + (m : ℝ)) := by push_cast; ring
      have h2 : (((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * r =
          (((((u : ℤ) - (v : ℤ)) * (T_f : ℤ) : ℤ) : ℝ)) * r := by push_cast; ring
      rw [h1, h2, hcd_nat]
    rw [hfilt]

lemma isGoodPhase_fract {k : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ) (Y : ℝ)
    (c : Fin k → Finset ℕ) (r : ℝ) :
    isGoodPhase P V_i lam Y c (Int.fract r) ↔ isGoodPhase P V_i lam Y c r := by
  have hEq : r = Int.fract r + ((⌊r⌋ : ℤ) : ℝ) := by rw [Int.fract_add_floor]
  conv_rhs => rw [hEq]
  exact (isGoodPhase_add_int P V_i lam Y c (Int.fract r) ⌊r⌋).symm

/-- Concrete Good-State Predicate lifted to physical states `s : PhysState h P J A B₀`. -/
def isGoodPhysState {k h : ℕ} [NeZero h] (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (A B₀ : ℝ) (V_i lam : Fin k → ℝ) (Y : ℝ) (s : PhysState h P J A B₀) : Prop :=
  isGoodPhase P V_i lam Y s.val.2.2 (physPhase h (s.val.1 : ZMod h) s.val.2.1)

/-- Exact equivalence between `isGoodPhysState` at `G^+ w` and `isGoodPhase` at `rhoRatio w ŵ r̃`. -/
lemma isGoodPhysState_Gplus_iff {k h : ℕ} [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i lam : Fin k → ℝ) (Y : ℝ) (B : ReflectedBasis h)
    {w w_hat : Vec2} (hw : IsPrimitive w) (hbez : det2 w w_hat = 1)
    (htau : tauPlusR B.rTilde w ≠ 0)
    (s : PhysState h P J A B₀)
    (hs_cls : (s.val.1 : ZMod h) = vecClass h B.v₀ B.hv₀)
    (hs_u : s.val.2.1 = B.Gplus.apply w) :
    isGoodPhysState P J A B₀ V_i lam Y s ↔
      isGoodPhase P V_i lam Y s.val.2.2 (rhoRatio w w_hat B.rTilde) := by
  unfold isGoodPhysState
  rw [hs_cls, hs_u, physPhase_Gplus_eq B hw hbez htau, isGoodPhase_fract]

/-- Lebesgue measure bound on `{r ∈ [0, 1) | ¬ isGoodPhase P V_i lam Y c r}` via
`PrimeLifetimeModel.good_state_total_fail_measure_le`. -/
theorem volume_not_isGoodPhase_le {k : ℕ} (hk : 0 < k)
    {P c : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i lam c_win : Fin k → ℝ}
    {Y c_max r_sep : ℝ}
    (hY : 0 < Y) (hc_max : 0 ≤ c_max) (hr_sep : 1 + (8 / 3 : ℝ) * c_max < r_sep)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_ne : ∀ i, (P i).Nonempty)
    (hV_pos : ∀ i, 0 < V_i i)
    (hc_sub : ∀ i, c i ⊆ P i)
    (hc_card : ∀ i, (c i).card = J i + 1)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_ge : ∀ i : Fin k, lam ⟨0, hk⟩ ≤ lam i)
    (hc_nn : ∀ i, 0 ≤ c_win i) (hc_le : ∀ i, c_win i ≤ c_max)
    (hgeom : ∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩)
    (hP_card : ∀ i, ((P i).card : ℝ) ≤ Real.exp (c_win i * lam i)) :
    let γ_sep : ℝ := 3 / 4 - 2 * c_max / (r_sep - 1)
    let lam₁ : ℝ := lam ⟨0, hk⟩
    0 < γ_sep ∧
    volume {r ∈ Set.Ico (0 : ℝ) 1 | ¬ isGoodPhase P V_i lam Y c r} ≤
      ENNReal.ofReal
        (2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
          (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
  have hr1 : 1 < r_sep := by linarith
  have hmain := good_state_total_fail_measure_le (P_shim := shimProd J) hk
    (D_set_of c) (D_set_of_ne_zero hP_prime hc_sub) (card_D_set_of_le hc_card)
    hY lam hc_max hr_sep hlam_ge
    (Tf_set_of P) (DZ_of P c) (w_Tf P V_i)
    (fun I _ => Tf_set_of_ne_zero hP_prime I)
    (fun I _ T_f _ => w_Tf_nonneg hV_pos I T_f)
    (fun I _ => sum_w_Tf_eq_one hV_pos hP_ne I)
    (fun I hI => card_DZ_of_le hk hc_card lam c_win hc_max hr1 hlam_nn hc_nn hc_le hgeom hP_card I hI)
  refine ⟨hmain.1, ?_⟩
  have hset_eq :
      {r ∈ Set.Ico (0 : ℝ) 1 | ¬ isGoodPhase P V_i lam Y c r} =
      {r ∈ Set.Ico (0 : ℝ) 1 |
        ¬ (∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) r) ∨
        ∃ (I : Finset (Fin k)) (hI : I.Nonempty),
          Real.exp (-lam (I.max' hI) / 4) <
            ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) r, w_Tf P V_i I T_f} := by
    ext r
    simp only [Set.mem_ofPred_eq, isGoodPhase, not_and_or, not_forall, not_le]
  rw [hset_eq]
  exact hmain.2

/-! ### 2.4 Explicit Vertical Slices `Ξ` & Measurability for `isGoodPhase (rhoRatio w ŵ r̃)` -/

/-- Explicit algebraic preimage of `rhoRatio w w_hat r̃ = y` under `r̃ ↦ tauPlusR r̃ w_hat / tauPlusR r̃ w`. -/
noncomputable def rhoRatioInv (w w_hat : Vec2) (y : ℝ) : ℝ :=
  1 - (y * (w.1 : ℝ) - (w_hat.1 : ℝ)) / ((w_hat.2 : ℝ) - y * (w.2 : ℝ))

lemma rhoRatio_eq_iff_eq_rhoRatioInv {w w_hat : Vec2} (hbez : det2 w w_hat = 1)
    {r y : ℝ} (htau : tauPlusR r w ≠ 0) (heq : rhoRatio w w_hat r = y) :
    r = rhoRatioInv w w_hat y := by
  have hcross : (w_hat.1 : ℝ) + (1 - r) * (w_hat.2 : ℝ) = y * ((w.1 : ℝ) + (1 - r) * (w.2 : ℝ)) := by
    unfold rhoRatio tauPlusR at heq
    exact (div_eq_iff htau).mp heq
  have hlin : ((w_hat.2 : ℝ) - y * (w.2 : ℝ)) * (1 - r) = y * (w.1 : ℝ) - (w_hat.1 : ℝ) := by linarith
  have hden : (w_hat.2 : ℝ) - y * (w.2 : ℝ) ≠ 0 := by
    intro h0
    have hnum : y * (w.1 : ℝ) - (w_hat.1 : ℝ) = 0 := by rw [h0, zero_mul] at hlin; exact hlin.symm
    have hdetR : (w.1 : ℝ) * (w_hat.2 : ℝ) - (w.2 : ℝ) * (w_hat.1 : ℝ) = 1 := by
      unfold det2 at hbez; exact_mod_cast hbez
    have hzero : (w.1 : ℝ) * (w_hat.2 : ℝ) - (w.2 : ℝ) * (w_hat.1 : ℝ) = 0 := by
      linear_combination (w.1 : ℝ) * h0 + (w.2 : ℝ) * hnum
    linarith
  unfold rhoRatioInv
  have h1r : 1 - r = (y * (w.1 : ℝ) - (w_hat.1 : ℝ)) / ((w_hat.2 : ℝ) - y * (w.2 : ℝ)) :=
    eq_div_of_mul_eq hden (by linarith)
  linarith

/-- Explicit finite set of vertical slice points `r̃` where `circDist (q * rhoRatio w ŵ r̃) = δ`
can occur on an interval where `rhoRatio w ŵ r̃ ∈ [ρ_lo, ρ_hi]`. -/
noncomputable def circDistThresholdSlices (w w_hat : Vec2) (q : ℕ) (δ ρ_lo ρ_hi : ℝ) : Finset ℝ :=
  ((Finset.Icc ⌊(q : ℝ) * ρ_lo - δ - 1⌋ ⌈(q : ℝ) * ρ_hi + δ + 1⌉) ×ˢ
    ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ)).image fun ms =>
    rhoRatioInv w w_hat (((ms.1 : ℝ) + ms.2 * δ) / (q : ℝ))

lemma card_circDistThresholdSlices_le (w w_hat : Vec2) (q : ℕ) {δ ρ_lo ρ_hi : ℝ}
    (hδ : 0 ≤ δ) (hρ : ρ_lo ≤ ρ_hi) :
    ((circDistThresholdSlices w w_hat q δ ρ_lo ρ_hi).card : ℝ) ≤
      2 * ((q : ℝ) * (ρ_hi - ρ_lo) + 2 * δ + 5) := by
  unfold circDistThresholdSlices
  set a : ℤ := ⌊(q : ℝ) * ρ_lo - δ - 1⌋
  set b : ℤ := ⌈(q : ℝ) * ρ_hi + δ + 1⌉
  have ha_gt : (q : ℝ) * ρ_lo - δ - 2 < (a : ℝ) := by
    have := Int.sub_one_lt_floor ((q : ℝ) * ρ_lo - δ - 1); linarith
  have hb_lt : (b : ℝ) < (q : ℝ) * ρ_hi + δ + 2 := by
    have := Int.ceil_lt_add_one ((q : ℝ) * ρ_hi + δ + 1); linarith
  have hcard2 : ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ).card ≤ 2 := by
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hIcc_le : ((Finset.Icc a b).card : ℝ) ≤ (q : ℝ) * (ρ_hi - ρ_lo) + 2 * δ + 5 := by
    rw [Int.card_Icc]
    by_cases hab : a ≤ b
    · have hnn : 0 ≤ b + 1 - a := by omega
      have hto : (((b + 1 - a).toNat : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        have hZ : (((b + 1 - a).toNat : ℕ) : ℤ) = b + 1 - a := Int.toNat_of_nonneg hnn
        exact_mod_cast hZ
      rw [hto]; linarith
    · have h0 : (b + 1 - a).toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [h0, Nat.cast_zero]
      have : 0 ≤ (q : ℝ) * (ρ_hi - ρ_lo) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hρ)
      linarith
  calc (((Finset.Icc a b ×ˢ ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ)).image _).card : ℝ)
      ≤ ((Finset.Icc a b ×ˢ ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ)).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ = ((Finset.Icc a b).card : ℝ) * (({(-1 : ℝ), (1 : ℝ)} : Finset ℝ).card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
    _ ≤ ((q : ℝ) * (ρ_hi - ρ_lo) + 2 * δ + 5) * 2 :=
        mul_le_mul hIcc_le (by exact_mod_cast hcard2) (Nat.cast_nonneg _) (by
          have : 0 ≤ (q : ℝ) * (ρ_hi - ρ_lo) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hρ)
          linarith)
    _ = 2 * ((q : ℝ) * (ρ_hi - ρ_lo) + 2 * δ + 5) := by ring

/-- If `[r₁, r₂]` contains no point of `circDistThresholdSlices w w_hat q δ ρ_lo ρ_hi`,
and `tauPlusR r w > 0`, `rhoRatio w w_hat r ∈ [ρ_lo, ρ_hi]` throughout `[r₁, r₂]`, then the
predicate `circDist (q * rhoRatio w ŵ r) < δ` is constant on `[r₁, r₂]`. -/
lemma circDist_mul_rhoRatio_const_of_disjoint_slices {w w_hat : Vec2} (hbez : det2 w w_hat = 1)
    {q : ℕ} (hq : 0 < q) {δ ρ_lo ρ_hi r₁ r₂ : ℝ} (hδ : 0 ≤ δ) (hr : r₁ ≤ r₂)
    (htau : ∀ r ∈ Set.Icc r₁ r₂, 0 < tauPlusR r w)
    (hrho : ∀ r ∈ Set.Icc r₁ r₂, ρ_lo ≤ rhoRatio w w_hat r ∧ rhoRatio w w_hat r ≤ ρ_hi)
    (hdisj : ∀ x ∈ circDistThresholdSlices w w_hat q δ ρ_lo ρ_hi, x ∉ Set.Icc r₁ r₂) :
    (circDist ((q : ℝ) * rhoRatio w w_hat r₁) < δ) ↔
      (circDist ((q : ℝ) * rhoRatio w w_hat r₂) < δ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hcont_rho : ContinuousOn (rhoRatio w w_hat) (Set.Icc r₁ r₂) := by
    unfold rhoRatio tauPlusR
    refine ContinuousOn.div ?_ ?_ fun r hr_mem => (htau r hr_mem).ne'
    · exact continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
    · exact continuousOn_const.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc r₁ r₂ → b ∈ Set.Icc r₁ r₂ →
      circDist ((q : ℝ) * rhoRatio w w_hat a) < δ →
      ¬ (circDist ((q : ℝ) * rhoRatio w w_hat b) < δ) → False := by
    intro a b ha hb hlt hnot
    obtain ⟨m, hm⟩ := (circDist_lt_iff _ _).mp hlt
    have hge : δ ≤ |(q : ℝ) * rhoRatio w w_hat b - (m : ℝ)| := by
      have h1 : δ ≤ circDist ((q : ℝ) * rhoRatio w w_hat b) := not_lt.mp hnot
      exact le_trans h1 (circDist_le_abs_sub_int _ m)
    let g : ℝ → ℝ := fun r => (q : ℝ) * rhoRatio w w_hat r - (m : ℝ)
    have hg_cont : ContinuousOn g (Set.Icc r₁ r₂) :=
      (continuousOn_const.mul hcont_rho).sub continuousOn_const
    have ha_lt : -δ < g a ∧ g a < δ := abs_lt.mp hm
    have hb_ge : g b ≤ -δ ∨ δ ≤ g b := le_abs.mp hge |>.symm.imp (by intro h; linarith) (fun h => h)
    have hex : ∃ r_star ∈ Set.Icc r₁ r₂, ∃ s ∈ ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ), g r_star = s * δ := by
      rcases le_total a b with hab | hba
      · have hsub : Set.Icc a b ⊆ Set.Icc r₁ r₂ := Set.Icc_subset_Icc ha.1 hb.2
        rcases hb_ge with hble | hbge
        · have hmem : -δ ∈ Set.Icc (g b) (g a) := ⟨hble, ha_lt.1.le⟩
          obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Icc' hab (hg_cont.mono hsub) hmem
          exact ⟨r_star, hsub hr_mem, -1, by simp, by linarith⟩
        · have hmem : δ ∈ Set.Icc (g a) (g b) := ⟨ha_lt.2.le, hbge⟩
          obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Icc hab (hg_cont.mono hsub) hmem
          exact ⟨r_star, hsub hr_mem, 1, by simp, by linarith⟩
      · have hsub : Set.Icc b a ⊆ Set.Icc r₁ r₂ := Set.Icc_subset_Icc hb.1 ha.2
        rcases hb_ge with hble | hbge
        · have hmem : -δ ∈ Set.Icc (g b) (g a) := ⟨hble, ha_lt.1.le⟩
          obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Icc hba (hg_cont.mono hsub) hmem
          exact ⟨r_star, hsub hr_mem, -1, by simp, by linarith⟩
        · have hmem : δ ∈ Set.Icc (g a) (g b) := ⟨ha_lt.2.le, hbge⟩
          obtain ⟨r_star, hr_mem, hr_eq⟩ := intermediate_value_Icc' hba (hg_cont.mono hsub) hmem
          exact ⟨r_star, hsub hr_mem, 1, by simp, by linarith⟩
    obtain ⟨r_star, hr_star, s, hs_mem, hgs⟩ := hex
    have hs_abs : |s| ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
      rcases hs_mem with rfl | rfl <;> norm_num
    have hrho_star : rhoRatio w w_hat r_star = ((m : ℝ) + s * δ) / (q : ℝ) := by
      dsimp only [g] at hgs
      exact (eq_div_iff hq_pos.ne').mpr (by linarith)
    have hr_eq : r_star = rhoRatioInv w w_hat (((m : ℝ) + s * δ) / (q : ℝ)) :=
      rhoRatio_eq_iff_eq_rhoRatioInv hbez (htau r_star hr_star).ne' hrho_star
    have ⟨hlo_s, hhi_s⟩ := hrho r_star hr_star
    have hsδ : -δ ≤ s * δ ∧ s * δ ≤ δ := by
      rw [← abs_le, abs_mul, abs_of_nonneg hδ]
      exact (mul_le_mul_of_nonneg_right hs_abs hδ).trans_eq (one_mul δ)
    have hm_lo : ⌊(q : ℝ) * ρ_lo - δ - 1⌋ ≤ m := by
      have h1 : (q : ℝ) * ρ_lo - δ - 1 < (m : ℝ) := by
        have : (q : ℝ) * ρ_lo ≤ (q : ℝ) * rhoRatio w w_hat r_star := mul_le_mul_of_nonneg_left hlo_s hq_pos.le
        dsimp only [g] at hgs; linarith
      exact le_of_lt ((Int.floor_lt).mpr h1)
    have hm_hi : m ≤ ⌈(q : ℝ) * ρ_hi + δ + 1⌉ := by
      have h1 : (m : ℝ) < (q : ℝ) * ρ_hi + δ + 1 := by
        have : (q : ℝ) * rhoRatio w w_hat r_star ≤ (q : ℝ) * ρ_hi := mul_le_mul_of_nonneg_left hhi_s hq_pos.le
        dsimp only [g] at hgs; linarith
      exact le_of_lt ((Int.lt_ceil).mpr h1)
    have hmem_slice : r_star ∈ circDistThresholdSlices w w_hat q δ ρ_lo ρ_hi := by
      rw [hr_eq]
      unfold circDistThresholdSlices
      exact Finset.mem_image.mpr ⟨(m, s), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, hs_mem⟩, rfl⟩
    exact hdisj r_star hmem_slice hr_star
  constructor
  · intro h1; by_contra h2
    exact haux (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) h1 h2
  · intro h2; by_contra h1
    exact haux (Set.right_mem_Icc.mpr hr) (Set.left_mem_Icc.mpr hr) h2 h1

/-- Universal range center for `rhoRatio w w_hat` on `{r ∈ [0, 1] | tauPlusR r w ∈ [1/16, 16]}`:
any two points in this set satisfy `|rhoRatio r - rhoRatio r₀| ≤ 256`. -/
noncomputable def rhoCenterOnActive (w w_hat : Vec2) : ℝ :=
  if hEx : ∃ r₀ ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) / 16 ≤ tauPlusR r₀ w ∧ tauPlusR r₀ w ≤ 16 then
    rhoRatio w w_hat hEx.choose
  else 0

lemma rhoRatio_mem_center_Icc {w w_hat : Vec2} (hbez : det2 w w_hat = 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (htau_lo : (1 : ℝ) / 16 ≤ tauPlusR r w) (htau_hi : tauPlusR r w ≤ 16) :
    rhoCenterOnActive w w_hat - 256 ≤ rhoRatio w w_hat r ∧
      rhoRatio w w_hat r ≤ rhoCenterOnActive w w_hat + 256 := by
  have hEx : ∃ r₀ ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) / 16 ≤ tauPlusR r₀ w ∧ tauPlusR r₀ w ≤ 16 :=
    ⟨r, hr, htau_lo, htau_hi⟩
  unfold rhoCenterOnActive
  simp only [hEx, ↓reduceDIte]
  set r₀ := hEx.choose
  have hr₀_mem : r₀ ∈ Set.Icc (0 : ℝ) 1 := hEx.choose_spec.1
  have hr₀_lo : (1 : ℝ) / 16 ≤ tauPlusR r₀ w := hEx.choose_spec.2.1
  have hseg_tau : ∀ t ∈ Set.uIcc r₀ r, (1 : ℝ) / 16 ≤ tauPlusR t w := by
    intro t ht
    rcases le_total r₀ r with hle | hle
    · rw [Set.uIcc_of_le hle] at ht
      by_cases h0 : r = r₀
      · subst h0; have : t = r₀ := le_antisymm ht.2 ht.1; subst this; exact hr₀_lo
      · have hpos : 0 < r - r₀ := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm h0))
        let θ : ℝ := (t - r₀) / (r - r₀)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith [ht.2])
        have hcomb : tauPlusR t w = (1 - θ) * tauPlusR r₀ w + θ * tauPlusR r w := by
          unfold tauPlusR; dsimp only [θ]; field_simp [hpos.ne']; ring
        rw [hcomb]; nlinarith
    · rw [Set.uIcc_of_ge hle] at ht
      by_cases h0 : r₀ = r
      · subst h0; have : t = r₀ := le_antisymm ht.2 ht.1; subst this; exact hr₀_lo
      · have hpos : 0 < r₀ - r := sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm h0))
        let θ : ℝ := (t - r) / (r₀ - r)
        have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hpos.le
        have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith [ht.2])
        have hcomb : tauPlusR t w = (1 - θ) * tauPlusR r w + θ * tauPlusR r₀ w := by
          unfold tauPlusR; dsimp only [θ]; field_simp [hpos.ne']; ring
        rw [hcomb]; nlinarith
  have hderiv : ∀ t ∈ Set.uIcc r₀ r,
      HasDerivWithinAt (rhoRatio w w_hat) (-1 / (tauPlusR t w) ^ 2) (Set.uIcc r₀ r) t ∧
      ‖(-1 / (tauPlusR t w) ^ 2 : ℝ)‖ ≤ 256 := by
    intro t ht
    have ht_lo := hseg_tau t ht
    have ht_ne : tauPlusR t w ≠ 0 := by linarith
    refine ⟨(hasDerivAt_rhoRatio hbez ht_ne).hasDerivWithinAt, ?_⟩
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_ne_zero ht_ne),
      div_le_iff₀ (sq_pos_of_ne_zero ht_ne)]
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2)
    (convex_uIcc r₀ r) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdist1 : |r - r₀| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hr₀_mem.1, hr₀_mem.2]
  have habs256 : |rhoRatio w w_hat r - rhoRatio w w_hat r₀| ≤ 256 :=
    le_trans hmvt (by nlinarith)
  rw [abs_le] at habs256
  constructor <;> linarith

/-- Complete finite set of vertical slice points `Ξ(w, c)` in `ℝ` off which
`isGoodPhase P V_i lam Y c (rhoRatio w ŵ r̃)` is constant on every subinterval of
`{r̃ ∈ [0, 1] | tauPlusR r̃ w ∈ [1/16, 16]}`. -/
noncomputable def goodPhaseSlicePoints {k : ℕ} (P : Fin k → Finset ℕ) (lam : Fin k → ℝ) (Y : ℝ)
    (w w_hat : Vec2) (c : Fin k → Finset ℕ) : Finset ℝ :=
  let ρ₀ := rhoCenterOnActive w w_hat
  let ρ_lo := ρ₀ - 256
  let ρ_hi := ρ₀ + 256
  let test1Slices : Finset ℝ :=
    ((D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊).biUnion fun dl =>
      circDistThresholdSlices w w_hat (dl.2 * dl.1) (Y ^ (-7 / 10 : ℝ)) ρ_lo ρ_hi
  let test2Slices : Finset ℝ :=
    (Finset.univ.filter Finset.Nonempty).biUnion fun I =>
      if hI : I.Nonempty then
        let lam_s := lam (I.max' hI)
        ((Tf_set_of P I) ×ˢ ((DZ_of P c I) ×ˢ (DZ_of P c I))).biUnion fun tuv =>
          if tuv.2.1 ≠ tuv.2.2 then
            circDistThresholdSlices w w_hat
              (((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs * tuv.1)
              (100 * Real.exp (-lam_s)) ρ_lo ρ_hi
          else ∅
      else ∅
  test1Slices ∪ test2Slices

/-- Off `goodPhaseSlicePoints`, `isGoodPhase (rhoRatio w ŵ r̃)` is constant on any interval
`[r₁, r₂] ⊆ [0, 1]` where `tauPlusR r̃ w ∈ [1/16, 16]`. -/
lemma circDist_mul_rhoRatio_ne_of_disjoint_slices {w w_hat : Vec2} (hbez : det2 w w_hat = 1)
    {q : ℕ} (hq : 0 < q) {δ ρ_lo ρ_hi r₁ r₂ : ℝ} (hδ : 0 ≤ δ)
    (htau : ∀ r ∈ Set.Icc r₁ r₂, 0 < tauPlusR r w)
    (hrho : ∀ r ∈ Set.Icc r₁ r₂, ρ_lo ≤ rhoRatio w w_hat r ∧ rhoRatio w w_hat r ≤ ρ_hi)
    (hdisj : ∀ x ∈ circDistThresholdSlices w w_hat q δ ρ_lo ρ_hi, x ∉ Set.Icc r₁ r₂)
    {r : ℝ} (hr : r ∈ Set.Icc r₁ r₂) :
    circDist ((q : ℝ) * rhoRatio w w_hat r) ≠ δ := by
  intro heq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set m : ℤ := round ((q : ℝ) * rhoRatio w w_hat r)
  have habs : |(q : ℝ) * rhoRatio w w_hat r - (m : ℝ)| = δ := heq
  have hs_ex : ∃ s ∈ ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ),
      (q : ℝ) * rhoRatio w w_hat r - (m : ℝ) = s * δ := by
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  obtain ⟨s, hs_mem, hgs⟩ := hs_ex
  have hs_abs : |s| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_mem with rfl | rfl <;> norm_num
  have hsδ : -δ ≤ s * δ ∧ s * δ ≤ δ := by
    rw [← abs_le, abs_mul, abs_of_nonneg hδ]
    exact (mul_le_mul_of_nonneg_right hs_abs hδ).trans_eq (one_mul δ)
  have hrho_eq : rhoRatio w w_hat r = ((m : ℝ) + s * δ) / (q : ℝ) :=
    (eq_div_iff hq_pos.ne').mpr (by linarith)
  have hr_eq : r = rhoRatioInv w w_hat (((m : ℝ) + s * δ) / (q : ℝ)) :=
    rhoRatio_eq_iff_eq_rhoRatioInv hbez (htau r hr).ne' hrho_eq
  have ⟨hlo_s, hhi_s⟩ := hrho r hr
  have hm_lo : ⌊(q : ℝ) * ρ_lo - δ - 1⌋ ≤ m := by
    have h1 : (q : ℝ) * ρ_lo - δ - 1 < (m : ℝ) := by
      have : (q : ℝ) * ρ_lo ≤ (q : ℝ) * rhoRatio w w_hat r := mul_le_mul_of_nonneg_left hlo_s hq_pos.le
      linarith
    exact le_of_lt ((Int.floor_lt).mpr h1)
  have hm_hi : m ≤ ⌈(q : ℝ) * ρ_hi + δ + 1⌉ := by
    have h1 : (m : ℝ) < (q : ℝ) * ρ_hi + δ + 1 := by
      have : (q : ℝ) * rhoRatio w w_hat r ≤ (q : ℝ) * ρ_hi := mul_le_mul_of_nonneg_left hhi_s hq_pos.le
      linarith
    exact le_of_lt ((Int.lt_ceil).mpr h1)
  have hmem_slice : r ∈ circDistThresholdSlices w w_hat q δ ρ_lo ρ_hi := by
    rw [hr_eq]
    unfold circDistThresholdSlices
    exact Finset.mem_image.mpr ⟨(m, s), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, hs_mem⟩, rfl⟩
  exact hdisj r hmem_slice hr

lemma isGoodPhase_rhoRatio_const_of_disjoint_slices {k : ℕ}
    {P c : Fin k → Finset ℕ} (V_i lam : Fin k → ℝ) {Y : ℝ} (hY : 0 < Y)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime) (hc_sub : ∀ i, c i ⊆ P i)
    {w w_hat : Vec2} (hbez : det2 w w_hat = 1)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (hsub01 : Set.Icc r₁ r₂ ⊆ Set.Icc (0 : ℝ) 1)
    (htau : ∀ r ∈ Set.Icc r₁ r₂, (1 : ℝ) / 16 ≤ tauPlusR r w ∧ tauPlusR r w ≤ 16)
    (hdisj : ∀ x ∈ goodPhaseSlicePoints P lam Y w w_hat c, x ∉ Set.Icc r₁ r₂) :
    isGoodPhase P V_i lam Y c (rhoRatio w w_hat r₁) ↔
      isGoodPhase P V_i lam Y c (rhoRatio w w_hat r₂) := by
  have htau_pos : ∀ r ∈ Set.Icc r₁ r₂, 0 < tauPlusR r w := fun r hr_m => by linarith [(htau r hr_m).1]
  have hrho_bd : ∀ r ∈ Set.Icc r₁ r₂,
      rhoCenterOnActive w w_hat - 256 ≤ rhoRatio w w_hat r ∧
        rhoRatio w w_hat r ≤ rhoCenterOnActive w w_hat + 256 := fun r hr_m =>
    rhoRatio_mem_center_Icc hbez (hsub01 hr_m) (htau r hr_m).1 (htau r hr_m).2
  have htest1 : (∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) (rhoRatio w w_hat r₁)) ↔
      (∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) (rhoRatio w w_hat r₂)) := by
    refine forall₂_congr fun d hd => forall_congr' fun l => imp_congr_right fun hl1 =>
      imp_congr_right fun hl_le => ?_
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (D_set_of_ne_zero hP_prime hc_sub d hd)
    have hq_pos : 0 < l * d := Nat.mul_pos hl1 hd_pos
    have hl_mem : l ∈ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊ :=
      Finset.mem_Icc.mpr ⟨hl1, (Nat.le_floor_iff (Real.rpow_nonneg hY.le _)).mpr hl_le⟩
    have hdisj_dl : ∀ x ∈ circDistThresholdSlices w w_hat (l * d) (Y ^ (-7 / 10 : ℝ))
        (rhoCenterOnActive w w_hat - 256) (rhoCenterOnActive w w_hat + 256), x ∉ Set.Icc r₁ r₂ := by
      intro x hx
      apply hdisj x
      unfold goodPhaseSlicePoints
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(d, l), Finset.mem_product.mpr ⟨hd, hl_mem⟩, hx⟩)
    have hiff := circDist_mul_rhoRatio_const_of_disjoint_slices hbez hq_pos
      (Real.rpow_nonneg hY.le _) hr htau_pos hrho_bd hdisj_dl
    have hne1 := circDist_mul_rhoRatio_ne_of_disjoint_slices hbez hq_pos
      (Real.rpow_nonneg hY.le _) htau_pos hrho_bd hdisj_dl (Set.left_mem_Icc.mpr hr)
    have hne2 := circDist_mul_rhoRatio_ne_of_disjoint_slices hbez hq_pos
      (Real.rpow_nonneg hY.le _) htau_pos hrho_bd hdisj_dl (Set.right_mem_Icc.mpr hr)
    have hcast1 : ((l * d : ℕ) : ℝ) * rhoRatio w w_hat r₁ = (l : ℝ) * (d : ℝ) * rhoRatio w w_hat r₁ := by
      push_cast; ring
    have hcast2 : ((l * d : ℕ) : ℝ) * rhoRatio w w_hat r₂ = (l : ℝ) * (d : ℝ) * rhoRatio w w_hat r₂ := by
      push_cast; ring
    rw [hcast1, hcast2] at hiff
    rw [hcast1] at hne1
    rw [hcast2] at hne2
    constructor <;> intro hgt
    · rcases lt_trichotomy (circDist ((l : ℝ) * (d : ℝ) * rhoRatio w w_hat r₂)) (Y ^ (-7 / 10 : ℝ)) with hlt | heq | hgt'
      · exact absurd (hiff.mpr hlt) (not_lt.mpr hgt.le)
      · exact absurd heq hne2
      · exact hgt'
    · rcases lt_trichotomy (circDist ((l : ℝ) * (d : ℝ) * rhoRatio w w_hat r₁)) (Y ^ (-7 / 10 : ℝ)) with hlt | heq | hgt'
      · exact absurd (hiff.mp hlt) (not_lt.mpr hgt.le)
      · exact absurd heq hne1
      · exact hgt'
  have htest2 :
      (∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r₁),
          w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4)) ↔
      (∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r₂),
          w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4)) := by
    refine forall₂_congr fun I hI => ?_
    have hset_eq :
        badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r₁) =
        badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r₂) := by
      ext T_f
      simp only [badTfSet, Finset.mem_filter, and_congr_right_iff]
      intro hTf_mem
      have hTf_pos : 0 < T_f := Nat.pos_of_ne_zero (Tf_set_of_ne_zero hP_prime I T_f hTf_mem)
      refine exists_congr fun u => and_congr_right fun hu =>
        exists_congr fun v => and_congr_right fun hv => and_congr_right fun huv => ?_
      have habs_pos : 0 < ((u : ℤ) - (v : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
      have hq_pos : 0 < ((u : ℤ) - (v : ℤ)).natAbs * T_f := Nat.mul_pos habs_pos hTf_pos
      have hdisj_tuv : ∀ x ∈ circDistThresholdSlices w w_hat
          (((u : ℤ) - (v : ℤ)).natAbs * T_f) (100 * Real.exp (-lam (I.max' hI)))
          (rhoCenterOnActive w w_hat - 256) (rhoCenterOnActive w w_hat + 256),
          x ∉ Set.Icc r₁ r₂ := by
        intro x hx
        apply hdisj x
        unfold goodPhaseSlicePoints
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩, ?_⟩)
        simp only [hI, ↓reduceDIte]
        refine Finset.mem_biUnion.mpr ⟨(T_f, (u, v)), Finset.mem_product.mpr ⟨hTf_mem, Finset.mem_product.mpr ⟨hu, hv⟩⟩, ?_⟩
        simpa [huv] using hx
      have hiff := circDist_mul_rhoRatio_const_of_disjoint_slices hbez hq_pos
        (by positivity) hr htau_pos hrho_bd hdisj_tuv
      have hcd_eq : ∀ r : ℝ,
          circDist (((((u : ℤ) - (v : ℤ)).natAbs * T_f : ℕ) : ℝ) * r) =
          circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * r) := by
        intro r
        rcases Int.natAbs_eq ((u : ℤ) - (v : ℤ)) with hpos | hneg
        · have hR : ((((u : ℤ) - (v : ℤ)).natAbs : ℕ) : ℝ) = (((u : ℤ) - (v : ℤ)) : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) hpos.symm
            simpa only [Int.cast_natCast, Int.cast_sub] using this
          rw [Nat.cast_mul, hR]
        · have hR : ((((u : ℤ) - (v : ℤ)).natAbs : ℕ) : ℝ) = -((((u : ℤ) - (v : ℤ)) : ℝ)) := by
            have hZ : ((((u : ℤ) - (v : ℤ)).natAbs : ℕ) : ℤ) = -((u : ℤ) - (v : ℤ)) := by omega
            have hR' := congrArg (Int.cast (R := ℝ)) hZ
            simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_sub] using hR'
          rw [Nat.cast_mul, hR]
          have hneg_arg : -((((u : ℤ) - (v : ℤ)) : ℝ)) * (T_f : ℝ) * r =
              -((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * r) := by ring
          rw [hneg_arg, circDist_neg]
      rw [hcd_eq, hcd_eq] at hiff
      exact hiff
    rw [hset_eq]
  unfold isGoodPhase
  exact and_congr htest1 htest2

private lemma card_test1Slices_le {k : ℕ} {J : Fin k → ℕ}
    {c : Fin k → Finset ℕ} {Y D : ℝ} (w w_hat : Vec2)
    (hY : 1 ≤ Y) (hD : 1 ≤ D)
    (hc_card : ∀ i, (c i).card = J i + 1)
    (hd_le : ∀ d ∈ D_set_of c, (d : ℝ) ≤ 2 * D) :
    let ρ₀ := rhoCenterOnActive w w_hat
    ((((D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊).biUnion fun dl =>
        circDistThresholdSlices w w_hat (dl.2 * dl.1) (Y ^ (-7 / 10 : ℝ)) (ρ₀ - 256) (ρ₀ + 256)).card : ℝ) ≤
      4096 * (shimProd J : ℝ) * D * Y ^ 2 := by
  intro ρ₀
  have hρ_le : ρ₀ - 256 ≤ ρ₀ + 256 := by linarith
  have hρ_diff : (ρ₀ + 256) - (ρ₀ - 256) = 512 := by ring
  have hY15_le : Y ^ (1 / 5 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one Y)
  have hY710_le : Y ^ (-7 / 10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have hD_card : ((D_set_of c).card : ℝ) ≤ (shimProd J : ℝ) := by
    exact_mod_cast card_D_set_of_le hc_card
  have hcast :
      ((((D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊).biUnion fun dl =>
        circDistThresholdSlices w w_hat (dl.2 * dl.1) (Y ^ (-7 / 10 : ℝ)) (ρ₀ - 256) (ρ₀ + 256)).card : ℝ) ≤
      ∑ dl ∈ (D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊,
        ((circDistThresholdSlices w w_hat (dl.2 * dl.1) (Y ^ (-7 / 10 : ℝ)) (ρ₀ - 256) (ρ₀ + 256)).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hterm : ∀ dl ∈ (D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊,
      ((circDistThresholdSlices w w_hat (dl.2 * dl.1) (Y ^ (-7 / 10 : ℝ)) (ρ₀ - 256) (ρ₀ + 256)).card : ℝ) ≤
      4096 * D * Y := by
    intro dl hdl
    rcases Finset.mem_product.mp hdl with ⟨hd, hl⟩
    have h1 := card_circDistThresholdSlices_le w w_hat (dl.2 * dl.1)
      (δ := Y ^ (-7 / 10 : ℝ)) (Real.rpow_nonneg (by linarith) _) hρ_le
    rw [hρ_diff] at h1
    have hl_le : (dl.2 : ℝ) ≤ Y := by
      have : (dl.2 : ℝ) ≤ (⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hl).2
      have hfl : (⌊Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) ≤ Y ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
      linarith
    have hprod_le : ((dl.2 * dl.1 : ℕ) : ℝ) ≤ 2 * D * Y := by
      rw [Nat.cast_mul]
      calc (dl.2 : ℝ) * (dl.1 : ℝ) ≤ Y * (2 * D) :=
            mul_le_mul hl_le (hd_le dl.1 hd) (Nat.cast_nonneg _) (by positivity)
        _ = 2 * D * Y := by ring
    have hDY_ge1 : (1 : ℝ) ≤ D * Y := by nlinarith
    nlinarith
  have hIcc_card : ((Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊).card : ℝ) ≤ Y := by
    rw [Nat.card_Icc]; simp only [add_tsub_cancel_right]
    exact le_trans (Nat.floor_le (by positivity)) hY15_le
  calc _ ≤ ∑ _dl ∈ (D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊, (4096 * D * Y) :=
        le_trans hcast (Finset.sum_le_sum hterm)
    _ = (((D_set_of c).card : ℝ) * ((Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊).card : ℝ)) * (4096 * D * Y) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
    _ ≤ ((shimProd J : ℝ) * Y) * (4096 * D * Y) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hD_card hIcc_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = 4096 * (shimProd J : ℝ) * D * Y ^ 2 := by ring

private lemma card_test2Slices_per_I_le {k : ℕ} {J : Fin k → ℕ}
    {P c : Fin k → Finset ℕ} {lam_s D S_card S_prod : ℝ} (w w_hat : Vec2)
    (I : Finset (Fin k))
    (hD : 1 ≤ D) (hSc : 1 ≤ S_card) (hSp : 1 ≤ S_prod) (hlam : 0 ≤ lam_s)
    (hTf_card : ((Tf_set_of P I).card : ℝ) ≤ S_card)
    (hTf_le : ∀ T_f ∈ Tf_set_of P I, (T_f : ℝ) ≤ S_prod)
    (hDZ_card : ((DZ_of P c I).card : ℝ) ≤ (shimProd J : ℝ) * S_card)
    (hDZ_le : ∀ u ∈ DZ_of P c I, (u : ℝ) ≤ 2 * D * S_prod) :
    let ρ₀ := rhoCenterOnActive w w_hat
    ((((Tf_set_of P I) ×ˢ ((DZ_of P c I) ×ˢ (DZ_of P c I))).biUnion fun tuv =>
        if tuv.2.1 ≠ tuv.2.2 then
          circDistThresholdSlices w w_hat
            (((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs * tuv.1)
            (100 * Real.exp (-lam_s)) (ρ₀ - 256) (ρ₀ + 256)
        else ∅).card : ℝ) ≤
      4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2 := by
  intro ρ₀
  have hρ_le : ρ₀ - 256 ≤ ρ₀ + 256 := by linarith
  have hρ_diff : (ρ₀ + 256) - (ρ₀ - 256) = 512 := by ring
  have hexp_le1 : Real.exp (-lam_s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlam)
  let f : ℕ × (ℕ × ℕ) → Finset ℝ := fun tuv =>
    if tuv.2.1 ≠ tuv.2.2 then
      circDistThresholdSlices w w_hat
        (((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs * tuv.1)
        (100 * Real.exp (-lam_s)) (ρ₀ - 256) (ρ₀ + 256)
    else ∅
  let S_idx := (Tf_set_of P I) ×ˢ ((DZ_of P c I) ×ˢ (DZ_of P c I))
  have hcast_I : ((S_idx.biUnion f).card : ℝ) ≤ ∑ tuv ∈ S_idx, ((f tuv).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hterm_tuv : ∀ tuv ∈ S_idx, ((f tuv).card : ℝ) ≤ 4096 * D * S_prod ^ 2 := by
    intro tuv htuv
    rcases Finset.mem_product.mp htuv with ⟨hTf, huv⟩
    rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
    dsimp only [f]
    split_ifs
    · have h1 := card_circDistThresholdSlices_le w w_hat
        (((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs * tuv.1)
        (δ := 100 * Real.exp (-lam_s)) (by positivity) hρ_le
      rw [hρ_diff] at h1
      have habs_le : ((((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs : ℕ) : ℝ) ≤ 2 * D * S_prod := by
        have h1' : ((((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs : ℕ) : ℝ) = |(tuv.2.1 : ℝ) - (tuv.2.2 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
        rw [h1', abs_le]
        have hu_le := hDZ_le tuv.2.1 hu
        have hv_le := hDZ_le tuv.2.2 hv
        have hu_nn : (0 : ℝ) ≤ (tuv.2.1 : ℝ) := Nat.cast_nonneg _
        have hv_nn : (0 : ℝ) ≤ (tuv.2.2 : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      have hq_le : (((((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs * tuv.1 : ℕ) : ℝ)) ≤ 2 * D * S_prod ^ 2 := by
        rw [Nat.cast_mul]
        calc ((((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs : ℕ) : ℝ) * (tuv.1 : ℝ)
            ≤ (2 * D * S_prod) * S_prod := mul_le_mul habs_le (hTf_le tuv.1 hTf) (Nat.cast_nonneg _) (by positivity)
          _ = 2 * D * S_prod ^ 2 := by ring
      have hDSp : (1 : ℝ) ≤ D * S_prod ^ 2 := by
        have : (1 : ℝ) ≤ S_prod ^ 2 := by nlinarith
        nlinarith
      nlinarith
    · simp; positivity
  have hcard_prod : (S_idx.card : ℝ) ≤ (shimProd J : ℝ) ^ 2 * S_card ^ 3 := by
    dsimp only [S_idx]
    rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    calc ((Tf_set_of P I).card : ℝ) * (((DZ_of P c I).card : ℝ) * ((DZ_of P c I).card : ℝ))
        ≤ S_card * (((shimProd J : ℝ) * S_card) * ((shimProd J : ℝ) * S_card)) := by
          refine mul_le_mul hTf_card
            (mul_le_mul hDZ_card hDZ_card (Nat.cast_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (shimProd J : ℝ) ^ 2 * S_card ^ 3 := by ring
  calc ((S_idx.biUnion f).card : ℝ)
      ≤ ∑ _tuv ∈ S_idx, (4096 * D * S_prod ^ 2) := le_trans hcast_I (Finset.sum_le_sum hterm_tuv)
    _ = (S_idx.card : ℝ) * (4096 * D * S_prod ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((shimProd J : ℝ) ^ 2 * S_card ^ 3) * (4096 * D * S_prod ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_prod (by positivity)
    _ = 4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2 := by ring

/-- Explicit cardinality bound on `goodPhaseSlicePoints P lam Y w w_hat c`. -/
lemma card_goodPhaseSlicePoints_le {k : ℕ} {J : Fin k → ℕ}
    {P c : Fin k → Finset ℕ} (lam : Fin k → ℝ) {Y D S_card S_prod : ℝ}
    (w w_hat : Vec2)
    (hY : 1 ≤ Y) (hD : 1 ≤ D) (hSc : 1 ≤ S_card) (hSp : 1 ≤ S_prod)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hP_ne : ∀ i, (P i).Nonempty)
    (hc_card : ∀ i, (c i).card = J i + 1)
    (hd_le : ∀ d ∈ D_set_of c, (d : ℝ) ≤ 2 * D)
    (hP_prod_card : (∏ i : Fin k, ((P i).card : ℝ)) ≤ S_card)
    (hP_prod_max : ∀ S : Finset (Fin k), ∀ x : (i : S) → ℕ, (∀ i, x i ∈ P i.1) →
      ((∏ i, x i : ℕ) : ℝ) ≤ S_prod) :
    ((goodPhaseSlicePoints P lam Y w w_hat c).card : ℝ) ≤
      4096 * (shimProd J : ℝ) * D * Y ^ 2 +
        (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2 := by
  set ρ₀ := rhoCenterOnActive w w_hat
  have hD_card : ((D_set_of c).card : ℝ) ≤ (shimProd J : ℝ) := by exact_mod_cast card_D_set_of_le hc_card
  have hcard_sub : ∀ S : Finset (Fin k),
      ((Fintype.piFinset (fun i : S => P i.1)).card : ℝ) ≤ S_card := by
    intro S
    rw [Fintype.card_piFinset]
    have hnat : (∏ i : S, (P i.1).card) ≤ ∏ i ∈ (Finset.univ : Finset (Fin k)), (P i).card := by
      rw [Finset.prod_coe_sort S (fun i => (P i).card)]
      exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S)
        (fun i _ _ => Finset.Nonempty.card_pos (hP_ne i))
    have hcast : ((∏ i : S, (P i.1).card : ℕ) : ℝ) ≤ ∏ i : Fin k, ((P i).card : ℝ) := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
    exact le_trans hcast hP_prod_card
  have hTf_card : ∀ I : Finset (Fin k), ((Tf_set_of P I).card : ℝ) ≤ S_card := fun I => by
    unfold Tf_set_of
    exact le_trans (by exact_mod_cast Finset.card_image_le) (hcard_sub _)
  have hTf_le : ∀ I : Finset (Fin k), ∀ T_f ∈ Tf_set_of P I, (T_f : ℝ) ≤ S_prod := by
    intro I T_f hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
    exact hP_prod_max _ x (fun i => Fintype.mem_piFinset.mp hx i)
  have hDZ_card : ∀ I : Finset (Fin k), ((DZ_of P c I).card : ℝ) ≤ (shimProd J : ℝ) * S_card := by
    intro I
    unfold DZ_of
    split_ifs with hI
    · calc (((((D_set_of c) ×ˢ Fintype.piFinset _).image _).card : ℕ) : ℝ)
          ≤ (((D_set_of c) ×ˢ Fintype.piFinset _).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = ((D_set_of c).card : ℝ) * ((Fintype.piFinset _).card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (shimProd J : ℝ) * S_card := mul_le_mul hD_card (hcard_sub _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · simp; positivity
  have hDZ_le : ∀ I : Finset (Fin k), ∀ u ∈ DZ_of P c I, (u : ℝ) ≤ 2 * D * S_prod := by
    intro I u hu
    unfold DZ_of at hu
    split_ifs at hu with hI
    · obtain ⟨⟨d, x⟩, hdx, rfl⟩ := Finset.mem_image.mp hu
      rcases Finset.mem_product.mp hdx with ⟨hd, hx⟩
      rw [Nat.cast_mul]
      exact mul_le_mul (hd_le d hd) (hP_prod_max _ x (fun i => Fintype.mem_piFinset.mp hx i))
        (Nat.cast_nonneg _) (by positivity)
    · simp at hu
  let gI : Finset (Fin k) → Finset ℝ := fun I =>
    if hI : I.Nonempty then
      ((Tf_set_of P I) ×ˢ ((DZ_of P c I) ×ˢ (DZ_of P c I))).biUnion fun tuv =>
        if tuv.2.1 ≠ tuv.2.2 then
          circDistThresholdSlices w w_hat
            (((tuv.2.1 : ℤ) - (tuv.2.2 : ℤ)).natAbs * tuv.1)
            (100 * Real.exp (-lam (I.max' hI))) (ρ₀ - 256) (ρ₀ + 256)
        else ∅
    else ∅
  let t1 : Finset ℝ :=
    ((D_set_of c) ×ˢ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊).biUnion fun dl =>
      circDistThresholdSlices w w_hat (dl.2 * dl.1) (Y ^ (-7 / 10 : ℝ)) (ρ₀ - 256) (ρ₀ + 256)
  let t2 : Finset ℝ := (Finset.univ.filter Finset.Nonempty).biUnion gI
  have ht1_le : (t1.card : ℝ) ≤ 4096 * (shimProd J : ℝ) * D * Y ^ 2 :=
    card_test1Slices_le w w_hat hY hD hc_card hd_le
  have ht2_le : (t2.card : ℝ) ≤
      (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2 := by
    have hcast : (t2.card : ℝ) ≤ ∑ I ∈ Finset.univ.filter Finset.Nonempty, ((gI I).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hper_I : ∀ I ∈ Finset.univ.filter Finset.Nonempty,
        ((gI I).card : ℝ) ≤ 4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2 := by
      intro I hImem
      have hI : I.Nonempty := (Finset.mem_filter.mp hImem).2
      dsimp only [gI]
      simp only [hI, ↓reduceDIte]
      exact card_test2Slices_per_I_le w w_hat I hD hSc hSp (hlam_nn _)
        (hTf_card I) (hTf_le I) (hDZ_card I) (hDZ_le I)
    have hcard_I : ((Finset.univ.filter (Finset.Nonempty (α := Fin k))).card : ℝ) ≤ (2 ^ k : ℝ) := by
      have hnat : (Finset.univ.filter (Finset.Nonempty (α := Fin k))).card ≤ 2 ^ k := by
        calc _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ k := by simp [Fintype.card_finset]
      exact_mod_cast hnat
    calc (t2.card : ℝ)
        ≤ ∑ _I ∈ Finset.univ.filter Finset.Nonempty,
            (4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2) :=
          le_trans hcast (Finset.sum_le_sum hper_I)
      _ = ((Finset.univ.filter (Finset.Nonempty (α := Fin k))).card : ℝ) *
            (4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ k : ℝ) * (4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_I (by positivity)
      _ = (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D * S_card ^ 3 * S_prod ^ 2 := by ring
  have hunion : ((goodPhaseSlicePoints P lam Y w w_hat c).card : ℝ) ≤ (t1.card : ℝ) + (t2.card : ℝ) := by
    have : (goodPhaseSlicePoints P lam Y w w_hat c).card ≤ t1.card + t2.card := Finset.card_union_le t1 t2
    exact_mod_cast this
  linarith

/-- Measurability of `r ↦ isGoodPhase P V_i lam Y c (rhoRatio w ŵ r)` on `ℝ`. -/
lemma measurableSet_isGoodPhase_rhoRatio {k : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ)
    {Y : ℝ} (hY : 0 ≤ Y) (w w_hat : Vec2) (c : Fin k → Finset ℕ) :
    MeasurableSet {r : ℝ | isGoodPhase P V_i lam Y c (rhoRatio w w_hat r)} := by
  have hrho_meas : Measurable (rhoRatio w w_hat) := by
    unfold rhoRatio tauPlusR
    refine Measurable.div ?_ ?_
    · exact measurable_const.add ((measurable_const.sub measurable_id).mul measurable_const)
    · exact measurable_const.add ((measurable_const.sub measurable_id).mul measurable_const)
  have hlt_meas : ∀ (a δ : ℝ), MeasurableSet {r : ℝ | circDist (a * rhoRatio w w_hat r) < δ} := fun a δ =>
    hrho_meas (isOpen_circDist_mul_lt a δ).measurableSet
  have hgt_meas : ∀ (a δ : ℝ), MeasurableSet {r : ℝ | δ < circDist (a * rhoRatio w w_hat r)} := fun a δ => by
    have hle_eq : {r : ℝ | circDist (a * rhoRatio w w_hat r) ≤ δ} =
        ⋂ n : ℕ, {r : ℝ | circDist (a * rhoRatio w w_hat r) < δ + 1 / ((n : ℝ) + 1)} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hle n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hall
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have h := hall n
        linarith
    have hle_meas : MeasurableSet {r : ℝ | circDist (a * rhoRatio w w_hat r) ≤ δ} := by
      rw [hle_eq]; exact MeasurableSet.iInter fun n => hlt_meas a _
    have hcompl : {r : ℝ | δ < circDist (a * rhoRatio w w_hat r)} =
        {r : ℝ | circDist (a * rhoRatio w w_hat r) ≤ δ}ᶜ := by
      ext r; simp [not_le]
    rw [hcompl]; exact hle_meas.compl
  have ht1_meas : MeasurableSet {r : ℝ | ∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) (rhoRatio w w_hat r)} := by
    have hEq : {r : ℝ | ∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) (rhoRatio w w_hat r)} =
        ⋂ d ∈ D_set_of c, ⋂ l ∈ Finset.Icc 1 ⌊Y ^ (1 / 5 : ℝ)⌋₊,
          {r : ℝ | Y ^ (-7 / 10 : ℝ) < circDist (((l : ℝ) * (d : ℝ)) * rhoRatio w w_hat r)} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, GoodStateTest1, Finset.mem_Icc]
      refine forall₂_congr fun d _ => forall_congr' fun l => ?_
      constructor
      · intro h ⟨hl1, hl2⟩
        exact h hl1 ((Nat.le_floor_iff (Real.rpow_nonneg hY _)).mp hl2)
      · intro h hl1 hl2
        exact h ⟨hl1, (Nat.le_floor_iff (Real.rpow_nonneg hY _)).mpr hl2⟩
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun d _ =>
      Finset.measurableSet_biInter _ fun l _ => hgt_meas ((l : ℝ) * (d : ℝ)) (Y ^ (-7 / 10 : ℝ))
  have ht2_meas : MeasurableSet {r : ℝ |
      ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r),
          w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4)} := by
    have hEq : {r : ℝ |
        ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
          ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r),
            w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4)} =
        ⋂ I ∈ Finset.univ.filter (Finset.Nonempty (α := Fin k)),
          {r : ℝ | if hI : I.Nonempty then
            ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r),
              w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4)
            else True} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h I hI; simp [hI, h I hI]
      · intro h I hI; simpa [hI] using h I hI
    rw [hEq]
    refine Finset.measurableSet_biInter _ fun I hImem => ?_
    have hI : I.Nonempty := (Finset.mem_filter.mp hImem).2
    simp only [hI, ↓reduceDIte]
    have hsum_meas : Measurable (fun r : ℝ =>
        ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r),
          w_Tf P V_i I T_f) := by
      have hrew : (fun r : ℝ =>
          ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r),
            w_Tf P V_i I T_f) =
          fun r => ∑ T_f ∈ Tf_set_of P I,
            Set.indicator {r : ℝ | ∃ u ∈ DZ_of P c I, ∃ v ∈ DZ_of P c I, u ≠ v ∧
              circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * rhoRatio w w_hat r) <
                100 * Real.exp (-lam (I.max' hI))} (fun _ => w_Tf P V_i I T_f) r := by
        ext r; unfold badTfSet; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T_f _ => ?_
        by_cases hcond : ∃ u ∈ DZ_of P c I, ∃ v ∈ DZ_of P c I, u ≠ v ∧
            circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * rhoRatio w w_hat r) <
              100 * Real.exp (-lam (I.max' hI))
        · simp [Set.indicator]
        · simp [Set.indicator]
      rw [hrew]
      refine Finset.measurable_sum _ fun T_f _ => measurable_const.indicator ?_
      have hbi : {r : ℝ | ∃ u ∈ DZ_of P c I, ∃ v ∈ DZ_of P c I, u ≠ v ∧
          circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * rhoRatio w w_hat r) <
            100 * Real.exp (-lam (I.max' hI))} =
          ⋃ u ∈ DZ_of P c I, ⋃ v ∈ (DZ_of P c I).filter (· ≠ u),
            {r : ℝ | circDist (((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ)) * rhoRatio w w_hat r) <
              100 * Real.exp (-lam (I.max' hI))} := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
        constructor
        · rintro ⟨u, hu, v, hv, hne, hlt⟩; exact ⟨u, hu, v, ⟨hv, hne.symm⟩, hlt⟩
        · rintro ⟨u, hu, v, ⟨hv, hne⟩, hlt⟩; exact ⟨u, hu, v, hv, hne.symm, hlt⟩
      rw [hbi]
      exact Finset.measurableSet_biUnion _ fun u _ =>
        Finset.measurableSet_biUnion _ fun v _ => hlt_meas _ _
    exact measurableSet_le hsum_meas measurable_const
  have hand : {r : ℝ | isGoodPhase P V_i lam Y c (rhoRatio w w_hat r)} =
      {r : ℝ | ∀ d ∈ D_set_of c, GoodStateTest1 Y (d : ℝ) (rhoRatio w w_hat r)} ∩
      {r : ℝ | ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam (I.max' hI)) (rhoRatio w w_hat r),
          w_Tf P V_i I T_f ≤ Real.exp (-lam (I.max' hI) / 4)} := rfl
  rw [hand]
  exact ht1_meas.inter ht2_meas

end GoodStatesAndPhase

/-! ## Section 3A: Smooth Fourier Inversion, Continuous Model Space, and Single-Step Operator Norms -/

section ContinuousModelSpace

/-! ### 3A.1 Smooth Compactly Supported Fourier Inversion & Tail Decay -/

/-- Smooth Fourier inversion and `L¹` / tail decay for any `C³` compactly supported weight
`ψ₁ : ℝ → ℝ` supported on `[-C_psi, C_psi]`:
- `ψ₁ x = ∫ v, 𝓕 ψ₁C v * eReal (v * x)` for every `x : ℝ`,
- `‖𝓕 ψ₁C v‖ ≤ C_F / (1 + |v| ^ 3)`,
- `∫ v, ‖𝓕 ψ₁C v‖ ≤ 2 * Real.pi * C_F`,
- `∫_{|v| > U} ‖𝓕 ψ₁C v‖ ≤ C_F / U ^ 2` for every `U ≥ 1`. -/
lemma smooth_fourier_inversion_l1_tail {ψ₁ : ℝ → ℝ} {C_psi : ℝ} (_hC_psi : 0 < C_psi)
    (hψ_smooth : ContDiff ℝ 3 ψ₁) (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0) :
    let ψ₁C : ℝ → ℂ := fun x => (ψ₁ x : ℂ)
    ∃ C_F : ℝ, 0 < C_F ∧
      Integrable (𝓕 ψ₁C) ∧
      (∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 ψ₁C v * eReal (v * x)) ∧
      (∀ v : ℝ, ‖𝓕 ψ₁C v‖ ≤ C_F / (1 + |v| ^ 3)) ∧
      (∫ v : ℝ, ‖𝓕 ψ₁C v‖) ≤ 2 * Real.pi * C_F ∧
      (∀ U : ℝ, 1 ≤ U → ∫ v in {v : ℝ | U < |v|}, ‖𝓕 ψ₁C v‖ ≤ C_F / U ^ 2) := by
  intro ψ₁C
  have hψC_smooth : ContDiff ℝ 3 ψ₁C :=
    Complex.ofRealCLM.contDiff.comp hψ_smooth
  have hiter_int : ∀ m ≤ 3, Integrable (iteratedDeriv m ψ₁C) := by
    intro m hm
    have hcont : Continuous (iteratedDeriv m ψ₁C) :=
      hψC_smooth.continuous_iteratedDeriv m (by exact_mod_cast hm)
    have hcs : HasCompactSupport (iteratedDeriv m ψ₁C) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -C_psi) (b := C_psi)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      have hle : |x| ≤ C_psi := by
        by_contra hgt
        push Not at hgt
        apply hx
        have hev : ψ₁C =ᶠ[nhds x] (0 : ℝ → ℂ) := by
          have hopen : IsOpen {y : ℝ | C_psi < |y|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds hgt] with y hy
          dsimp only [ψ₁C, Pi.zero_apply]
          rw [hψ_supp y hy, Complex.ofReal_zero]
        rw [hev.iteratedDeriv_eq m]
        simp
      exact abs_le.mp hle
    exact hcont.integrable_of_hasCompactSupport hcs
  have hψC_int : Integrable ψ₁C := by
    simpa using hiter_int 0 (Nat.zero_le 3)
  let C_F : ℝ :=
    ((∫ v : ℝ, ‖ψ₁C v‖) + ((2 * Real.pi) ^ 3)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 3 ψ₁C v‖) + 1
  have hCF_pos : 0 < C_F := by
    dsimp only [C_F]
    have h1 : 0 ≤ ∫ v : ℝ, ‖ψ₁C v‖ := integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ v : ℝ, ‖iteratedDeriv 3 ψ₁C v‖ := integral_nonneg fun _ => norm_nonneg _
    have h3 : 0 ≤ ((2 * Real.pi) ^ 3)⁻¹ := by positivity
    linarith [mul_nonneg h3 h2]
  have hdecay : ∀ v : ℝ, ‖𝓕 ψ₁C v‖ ≤ C_F / (1 + |v| ^ 3) := by
    intro v
    have h1 := Real.one_add_pow_mul_norm_fourier_le (n := 3) hψC_smooth hiter_int v
    have hden_pos : 0 < 1 + |v| ^ 3 := by positivity
    rw [le_div_iff₀' hden_pos]
    exact h1.trans (by dsimp only [C_F]; linarith)
  have hle_sq : ∀ v : ℝ, ‖𝓕 ψ₁C v‖ ≤ (2 * C_F) * (1 + v ^ 2)⁻¹ := by
    intro v
    have h1 := hdecay v
    have hden_le : 1 + v ^ 2 ≤ 2 * (1 + |v| ^ 3) := by
      have hv : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      rw [hv]
      rcases le_total |v| 1 with hle1 | hge1
      · have : |v| ^ 2 ≤ 1 := by nlinarith [abs_nonneg v]
        have : 0 ≤ |v| ^ 3 := by positivity
        linarith
      · have hsq : 0 ≤ |v| ^ 2 := sq_nonneg |v|
        have : |v| ^ 2 ≤ |v| ^ 3 := by nlinarith [abs_nonneg v]
        linarith
    have hpos1 : 0 < 1 + v ^ 2 := by positivity
    have hpos2 : 0 < 1 + |v| ^ 3 := by positivity
    calc ‖𝓕 ψ₁C v‖
        ≤ C_F / (1 + |v| ^ 3) := h1
      _ = (2 * C_F) / (2 * (1 + |v| ^ 3)) := by field_simp [hpos2.ne']
      _ ≤ (2 * C_F) / (1 + v ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hpos1 hden_le
      _ = (2 * C_F) * (1 + v ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hF_cont : Continuous (𝓕 ψ₁C) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hψC_int
  have hF_int : Integrable (𝓕 ψ₁C) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * C_F))
      hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall hle_sq)
  have hinv : ∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 ψ₁C v * eReal (v * x) := by
    intro x
    change ψ₁C x = ∫ v : ℝ, 𝓕 ψ₁C v * eReal (v * x)
    have hEq := congrFun (hψC_smooth.continuous.fourierInv_fourier_eq hψC_int hF_int) x
    rw [← hEq, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]
    congr 1
    unfold eReal
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hl1 : (∫ v : ℝ, ‖𝓕 ψ₁C v‖) ≤ 2 * Real.pi * C_F := by
    calc ∫ v : ℝ, ‖𝓕 ψ₁C v‖
        ≤ ∫ v : ℝ, (2 * C_F) * (1 + v ^ 2)⁻¹ :=
          integral_mono hF_int.norm (integrable_inv_one_add_sq.const_mul (2 * C_F)) hle_sq
      _ = (2 * C_F) * ∫ v : ℝ, (1 + v ^ 2)⁻¹ := integral_const_mul _ _
      _ = (2 * C_F) * Real.pi := by rw [integral_univ_inv_one_add_sq]
      _ = 2 * Real.pi * C_F := by ring
  have htail : ∀ U : ℝ, 1 ≤ U → ∫ v in {v : ℝ | U < |v|}, ‖𝓕 ψ₁C v‖ ≤ C_F / U ^ 2 := by
    intro U hU
    have hU_pos : 0 < U := by linarith
    have hset : {v : ℝ | U < |v|} = Set.Ioi U ∪ Set.Iio (-U) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
    have hdisj : Disjoint (Set.Ioi U) (Set.Iio (-U)) := by
      rw [Set.disjoint_left]
      intro v hv1 hv2
      simp only [Set.mem_Ioi, Set.mem_Iio] at hv1 hv2
      linarith
    rw [hset, setIntegral_union hdisj measurableSet_Iio hF_int.norm.integrableOn hF_int.norm.integrableOn]
    have hpos_int : ∫ v in Set.Ioi U, ‖𝓕 ψ₁C v‖ ≤ C_F / (2 * U ^ 2) := by
      have hrpow_int : IntegrableOn (fun v : ℝ => C_F * v ^ (-3 : ℝ)) (Set.Ioi U) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hU_pos).const_mul C_F
      have hmono : ∫ v in Set.Ioi U, ‖𝓕 ψ₁C v‖ ≤ ∫ v in Set.Ioi U, C_F * v ^ (-3 : ℝ) := by
        refine setIntegral_mono_on hF_int.norm.integrableOn hrpow_int measurableSet_Ioi fun v hv => ?_
        have hv_pos : 0 < v := lt_trans hU_pos hv
        have h1 := hdecay v
        rw [abs_of_pos hv_pos] at h1
        have hle : C_F / (1 + v ^ 3) ≤ C_F / v ^ 3 :=
          div_le_div_of_nonneg_left hCF_pos.le (by positivity) (by linarith)
        have hrew : C_F / v ^ 3 = C_F * v ^ (-3 : ℝ) := by
          rw [div_eq_mul_inv, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hv_pos.le, Real.rpow_natCast]
        linarith
      have heval : ∫ v in Set.Ioi U, C_F * v ^ (-3 : ℝ) = C_F / (2 * U ^ 2) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hU_pos]
        have hpow : U ^ ((-3 : ℝ) + 1) = (U ^ 2)⁻¹ := by
          rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hU_pos.le, Real.rpow_natCast]
        rw [hpow]
        have hU2 : U ^ 2 ≠ 0 := (pow_pos hU_pos 2).ne'
        field_simp [hU2]
        ring
      linarith
    have hneg_int : ∫ v in Set.Iio (-U), ‖𝓕 ψ₁C v‖ ≤ C_F / (2 * U ^ 2) := by
      have hmp : MeasurePreserving (fun v : ℝ => -v) volume volume := Measure.measurePreserving_neg volume
      have hpre : (fun v : ℝ => -v) ⁻¹' Set.Iio (-U) = Set.Ioi U := by
        ext v; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      have hchg : ∫ v in Set.Iio (-U), ‖𝓕 ψ₁C v‖ = ∫ v in Set.Ioi U, ‖𝓕 ψ₁C (-v)‖ := by
        rw [← hpre]
        exact (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun v => ‖𝓕 ψ₁C v‖) (Set.Iio (-U))).symm
      rw [hchg]
      have hFneg_int : IntegrableOn (fun v : ℝ => ‖𝓕 ψ₁C (-v)‖) (Set.Ioi U) volume :=
        ((hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hF_int.norm).integrableOn
      have hrpow_int : IntegrableOn (fun v : ℝ => C_F * v ^ (-3 : ℝ)) (Set.Ioi U) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hU_pos).const_mul C_F
      have hmono : ∫ v in Set.Ioi U, ‖𝓕 ψ₁C (-v)‖ ≤ ∫ v in Set.Ioi U, C_F * v ^ (-3 : ℝ) := by
        refine setIntegral_mono_on hFneg_int hrpow_int measurableSet_Ioi fun v hv => ?_
        have hv_pos : 0 < v := lt_trans hU_pos hv
        have h1 := hdecay (-v)
        rw [abs_neg, abs_of_pos hv_pos] at h1
        have hle : C_F / (1 + v ^ 3) ≤ C_F / v ^ 3 :=
          div_le_div_of_nonneg_left hCF_pos.le (by positivity) (by linarith)
        have hrew : C_F / v ^ 3 = C_F * v ^ (-3 : ℝ) := by
          rw [div_eq_mul_inv, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hv_pos.le, Real.rpow_natCast]
        linarith
      have heval : ∫ v in Set.Ioi U, C_F * v ^ (-3 : ℝ) = C_F / (2 * U ^ 2) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hU_pos]
        have hpow : U ^ ((-3 : ℝ) + 1) = (U ^ 2)⁻¹ := by
          rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hU_pos.le, Real.rpow_natCast]
        rw [hpow]
        have hU2 : U ^ 2 ≠ 0 := (pow_pos hU_pos 2).ne'
        field_simp [hU2]
        ring
      linarith
    have hsum : C_F / (2 * U ^ 2) + C_F / (2 * U ^ 2) = C_F / U ^ 2 := by ring
    linarith
  exact ⟨C_F, hCF_pos, hF_int, hinv, hdecay, hl1, htail⟩

/-! ### 3A.2 Non-Dependent Projective Line Codes, Active Relative Vectors, and Model Space -/

/-- Non-dependent canonical projective line code mod `p`: `none` if `w₁ ≡ 0 (mod p)`, else
`some ((-w₂ * w₁⁻¹ : ZMod p).val)`. -/
noncomputable def lineCode (p : ℕ) (w : Vec2) : Option ℕ :=
  match lineOfVec p w with
  | none => none
  | some m => some m.val

lemma lineCode_eq_iff_lineOfVec_eq {p : ℕ} (hp : p.Prime) (w w' : Vec2) :
    lineCode p w = lineCode p w' ↔ lineOfVec p w = lineOfVec p w' := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold lineCode
  cases h1 : lineOfVec p w <;> cases h2 : lineOfVec p w' <;> simp [(ZMod.val_injective p).eq_iff]

lemma lineCode_eq_iff_dvd_det2 {p : ℕ} (hp : p.Prime) {w w' : Vec2}
    (hw : IsPrimitive w) (hw' : IsPrimitive w') :
    lineCode p w = lineCode p w' ↔ (p : ℤ) ∣ det2 w w' := by
  rw [lineCode_eq_iff_lineOfVec_eq hp, lineOfVec_eq_iff_dvd_det2 hp hw hw']

lemma lineCode_mem_codes {p : ℕ} (hp : p.Prime) (w : Vec2) :
    lineCode p w ∈ insert (none : Option ℕ) ((Finset.range p).image some) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold lineCode
  cases h : lineOfVec p w with
  | none => exact Finset.mem_insert_self _ _
  | some m =>
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m.val, Finset.mem_range.mpr m.val_lt, rfl⟩)

/-- Convert a non-dependent `lineCode : Option ℕ` to a `ProjLine p`. -/
def lineCodeToProjLine {p : ℕ} (hp : p.Prime) (ℓ : Option ℕ) : ProjLine p :=
  CanProjLine.toProjLine hp (match ℓ with | none => (none : CanProjLine p) | some v => some (v : ZMod p))

lemma lineCodeToProjLine_mem_iff {p : ℕ} (hp : p.Prime) {w w' : Vec2}
    (hw' : IsPrimitive w') :
    (lineCodeToProjLine hp (lineCode p w)).mem w' ↔ lineCode p w = lineCode p w' := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [lineCode_eq_iff_lineOfVec_eq hp]
  unfold lineCodeToProjLine lineCode
  cases h : lineOfVec p w with
  | none => exact mem_toProjLine_iff_eq_lineOfVec hp none hw'
  | some m =>
    simp only [ZMod.natCast_zmod_val]
    exact mem_toProjLine_iff_eq_lineOfVec hp (some m) hw'

/-- Canonical Bézout complement `ŵ` of a primitive vector `w : Vec2` (`det2 w ŵ = 1`). -/
noncomputable def bezoutComp (w : Vec2) : Vec2 :=
  if hw : IsPrimitive w then hw.exists_bezout.choose else (0, 1)

lemma det2_bezoutComp {w : Vec2} (hw : IsPrimitive w) : det2 w (bezoutComp w) = 1 := by
  unfold bezoutComp
  simp only [hw, ↓reduceDIte]
  exact hw.exists_bezout.choose_spec

/-- `isGoodPhase ... (rhoRatio w ŵ r̃)` is independent of the choice of Bézout complement `ŵ`. -/
lemma isGoodPhase_rhoRatio_indep {k : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ) (Y : ℝ)
    (c : Fin k → Finset ℕ) {w w_hat₁ w_hat₂ : Vec2}
    (hbez₁ : det2 w w_hat₁ = 1) (hbez₂ : det2 w w_hat₂ = 1)
    {rTilde : ℝ} (htau : tauPlusR rTilde w ≠ 0) :
    isGoodPhase P V_i lam Y c (rhoRatio w w_hat₁ rTilde) ↔
      isGoodPhase P V_i lam Y c (rhoRatio w w_hat₂ rTilde) := by
  obtain ⟨m, hm⟩ := (det2_eq_iff_linear_comb hbez₁ 1).mp hbez₂
  have hshift : rhoRatio w w_hat₂ rTilde = rhoRatio w w_hat₁ rTilde + (m : ℝ) := by
    unfold rhoRatio
    rw [hm]
    have hnum : tauPlusR rTilde (1 * w_hat₁.1 + m * w.1, 1 * w_hat₁.2 + m * w.2) =
        tauPlusR rTilde w_hat₁ + (m : ℝ) * tauPlusR rTilde w := by
      unfold tauPlusR; dsimp only; push_cast; ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ htau]
  rw [hshift, isGoodPhase_add_int]

/-- Active primitive relative vector predicate at basepoint coordinates `(s, t₀, r̃)` and
ratio `alpha_h = h / (A * B₀)`. -/
def isRelVecActive (s t₀ rTilde alpha_h : ℝ) (w : Vec2) : Prop :=
  IsPrimitive w ∧
  1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16 ∧
  1 ≤ t₀ * tauPlusR rTilde w + alpha_h * ((w.2 : ℝ) / s) ∧
  t₀ * tauPlusR rTilde w + alpha_h * ((w.2 : ℝ) / s) ≤ 2

lemma isRelVecActive_tau_bounds {s t₀ rTilde alpha_h : ℝ} {w : Vec2}
    (hs_lo : 1 ≤ s) (hs_hi : s ≤ 16) (hw : isRelVecActive s t₀ rTilde alpha_h w) :
    (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16 := by
  have hs_pos : 0 < s := by linarith
  have hlo : (1 : ℝ) / 16 ≤ tauPlusR rTilde w := by
    have : 1 ≤ 16 * tauPlusR rTilde w := by
      rcases le_or_gt 0 (tauPlusR rTilde w) with hnn | hneg
      · nlinarith [hw.2.1]
      · nlinarith [hw.2.1]
    linarith
  have hhi : tauPlusR rTilde w ≤ 16 := by nlinarith [hw.2.2.1]
  exact ⟨hlo, hhi⟩

lemma isRelVecActive_ratio_bounds {s t₀ rTilde alpha_h : ℝ} {w w' : Vec2}
    (hs_pos : 0 < s)
    (hw : isRelVecActive s t₀ rTilde alpha_h w)
    (hw' : isRelVecActive s t₀ rTilde alpha_h w') :
    (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde w ∧
      tauPlusR rTilde w' / tauPlusR rTilde w ≤ 16 := by
  have htw_pos : 0 < tauPlusR rTilde w := by nlinarith [hw.2.1]
  have hrew : tauPlusR rTilde w' / tauPlusR rTilde w =
      (s * tauPlusR rTilde w') / (s * tauPlusR rTilde w) := by
    field_simp [hs_pos.ne', htw_pos.ne']
  rw [hrew]
  have hden_pos : 0 < s * tauPlusR rTilde w := by linarith [hw.2.1]
  constructor
  · rw [le_div_iff₀ hden_pos]; linarith [hw.2.2.1, hw'.2.1]
  · rw [div_le_iff₀ hden_pos]; linarith [hw.2.1, hw'.2.2.1]

/-- Finite active relative vector set inside the box `[-(B_w + 16), B_w + 16] × [-B_w, B_w]`. -/
noncomputable def activeRelVecs (s t₀ rTilde alpha_h : ℝ) (B_w : ℕ) : Finset Vec2 :=
  (Finset.Icc (-(B_w : ℤ) - 16) ((B_w : ℤ) + 16) ×ˢ Finset.Icc (-(B_w : ℤ)) (B_w : ℤ)).filter
    (isRelVecActive s t₀ rTilde alpha_h)

/-- **5-Line Telescoping Bound on `|w_t.2|` and `|w_t.1|`** along any walk starting at `(1, 0)`
with `tauPlusR r̃ (w_t) ∈ [1/16, 16]` and `|det2 (w_t) (w_{t+1})| ≤ B_det`. -/
lemma telescoping_walk_snd_bound {n : ℕ} {rTilde B_det : ℝ} (hr0 : 0 ≤ rTilde) (hr1 : rTilde ≤ 1)
    (hB : 0 ≤ B_det) (w : Fin (n + 1) → Vec2)
    (hw0 : w 0 = (1, 0))
    (htau : ∀ t : Fin (n + 1), (1 : ℝ) / 16 ≤ tauPlusR rTilde (w t) ∧ tauPlusR rTilde (w t) ≤ 16)
    (hdet : ∀ t : Fin n, |(det2 (w t.castSucc) (w t.succ) : ℝ)| ≤ B_det) :
    ∀ t : Fin (n + 1),
      |((w t).2 : ℝ)| ≤ 4096 * (t.val : ℝ) * B_det ∧
      |((w t).1 : ℝ)| ≤ 16 + 4096 * (t.val : ℝ) * B_det := by
  have hstep_ratio : ∀ t : Fin n,
      |((w t.succ).2 : ℝ) / tauPlusR rTilde (w t.succ) -
        ((w t.castSucc).2 : ℝ) / tauPlusR rTilde (w t.castSucc)| ≤ 256 * B_det := by
    intro t
    have h1 : 0 < tauPlusR rTilde (w t.castSucc) := by linarith [(htau t.castSucc).1]
    have h2 : 0 < tauPlusR rTilde (w t.succ) := by linarith [(htau t.succ).1]
    have hid : ((w t.succ).2 : ℝ) / tauPlusR rTilde (w t.succ) -
        ((w t.castSucc).2 : ℝ) / tauPlusR rTilde (w t.castSucc) =
        (det2 (w t.castSucc) (w t.succ) : ℝ) /
          (tauPlusR rTilde (w t.castSucc) * tauPlusR rTilde (w t.succ)) := by
      field_simp [h1.ne', h2.ne']
      unfold tauPlusR det2
      push_cast
      ring
    rw [hid, abs_div, abs_of_pos (mul_pos h1 h2)]
    have hden : (1 : ℝ) / 256 ≤ tauPlusR rTilde (w t.castSucc) * tauPlusR rTilde (w t.succ) := by
      nlinarith [(htau t.castSucc).1, (htau t.succ).1]
    calc |(det2 (w t.castSucc) (w t.succ) : ℝ)| /
            (tauPlusR rTilde (w t.castSucc) * tauPlusR rTilde (w t.succ))
        ≤ B_det / (1 / 256) := div_le_div₀ hB (hdet t) (by norm_num) hden
      _ = 256 * B_det := by ring
  have hratio_le : ∀ t : Fin (n + 1),
      |((w t).2 : ℝ) / tauPlusR rTilde (w t)| ≤ 256 * (t.val : ℝ) * B_det := by
    intro t
    induction t using Fin.induction with
    | zero => simp [hw0]
    | succ t ih =>
      have htri : |((w t.succ).2 : ℝ) / tauPlusR rTilde (w t.succ)| ≤
          |((w t.succ).2 : ℝ) / tauPlusR rTilde (w t.succ) -
            ((w t.castSucc).2 : ℝ) / tauPlusR rTilde (w t.castSucc)| +
          |((w t.castSucc).2 : ℝ) / tauPlusR rTilde (w t.castSucc)| := by
        simpa [sub_add_cancel] using abs_add_le
          (((w t.succ).2 : ℝ) / tauPlusR rTilde (w t.succ) -
            ((w t.castSucc).2 : ℝ) / tauPlusR rTilde (w t.castSucc))
          (((w t.castSucc).2 : ℝ) / tauPlusR rTilde (w t.castSucc))
      have hs := hstep_ratio t
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      push_cast
      linarith
  intro t
  have htw_pos : 0 < tauPlusR rTilde (w t) := by linarith [(htau t).1]
  have hw2 : |((w t).2 : ℝ)| ≤ 4096 * (t.val : ℝ) * B_det := by
    have h1 := hratio_le t
    rw [abs_div, abs_of_pos htw_pos, div_le_iff₀ htw_pos] at h1
    have h2 : 256 * (t.val : ℝ) * B_det * tauPlusR rTilde (w t) ≤
        256 * (t.val : ℝ) * B_det * 16 :=
      mul_le_mul_of_nonneg_left (htau t).2 (by positivity)
    linarith
  have hw1 : |((w t).1 : ℝ)| ≤ 16 + 4096 * (t.val : ℝ) * B_det := by
    have hrew : ((w t).1 : ℝ) = tauPlusR rTilde (w t) - (1 - rTilde) * ((w t).2 : ℝ) := by
      unfold tauPlusR; ring
    rw [hrew]
    have htri := abs_sub (tauPlusR rTilde (w t)) ((1 - rTilde) * ((w t).2 : ℝ))
    rw [abs_of_pos htw_pos, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - rTilde)] at htri
    have h1r : (1 - rTilde) * |((w t).2 : ℝ)| ≤ 1 * |((w t).2 : ℝ)| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [(htau t).2]
  exact ⟨hw2, hw1⟩

/-- All valid `(p, lineCode)` pairs for primes `p ∈ P_i`. -/
def lineCodeSet (P_i : Finset ℕ) : Finset (ℕ × Option ℕ) :=
  P_i.biUnion fun p =>
    (insert (none : Option ℕ) ((Finset.range p).image some)).image fun ℓ => (p, ℓ)

/-- Valid per-window memory sets: subsets of `lineCodeSet P_i` of size `≤ M₀_mem` with at most
one stored projective line per prime `p`. -/
def validMemWindow (P_i : Finset ℕ) (M₀_mem : ℕ) : Finset (Finset (ℕ × Option ℕ)) :=
  (lineCodeSet P_i).powerset.filter fun m =>
    m.card ≤ M₀_mem ∧ ∀ x ∈ m, ∀ y ∈ m, x.1 = y.1 → x.2 = y.2

/-- Finite state space of the undamped continuous prime-lifetime model. -/
def modelStateFinset {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (M₀_mem : ℕ) (W_set : Finset Vec2) :
    Finset (Vec2 × (Fin k → Finset ℕ) × (Fin k → Finset (ℕ × Option ℕ))) :=
  (W_set ×ˢ (activeTuples P J ×ˢ Fintype.piFinset (fun i : Fin k => validMemWindow (P i) M₀_mem))).filter
    fun x =>
      (∀ i : Fin k, Disjoint (x.2.1 i) ((x.2.2 i).image Prod.fst)) ∧
      (∑ i : Fin k, (x.2.2 i).card) ≤ M₀_mem

/-- Subtype of valid continuous model states (automatically `Fintype` and `DecidableEq`). -/
abbrev ModelState {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (M₀_mem : ℕ) (W_set : Finset Vec2) :=
  { x // x ∈ modelStateFinset P J M₀_mem W_set }

lemma modelState_props {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (x : ModelState P J M₀_mem W_set) :
    x.val.1 ∈ W_set ∧
    (∀ i, x.val.2.1 i ⊆ P i ∧ (x.val.2.1 i).card = J i + 1) ∧
    (∀ i, x.val.2.2 i ⊆ lineCodeSet (P i) ∧ (x.val.2.2 i).card ≤ M₀_mem ∧
      ∀ a ∈ x.val.2.2 i, ∀ b ∈ x.val.2.2 i, a.1 = b.1 → a.2 = b.2) ∧
    (∀ i, Disjoint (x.val.2.1 i) ((x.val.2.2 i).image Prod.fst)) ∧
    (∑ i : Fin k, (x.val.2.2 i).card) ≤ M₀_mem := by
  have hx := x.property
  unfold modelStateFinset activeTuples validMemWindow at hx
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_powersetCard, Finset.mem_powerset] at hx
  exact ⟨hx.1.1, hx.1.2.1, hx.1.2.2, hx.2.1, hx.2.2⟩

/-- Undamped model state measure `μ(w, c, m) = ∏_i ((J i + 1)! * windowStateWeight (V_i i) (c i) (dom (m i)))`. -/
noncomputable def modelMeasure {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (V_i : Fin k → ℝ)
    (x : ModelState P J M₀_mem W_set) : ℝ :=
  ∏ i : Fin k,
    ((J i + 1).factorial : ℝ) *
      windowStateWeight (V_i i) (x.val.2.1 i) ((x.val.2.2 i).image Prod.fst)

lemma modelMeasure_pos {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} {V_i : Fin k → ℝ} (hV : ∀ i, 0 < V_i i)
    (x : ModelState P J M₀_mem W_set) :
    0 < modelMeasure V_i x := by
  unfold modelMeasure windowStateWeight
  refine Finset.prod_pos fun i _ => mul_pos (by exact_mod_cast Nat.factorial_pos _)
    (mul_pos (Finset.prod_pos fun p _ => by unfold primeWeight; positivity [hV i])
      (Finset.prod_pos fun p _ => by unfold primeWeight; positivity [hV i]))

/-! ### 3A.3 Model Transition Kernel `modelKernelBlock`, `H_raw`, Adjoint Swap & Target Count -/

/-- Raw diagonal kernel `H_raw(t̃; a, b) = ψ₁(t̃ / Y) * δ_{t̃ = b - a}`. -/
noncomputable def H_raw (Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) : ℂ :=
  ((ψ₁ ((t_tilde : ℝ) / Y) : ℝ) : ℂ) * (if t_tilde = b - a then (1 : ℂ) else 0)

lemma H_min_eq_H_raw_sub_H_maj (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) :
    H_min L_val A₀ Y ψ₁ t_tilde a b =
      H_raw Y ψ₁ t_tilde a b - H_maj L_val A₀ Y ψ₁ t_tilde a b := by
  have h := H_maj_add_H_min_general L_val A₀ Y ψ₁ t_tilde a b
  unfold H_raw
  linear_combination h

lemma H_raw_symm {Y : ℝ} {ψ₁ : ℝ → ℝ} (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) (t_tilde a b : ℤ) :
    H_raw Y ψ₁ (-t_tilde) b a = H_raw Y ψ₁ t_tilde a b := by
  unfold H_raw
  have hneg : ((-t_tilde : ℤ) : ℝ) / Y = -((t_tilde : ℝ) / Y) := by push_cast; ring
  have hiff : (-t_tilde = a - b) ↔ (t_tilde = b - a) := by omega
  rw [hneg, hψ_even]
  simp only [hiff]

lemma H_raw_norm_le {Y : ℝ} {ψ₁ : ℝ → ℝ} (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (t_tilde a b : ℤ) :
    ‖H_raw Y ψ₁ t_tilde a b‖ ≤ if t_tilde = b - a then 1 else 0 := by
  unfold H_raw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bdd _).1]
  split_ifs
  · simpa using (hψ_bdd _).2
  · simp

/-- Unified `(S, I)`-block kernel of the continuous prime-lifetime model operator, with an
optional birth-phase twist `tw : Fin k → ℕ → ℂ` (set `tw := fun _ _ => 1` for the unmodified
operator `E`). -/
noncomputable def modelKernelBlock {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (Y D rTilde : ℝ) (η_Y : ℕ → ℝ)
    (K_edge : ℤ → ℤ → ℤ → ℂ) (tw : Fin k → ℕ → ℂ)
    (S I : Finset (Fin k))
    (x y : ModelState P J M₀_mem W_set) : ℂ :=
  let w := x.val.1
  let c := x.val.2.1
  let m := x.val.2.2
  let w' := y.val.1
  let c' := y.val.2.1
  let m' := y.val.2.2
  if isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
     isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde) then
    ((1 / (shimProd J : ℝ) : ℝ) : ℂ) *
      ∑ b_vec ∈ Fintype.piFinset c,
        let d_tuple : Fin k → Finset ℕ := fun i => (c i).erase (b_vec i)
        let d : ℕ := tupleProd d_tuple
        if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' then
          ((D / (d : ℝ) : ℝ) : ℂ) *
            ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
              if (c' = fun i => insert (a_vec i) (d_tuple i)) ∧
                 (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                               else a_vec i ∉ (m i).image Prod.fst) ∧
                 (m' = fun i =>
                   (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
                   (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i)) then
                let a : ℕ := ∏ i : Fin k, a_vec i
                let b : ℕ := ∏ i : Fin k, b_vec i
                (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
                  ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
                  ((η_Y a * η_Y b : ℝ) : ℂ) *
                  K_edge (det2 w w' / (d : ℤ)) (a : ℤ) (b : ℤ)
              else 0
        else 0
  else 0

/-- Helper: memory-domain projection commutes with erase/insert when each prime has a unique line. -/
private lemma memWindow_dom_update {m : Finset (ℕ × Option ℕ)}
    (huniq : ∀ a ∈ m, ∀ b ∈ m, a.1 = b.1 → a.2 = b.2)
    {a b : ℕ} {ℓa ℓb : Option ℕ}
    (hb_not : b ∉ m.image Prod.fst)
    (inS inI : Prop) [Decidable inS] [Decidable inI]
    (hI_mem : if inI then (a, ℓa) ∈ m else a ∉ m.image Prod.fst) :
    let m' := (if inS then insert (b, ℓb) else id) (if inI then m.erase (a, ℓa) else m)
    m'.image Prod.fst =
      (if inS then insert b else id) (if inI then (m.image Prod.fst).erase a else m.image Prod.fst) ∧
    (inI ↔ a ∈ m.image Prod.fst) ∧
    (if inS then (b, ℓb) ∈ m' else b ∉ m'.image Prod.fst) ∧
    (m = (if inI then insert (a, ℓa) else id) (if inS then m'.erase (b, ℓb) else m')) := by
  intro m'
  have hI_iff : inI ↔ a ∈ m.image Prod.fst := by
    by_cases hI : inI
    · simp only [hI, ↓reduceIte, true_iff] at hI_mem ⊢
      exact Finset.mem_image.mpr ⟨(a, ℓa), hI_mem, rfl⟩
    · simp only [hI, ↓reduceIte, false_iff] at hI_mem ⊢
      exact hI_mem
  have herase_dom : (m.erase (a, ℓa)).image Prod.fst = (m.image Prod.fst).erase a := by
    ext p
    simp only [Finset.mem_image, Finset.mem_erase, Prod.exists]
    constructor
    · rintro ⟨q, ℓ, ⟨hne, hmem⟩, rfl⟩
      refine ⟨?_, q, ℓ, hmem, rfl⟩
      intro hqa
      subst hqa
      by_cases hI : inI
      · simp only [hI, ↓reduceIte] at hI_mem
        have hℓ : ℓ = ℓa := huniq (q, ℓ) hmem (q, ℓa) hI_mem rfl
        exact hne (Prod.ext rfl hℓ)
      · simp only [hI, ↓reduceIte] at hI_mem
        exact hI_mem (Finset.mem_image.mpr ⟨(q, ℓ), hmem, rfl⟩)
    · rintro ⟨hne, q, ℓ, hmem, rfl⟩
      exact ⟨q, ℓ, ⟨fun h => hne (congrArg Prod.fst h), hmem⟩, rfl⟩
  have hb_not_er : (b, ℓb) ∉ m.erase (a, ℓa) := fun h =>
    hb_not (Finset.mem_image.mpr ⟨(b, ℓb), Finset.mem_of_mem_erase h, rfl⟩)
  have hb_not_m : (b, ℓb) ∉ m := fun h =>
    hb_not (Finset.mem_image.mpr ⟨(b, ℓb), h, rfl⟩)
  refine ⟨?_, hI_iff, ?_, ?_⟩
  · dsimp only [m']
    by_cases hS : inS <;> by_cases hI : inI <;>
      simp [hS, hI, Finset.image_insert, herase_dom]
  · dsimp only [m']
    by_cases hS : inS <;> by_cases hI : inI
    · simp [hS, hI]
    · simp [hS, hI]
    · simp only [hS, hI, ↓reduceIte, id_eq, herase_dom]
      exact fun h => hb_not (Finset.mem_of_mem_erase h)
    · simp only [hS, hI, ↓reduceIte, id_eq]
      exact hb_not
  · dsimp only [m']
    by_cases hS : inS <;> by_cases hI : inI
    · simp only [hS, hI, ↓reduceIte] at hI_mem ⊢
      rw [Finset.erase_insert hb_not_er, Finset.insert_erase hI_mem]
    · simp only [hS, hI, ↓reduceIte, id_eq]
      rw [Finset.erase_insert hb_not_m]
    · simp only [hS, hI, ↓reduceIte, id_eq] at hI_mem ⊢
      rw [Finset.insert_erase hI_mem]
    · simp [hS, hI]

/-- **Exact Adjoint-Swap Bound for `modelKernelBlock`** (with any symmetric kernel `K_edge` and
unit-modulus twists `‖tw i p‖ = 1` or `≤ 1` when `tw = 1`):
for `tw = fun _ _ => 1` (or any `∀ i p, ‖tw i p‖ = 1`),
`∑ x, (μ x / μ y) * ‖K S I x y‖ ≤ (max V_max V_min⁻¹)^k * ∑ x, ‖K I S y x‖`. -/
theorem modelKernelBlock_adjoint_col_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min V_max Y D rTilde : ℝ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i) (hV_hi : ∀ i, V_i i ≤ V_max)
    (η_Y : ℕ → ℝ) (K_edge : ℤ → ℤ → ℤ → ℂ)
    (hK_symm : ∀ t_tilde a b : ℤ, ‖K_edge (-t_tilde) b a‖ = ‖K_edge t_tilde a b‖)
    (tw : Fin k → ℕ → ℂ) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (S I : Finset (Fin k)) (y : ModelState P J M₀_mem W_set) :
    ∑ x : ModelState P J M₀_mem W_set,
        (modelMeasure V_i x / modelMeasure V_i y) *
          ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw S I x y‖ ≤
      (max V_max V_min⁻¹) ^ k *
        ∑ x : ModelState P J M₀_mem W_set,
          ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw I S y x‖ := by
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  -- Show `(μ x / μ y) * ‖K S I x y‖ = (∏_i swapRatio_i) * ‖K I S y x‖ ≤ (max V_max V_min⁻¹)^k * ‖K I S y x‖`.
  let R_SI : ℝ := ∏ i : Fin k,
    if i ∈ S ∧ i ∉ I then V_i i else if i ∉ S ∧ i ∈ I then (V_i i)⁻¹ else 1
  have hR_pos : 0 < R_SI := Finset.prod_pos fun i _ => by
    split_ifs
    · exact hV_pos i
    · exact inv_pos.mpr (hV_pos i)
    · exact zero_lt_one
  have hpt_eq :
      (modelMeasure V_i x / modelMeasure V_i y) *
          ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw S I x y‖ =
        R_SI * ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw I S y x‖ := by
    unfold modelKernelBlock
    by_cases hgood :
        isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
        isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)
    · have hgood' :
          isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
          isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) :=
        ⟨hgood.2, hgood.1⟩
      simp only [hgood.1, hgood.2, and_self, ↓reduceIte]
      set w := x.val.1
      set c := x.val.2.1
      set m := x.val.2.2
      set w' := y.val.1
      set c' := y.val.2.1
      set m' := y.val.2.2
      have hx_p := modelState_props x
      have hy_p := modelState_props y
      -- Note: for a fixed `(x, y)`, at most ONE `(b_vec, a_vec)` satisfies `c' = insert a (c.erase b)`
      -- unless `c = c'`, in which case no `(b_vec, a_vec)` with `a_vec i ∈ P i \ c i` satisfies `c' = c`!
      -- Even simpler: prove the exact termwise identity for EVERY `(b_vec, a_vec)` pair!
      -- Wait: `(x, y)` has `b_vec` and `a_vec` uniquely determined by `c` and `c'`:
      -- `b_vec i ∈ c i \ c' i` (unique since `|(c i).erase (b_vec i)| = J i` and `a_vec i ∉ c i`)!
      -- Let's show `c = c'` gives 0 on both sides, and otherwise there is at most one `(b_vec, a_vec)`!
      have huniq_step : ∀ (b₁ b₂ a₁ a₂ : Fin k → ℕ),
          (∀ i, b₁ i ∈ c i) → (∀ i, b₂ i ∈ c i) →
          (∀ i, a₁ i ∈ P i \ c i) → (∀ i, a₂ i ∈ P i \ c i) →
          (c' = fun i => insert (a₁ i) ((c i).erase (b₁ i))) →
          (c' = fun i => insert (a₂ i) ((c i).erase (b₂ i))) →
          b₁ = b₂ ∧ a₁ = a₂ := by
        intro b₁ b₂ a₁ a₂ hb₁ hb₂ ha₁ ha₂ hc₁ hc₂
        have ha_eq : a₁ = a₂ := by
          funext i
          have ha1_mem : a₁ i ∈ c' i := by rw [congrFun hc₁ i]; exact Finset.mem_insert_self _ _
          rw [congrFun hc₂ i, Finset.mem_insert] at ha1_mem
          rcases ha1_mem with h | h
          · exact h
          · exact absurd (Finset.mem_of_mem_erase h) (Finset.mem_sdiff.mp (ha₁ i)).2
        subst ha_eq
        refine ⟨funext fun i => ?_, rfl⟩
        by_contra hne
        have hb1_mem : b₁ i ∈ insert (a₁ i) ((c i).erase (b₂ i)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hb₁ i⟩)
        rw [← congrFun hc₂ i, congrFun hc₁ i, Finset.mem_insert] at hb1_mem
        rcases hb1_mem with h | h
        · exact (Finset.mem_sdiff.mp (ha₁ i)).2 (h ▸ hb₁ i)
        · exact (Finset.mem_erase.mp h).1 rfl
      have huniq_step' : ∀ (a₁ a₂ b₁ b₂ : Fin k → ℕ),
          (∀ i, a₁ i ∈ c' i) → (∀ i, a₂ i ∈ c' i) →
          (∀ i, b₁ i ∈ P i \ c' i) → (∀ i, b₂ i ∈ P i \ c' i) →
          (c = fun i => insert (b₁ i) ((c' i).erase (a₁ i))) →
          (c = fun i => insert (b₂ i) ((c' i).erase (a₂ i))) →
          a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hc₁ hc₂
        have hb_eq : b₁ = b₂ := by
          funext i
          have hb1_mem : b₁ i ∈ c i := by rw [congrFun hc₁ i]; exact Finset.mem_insert_self _ _
          rw [congrFun hc₂ i, Finset.mem_insert] at hb1_mem
          rcases hb1_mem with h | h
          · exact h
          · exact absurd (Finset.mem_of_mem_erase h) (Finset.mem_sdiff.mp (hb₁ i)).2
        subst hb_eq
        refine ⟨funext fun i => ?_, rfl⟩
        by_contra hne
        have ha1_mem : a₁ i ∈ insert (b₁ i) ((c' i).erase (a₂ i)) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, ha₁ i⟩)
        rw [← congrFun hc₂ i, congrFun hc₁ i, Finset.mem_insert] at ha1_mem
        rcases ha1_mem with h | h
        · exact (Finset.mem_sdiff.mp (hb₁ i)).2 (h ▸ ha₁ i)
        · exact (Finset.mem_erase.mp h).1 rfl
      by_cases hEx : ∃ (b_vec a_vec : Fin k → ℕ),
          (∀ i, b_vec i ∈ c i) ∧ (∀ i, a_vec i ∈ P i \ c i) ∧
          (c' = fun i => insert (a_vec i) ((c i).erase (b_vec i)))
      · obtain ⟨b₀, a₀, hb₀, ha₀, hc'_eq⟩ := hEx
        have hsw : ∀ i, a₀ i ∈ c' i ∧ b₀ i ∈ P i \ c' i ∧
            (c' i).erase (a₀ i) = (c i).erase (b₀ i) ∧
            insert (b₀ i) ((c' i).erase (a₀ i)) = c i := fun i => by
          have ha_not : a₀ i ∉ c i := (Finset.mem_sdiff.mp (ha₀ i)).2
          have ha_not_er : a₀ i ∉ (c i).erase (b₀ i) := fun h => ha_not (Finset.mem_of_mem_erase h)
          have hne : a₀ i ≠ b₀ i := fun h => ha_not (h ▸ hb₀ i)
          have ha_c' : a₀ i ∈ c' i := by rw [congrFun hc'_eq i]; exact Finset.mem_insert_self _ _
          have hb_not_c' : b₀ i ∉ c' i := by
            rw [congrFun hc'_eq i, Finset.mem_insert, Finset.mem_erase]
            rintro (h | ⟨h, _⟩)
            · exact hne h.symm
            · exact h rfl
          have her : (c' i).erase (a₀ i) = (c i).erase (b₀ i) := by
            rw [congrFun hc'_eq i, Finset.erase_insert ha_not_er]
          exact ⟨ha_c', Finset.mem_sdiff.mpr ⟨(hx_p.2.1 i).1 (hb₀ i), hb_not_c'⟩, her,
            by rw [her, Finset.insert_erase (hb₀ i)]⟩
        have hc_eq : c = fun i => insert (b₀ i) ((c' i).erase (a₀ i)) :=
          funext fun i => (hsw i).2.2.2.symm
        have hd_eq : (fun i => (c' i).erase (a₀ i)) = fun i => (c i).erase (b₀ i) :=
          funext fun i => (hsw i).2.2.1
        -- Collapse the double sums on both LHS and RHS to the unique pair `(b₀, a₀)` / `(a₀, b₀)`.
        have hLHS_collapse :
            ∑ b_vec ∈ Fintype.piFinset c,
              (if D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
                  (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
                  (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) ∣ det2 w w' then
                ((D / (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) : ℝ) : ℂ) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
                    if (c' = fun i => insert (a_vec i) ((c i).erase (b_vec i))) ∧
                       (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                                     else a_vec i ∉ (m i).image Prod.fst) ∧
                       (m' = fun i =>
                         (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
                         (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i)) then
                      (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
                        ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
                        ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                        K_edge (det2 w w' / (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ))
                          ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                    else 0
              else 0) =
            if D ≤ (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) ∧
               (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) < 2 * D ∧
               (tupleProd (fun i => (c i).erase (b₀ i)) : ℤ) ∣ det2 w w' ∧
               (∀ i : Fin k, if i ∈ I then (a₀ i, lineCode (a₀ i) w') ∈ m i
                             else a₀ i ∉ (m i).image Prod.fst) ∧
               (m' = fun i =>
                 (if i ∈ S then insert (b₀ i, lineCode (b₀ i) w) else id)
                 (if i ∈ I then (m i).erase (a₀ i, lineCode (a₀ i) w') else m i)) then
              ((D / (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) : ℝ) : ℂ) *
                ((∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a₀ i)) *
                  ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i) : ℝ) : ℂ) *
                  ((η_Y (∏ i, a₀ i) * η_Y (∏ i, b₀ i) : ℝ) : ℂ) *
                  K_edge (det2 w w' / (tupleProd (fun i => (c i).erase (b₀ i)) : ℤ))
                    ((∏ i, a₀ i : ℕ) : ℤ) ((∏ i, b₀ i : ℕ) : ℤ))
            else 0 := by
          rw [Finset.sum_eq_single b₀]
          · split_ifs with h1 h2 h3
            · congr 1
              rw [Finset.sum_eq_single a₀]
              · exact ite_eq_left ⟨hc'_eq, h2.2.2.2.1, h2.2.2.2.2⟩
              · intro a_vec ha_mem hne
                split_ifs with hcond
                · exact absurd (huniq_step b₀ b₀ a_vec a₀ hb₀ hb₀
                    (Fintype.mem_piFinset.mp ha_mem) ha₀ hcond.1 hc'_eq).2 hne
                · rfl
              · intro hnot; exact absurd (Fintype.mem_piFinset.mpr ha₀) hnot
            · convert mul_zero _
              refine Finset.sum_eq_zero fun a_vec ha_mem => ?_
              split_ifs with hcond
              · have ha_eq := (huniq_step b₀ b₀ a_vec a₀ hb₀ hb₀
                  (Fintype.mem_piFinset.mp ha_mem) ha₀ hcond.1 hc'_eq).2
                subst ha_eq
                exact absurd ⟨h1.1, h1.2.1, h1.2.2, hcond.2.1, hcond.2.2⟩ h2
              · rfl
            · exfalso; exact h1 ⟨h3.1, h3.2.1, h3.2.2.1⟩
            · rfl
          · intro b_vec hb_mem hne
            split_ifs with h1
            · convert mul_zero _
              refine Finset.sum_eq_zero fun a_vec ha_mem => ?_
              split_ifs with hcond
              · exact absurd (huniq_step b_vec b₀ a_vec a₀
                  (Fintype.mem_piFinset.mp hb_mem) hb₀
                  (Fintype.mem_piFinset.mp ha_mem) ha₀ hcond.1 hc'_eq).1 hne
              · rfl
            · rfl
          · intro hnot; exact absurd (Fintype.mem_piFinset.mpr hb₀) hnot
        have hRHS_collapse :
            ∑ a_vec ∈ Fintype.piFinset c',
              (if D ≤ (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) ∧
                  (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) < 2 * D ∧
                  (tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ) ∣ det2 w' w then
                ((D / (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) : ℝ) : ℂ) *
                  ∑ b_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c' i),
                    if (c = fun i => insert (b_vec i) ((c' i).erase (a_vec i))) ∧
                       (∀ i : Fin k, if i ∈ S then (b_vec i, lineCode (b_vec i) w) ∈ m' i
                                     else b_vec i ∉ (m' i).image Prod.fst) ∧
                       (m = fun i =>
                         (if i ∈ I then insert (a_vec i, lineCode (a_vec i) w') else id)
                         (if i ∈ S then (m' i).erase (b_vec i, lineCode (b_vec i) w) else m' i)) then
                      (∏ i : Fin k, if i ∈ S then (1 : ℂ) else tw i (b_vec i)) *
                        ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b_vec i) : ℝ) : ℂ) *
                        ((η_Y (∏ i, b_vec i) * η_Y (∏ i, a_vec i) : ℝ) : ℂ) *
                        K_edge (det2 w' w / (tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ))
                          ((∏ i, b_vec i : ℕ) : ℤ) ((∏ i, a_vec i : ℕ) : ℤ)
                    else 0
              else 0) =
            if D ≤ (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) ∧
               (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) < 2 * D ∧
               (tupleProd (fun i => (c' i).erase (a₀ i)) : ℤ) ∣ det2 w' w ∧
               (∀ i : Fin k, if i ∈ S then (b₀ i, lineCode (b₀ i) w) ∈ m' i
                             else b₀ i ∉ (m' i).image Prod.fst) ∧
               (m = fun i =>
                 (if i ∈ I then insert (a₀ i, lineCode (a₀ i) w') else id)
                 (if i ∈ S then (m' i).erase (b₀ i, lineCode (b₀ i) w) else m' i)) then
              ((D / (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) : ℝ) : ℂ) *
                ((∏ i : Fin k, if i ∈ S then (1 : ℂ) else tw i (b₀ i)) *
                  ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i) : ℝ) : ℂ) *
                  ((η_Y (∏ i, b₀ i) * η_Y (∏ i, a₀ i) : ℝ) : ℂ) *
                  K_edge (det2 w' w / (tupleProd (fun i => (c' i).erase (a₀ i)) : ℤ))
                    ((∏ i, b₀ i : ℕ) : ℤ) ((∏ i, a₀ i : ℕ) : ℤ))
            else 0 := by
          rw [Finset.sum_eq_single a₀]
          · split_ifs with h1 h2 h3
            · congr 1
              rw [Finset.sum_eq_single b₀]
              · exact ite_eq_left ⟨hc_eq, h2.2.2.2.1, h2.2.2.2.2⟩
              · intro b_vec hb_mem hne
                split_ifs with hcond
                · exact absurd (huniq_step' a₀ a₀ b_vec b₀ (fun i => (hsw i).1) (fun i => (hsw i).1)
                    (Fintype.mem_piFinset.mp hb_mem) (fun i => (hsw i).2.1) hcond.1 hc_eq).2 hne
                · rfl
              · intro hnot; exact absurd (Fintype.mem_piFinset.mpr fun i => (hsw i).2.1) hnot
            · convert mul_zero _
              refine Finset.sum_eq_zero fun b_vec hb_mem => ?_
              split_ifs with hcond
              · have hb_eq := (huniq_step' a₀ a₀ b_vec b₀ (fun i => (hsw i).1) (fun i => (hsw i).1)
                  (Fintype.mem_piFinset.mp hb_mem) (fun i => (hsw i).2.1) hcond.1 hc_eq).2
                subst hb_eq
                exact absurd ⟨h1.1, h1.2.1, h1.2.2, hcond.2.1, hcond.2.2⟩ h2
              · rfl
            · exfalso; exact h1 ⟨h3.1, h3.2.1, h3.2.2.1⟩
            · rfl
          · intro a_vec ha_mem hne
            split_ifs with h1
            · convert mul_zero _
              refine Finset.sum_eq_zero fun b_vec hb_mem => ?_
              split_ifs with hcond
              · exact absurd (huniq_step' a_vec a₀ b_vec b₀
                  (Fintype.mem_piFinset.mp ha_mem) (fun i => (hsw i).1)
                  (Fintype.mem_piFinset.mp hb_mem) (fun i => (hsw i).2.1) hcond.1 hc_eq).1 hne
              · rfl
            · rfl
          · intro hnot; exact absurd (Fintype.mem_piFinset.mpr fun i => (hsw i).1) hnot
        rw [hLHS_collapse, hRHS_collapse]
        -- Show the two `if` conditions are equivalent via `memWindow_dom_update`.
        have hcond_iff :
            (D ≤ (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) ∧
             (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) < 2 * D ∧
             (tupleProd (fun i => (c i).erase (b₀ i)) : ℤ) ∣ det2 w w' ∧
             (∀ i : Fin k, if i ∈ I then (a₀ i, lineCode (a₀ i) w') ∈ m i
                           else a₀ i ∉ (m i).image Prod.fst) ∧
             (m' = fun i =>
               (if i ∈ S then insert (b₀ i, lineCode (b₀ i) w) else id)
               (if i ∈ I then (m i).erase (a₀ i, lineCode (a₀ i) w') else m i))) ↔
            (D ≤ (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) ∧
             (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) < 2 * D ∧
             (tupleProd (fun i => (c' i).erase (a₀ i)) : ℤ) ∣ det2 w' w ∧
             (∀ i : Fin k, if i ∈ S then (b₀ i, lineCode (b₀ i) w) ∈ m' i
                           else b₀ i ∉ (m' i).image Prod.fst) ∧
             (m = fun i =>
               (if i ∈ I then insert (a₀ i, lineCode (a₀ i) w') else id)
               (if i ∈ S then (m' i).erase (b₀ i, lineCode (b₀ i) w) else m' i))) := by
          rw [hd_eq]
          have hdvd_iff : (tupleProd (fun i => (c i).erase (b₀ i)) : ℤ) ∣ det2 w w' ↔
              (tupleProd (fun i => (c i).erase (b₀ i)) : ℤ) ∣ det2 w' w := by
            rw [det2_antisymm w' w, dvd_neg]
          refine and_congr_right fun _ => and_congr_right fun _ => and_congr hdvd_iff ?_
          constructor
          · rintro ⟨hI_m, hm'_eq⟩
            refine ⟨fun i => ?_, funext fun i => ?_⟩
            · have hu := memWindow_dom_update (hx_p.2.2.1 i).2.2 (ℓb := lineCode (b₀ i) w)
                (Finset.disjoint_left.mp (hx_p.2.2.2.1 i) (hb₀ i)) (i ∈ S) (i ∈ I) (hI_m i)
              rw [congrFun hm'_eq i]; exact hu.2.2.1
            · have hu := memWindow_dom_update (hx_p.2.2.1 i).2.2 (ℓb := lineCode (b₀ i) w)
                (Finset.disjoint_left.mp (hx_p.2.2.2.1 i) (hb₀ i)) (i ∈ S) (i ∈ I) (hI_m i)
              rw [congrFun hm'_eq i]; exact hu.2.2.2
          · rintro ⟨hS_m', hm_eq⟩
            refine ⟨fun i => ?_, funext fun i => ?_⟩
            · have hu := memWindow_dom_update (hy_p.2.2.1 i).2.2 (ℓb := lineCode (a₀ i) w')
                (Finset.disjoint_left.mp (hy_p.2.2.2.1 i) (hsw i).1) (i ∈ I) (i ∈ S) (hS_m' i)
              rw [congrFun hm_eq i]; exact hu.2.2.1
            · have hu := memWindow_dom_update (hy_p.2.2.1 i).2.2 (ℓb := lineCode (a₀ i) w')
                (Finset.disjoint_left.mp (hy_p.2.2.2.1 i) (hsw i).1) (i ∈ I) (i ∈ S) (hS_m' i)
              rw [congrFun hm_eq i]; exact hu.2.2.2
        by_cases hcond :
            D ≤ (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) ∧
            (tupleProd (fun i => (c i).erase (b₀ i)) : ℝ) < 2 * D ∧
            (tupleProd (fun i => (c i).erase (b₀ i)) : ℤ) ∣ det2 w w' ∧
            (∀ i : Fin k, if i ∈ I then (a₀ i, lineCode (a₀ i) w') ∈ m i
                          else a₀ i ∉ (m i).image Prod.fst) ∧
            (m' = fun i =>
              (if i ∈ S then insert (b₀ i, lineCode (b₀ i) w) else id)
              (if i ∈ I then (m i).erase (a₀ i, lineCode (a₀ i) w') else m i))
        · have hcond' := hcond_iff.mp hcond
          rw [ite_eq_left hcond, ite_eq_left hcond', hd_eq]
          set d := tupleProd (fun i => (c i).erase (b₀ i))
          have htw1 : ‖∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a₀ i)‖ = 1 := by
            rw [norm_prod]
            refine Finset.prod_eq_one fun i _ => ?_
            split_ifs
            · exact norm_one
            · exact htw_one i (a₀ i)
          have htw2 : ‖∏ i : Fin k, if i ∈ S then (1 : ℂ) else tw i (b₀ i)‖ = 1 := by
            rw [norm_prod]
            refine Finset.prod_eq_one fun i _ => ?_
            split_ifs
            · exact norm_one
            · exact htw_one i (b₀ i)
          have hK_eq : ‖K_edge (det2 w' w / (d : ℤ)) ((∏ i, b₀ i : ℕ) : ℤ) ((∏ i, a₀ i : ℕ) : ℤ)‖ =
              ‖K_edge (det2 w w' / (d : ℤ)) ((∏ i, a₀ i : ℕ) : ℤ) ((∏ i, b₀ i : ℕ) : ℤ)‖ := by
            have hneg : det2 w' w / (d : ℤ) = -(det2 w w' / (d : ℤ)) := by
              rw [det2_antisymm w' w]
              exact Int.neg_ediv_of_dvd hcond.2.2.1
            rw [hneg, hK_symm]
          have hws1_pos : 0 < ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i) :=
            Finset.prod_pos fun i _ => by
              unfold windowStepWeight primeWeight
              split_ifs <;> positivity [hV_pos i]
          have hws2_pos : 0 < ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i) :=
            Finset.prod_pos fun i _ => by
              unfold windowStepWeight primeWeight
              split_ifs <;> positivity [hV_pos i]
          have hratio_id :
              (modelMeasure V_i x / modelMeasure V_i y) *
                (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i)) =
              R_SI * (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i)) := by
            have hdiv : (modelMeasure V_i x * ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i)) /
                (modelMeasure V_i y * ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i)) = R_SI := by
              unfold modelMeasure
              dsimp only [R_SI]
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              have hfac_ne : ((J i + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
              have hu := memWindow_dom_update (hx_p.2.2.1 i).2.2 (ℓb := lineCode (b₀ i) w)
                (Finset.disjoint_left.mp (hx_p.2.2.2.1 i) (hb₀ i)) (i ∈ S) (i ∈ I) (hcond.2.2.2.1 i)
              have hswap_i := lifetime_adjoint_swap (hV_pos i).ne' (hb₀ i)
                (Finset.mem_sdiff.mp (ha₀ i)).2 (hx_p.2.2.2.1 i) (i ∈ S) (i ∈ I) hu.2.1
              have hc'_i : y.val.2.1 i = insert (a₀ i) ((c i).erase (b₀ i)) := congrFun hc'_eq i
              have hm'_i : (y.val.2.2 i).image Prod.fst =
                  (if i ∈ S then insert (b₀ i) else id)
                    (if i ∈ I then ((m i).image Prod.fst).erase (a₀ i) else (m i).image Prod.fst) := by
                change (m' i).image Prod.fst = _
                rw [congrFun hcond.2.2.2.2 i]; exact hu.1
              rw [hc'_i, hm'_i]
              calc (((J i + 1).factorial : ℝ) * windowStateWeight (V_i i) (c i) ((m i).image Prod.fst) *
                      windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i)) /
                    (((J i + 1).factorial : ℝ) *
                      windowStateWeight (V_i i) (insert (a₀ i) ((c i).erase (b₀ i)))
                        ((if i ∈ S then insert (b₀ i) else id)
                          (if i ∈ I then ((m i).image Prod.fst).erase (a₀ i) else (m i).image Prod.fst)) *
                      windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i))
                  = (windowStateWeight (V_i i) (c i) ((m i).image Prod.fst) *
                      windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i)) /
                    (windowStateWeight (V_i i) (insert (a₀ i) ((c i).erase (b₀ i)))
                        ((if i ∈ S then insert (b₀ i) else id)
                          (if i ∈ I then ((m i).image Prod.fst).erase (a₀ i) else (m i).image Prod.fst)) *
                      windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i)) := by
                    rw [mul_assoc ((J i + 1).factorial : ℝ), mul_assoc ((J i + 1).factorial : ℝ),
                      mul_div_mul_left _ _ hfac_ne]
                _ = _ := hswap_i
            have hμy_ne : modelMeasure V_i y ≠ 0 := (modelMeasure_pos hV_pos y).ne'
            have h2 := (div_eq_iff (mul_ne_zero hμy_ne hws2_pos.ne')).mp hdiv
            field_simp [hμy_ne]
            linarith
          simp only [norm_mul, htw1, htw2, one_mul, hK_eq, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hws1_pos, abs_of_pos hws2_pos, mul_comm |η_Y (∏ i, b₀ i)|]
          calc (modelMeasure V_i x / modelMeasure V_i y) *
                (|1 / (shimProd J : ℝ)| *
                  (|D / (d : ℝ)| *
                    ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i)) *
                      (|η_Y (∏ i, a₀ i)| * |η_Y (∏ i, b₀ i)|) *
                      ‖K_edge (det2 w w' / (d : ℤ)) ((∏ i, a₀ i : ℕ) : ℤ) ((∏ i, b₀ i : ℕ) : ℤ)‖)))
              = ((modelMeasure V_i x / modelMeasure V_i y) *
                  (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a₀ i))) *
                (|1 / (shimProd J : ℝ)| * |D / (d : ℝ)| *
                  (|η_Y (∏ i, a₀ i)| * |η_Y (∏ i, b₀ i)|) *
                  ‖K_edge (det2 w w' / (d : ℤ)) ((∏ i, a₀ i : ℕ) : ℤ) ((∏ i, b₀ i : ℕ) : ℤ)‖) := by ring
            _ = (R_SI * (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i))) *
                (|1 / (shimProd J : ℝ)| * |D / (d : ℝ)| *
                  (|η_Y (∏ i, a₀ i)| * |η_Y (∏ i, b₀ i)|) *
                  ‖K_edge (det2 w w' / (d : ℤ)) ((∏ i, a₀ i : ℕ) : ℤ) ((∏ i, b₀ i : ℕ) : ℤ)‖) := by
                rw [hratio_id]
            _ = R_SI *
                (|1 / (shimProd J : ℝ)| *
                  (|D / (d : ℝ)| *
                    ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b₀ i)) *
                      (|η_Y (∏ i, a₀ i)| * |η_Y (∏ i, b₀ i)|) *
                      ‖K_edge (det2 w w' / (d : ℤ)) ((∏ i, a₀ i : ℕ) : ℤ) ((∏ i, b₀ i : ℕ) : ℤ)‖))) := by ring
        · have hcond' : ¬ (D ≤ (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) ∧
              (tupleProd (fun i => (c' i).erase (a₀ i)) : ℝ) < 2 * D ∧
              (tupleProd (fun i => (c' i).erase (a₀ i)) : ℤ) ∣ det2 w' w ∧
              (∀ i : Fin k, if i ∈ S then (b₀ i, lineCode (b₀ i) w) ∈ m' i
                            else b₀ i ∉ (m' i).image Prod.fst) ∧
              (m = fun i =>
                (if i ∈ I then insert (a₀ i, lineCode (a₀ i) w') else id)
                (if i ∈ S then (m' i).erase (b₀ i, lineCode (b₀ i) w) else m' i))) :=
            fun h => hcond (hcond_iff.mpr h)
          rw [ite_eq_right hcond, ite_eq_right hcond']
          simp
      · -- Neither `(x, y)` nor `(y, x)` has a valid `c ↔ c'` single-prime swap!
        have hLHS0 :
            ∑ b_vec ∈ Fintype.piFinset c,
              (if D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
                  (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
                  (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) ∣ det2 w w' then
                ((D / (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) : ℝ) : ℂ) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
                    if (c' = fun i => insert (a_vec i) ((c i).erase (b_vec i))) ∧
                       (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                                     else a_vec i ∉ (m i).image Prod.fst) ∧
                       (m' = fun i =>
                         (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
                         (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i)) then
                      (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
                        ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
                        ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                        K_edge (det2 w w' / (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ))
                          ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                    else 0
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun b_vec hb => ?_
          split_ifs
          · convert mul_zero _
            refine Finset.sum_eq_zero fun a_vec ha => ?_
            split_ifs with hc
            · exact absurd ⟨b_vec, a_vec, Fintype.mem_piFinset.mp hb, Fintype.mem_piFinset.mp ha, hc.1⟩ hEx
            · rfl
          · rfl
        have hRHS0 :
            ∑ a_vec ∈ Fintype.piFinset c',
              (if D ≤ (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) ∧
                  (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) < 2 * D ∧
                  (tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ) ∣ det2 w' w then
                ((D / (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) : ℝ) : ℂ) *
                  ∑ b_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c' i),
                    if (c = fun i => insert (b_vec i) ((c' i).erase (a_vec i))) ∧
                       (∀ i : Fin k, if i ∈ S then (b_vec i, lineCode (b_vec i) w) ∈ m' i
                                     else b_vec i ∉ (m' i).image Prod.fst) ∧
                       (m = fun i =>
                         (if i ∈ I then insert (a_vec i, lineCode (a_vec i) w') else id)
                         (if i ∈ S then (m' i).erase (b_vec i, lineCode (b_vec i) w) else m' i)) then
                      (∏ i : Fin k, if i ∈ S then (1 : ℂ) else tw i (b_vec i)) *
                        ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ I) (i ∈ S) (b_vec i) : ℝ) : ℂ) *
                        ((η_Y (∏ i, b_vec i) * η_Y (∏ i, a_vec i) : ℝ) : ℂ) *
                        K_edge (det2 w' w / (tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ))
                          ((∏ i, b_vec i : ℕ) : ℤ) ((∏ i, a_vec i : ℕ) : ℤ)
                    else 0
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun a_vec ha => ?_
          split_ifs
          · convert mul_zero _
            refine Finset.sum_eq_zero fun b_vec hb => ?_
            split_ifs with hc
            · exfalso
              apply hEx
              refine ⟨b_vec, a_vec, fun i => ?_, fun i => ?_, funext fun i => ?_⟩
              · rw [congrFun hc.1 i]; exact Finset.mem_insert_self _ _
              · have ha_c' := Fintype.mem_piFinset.mp ha i
                have hb_not := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hb i)).2
                have hne : b_vec i ≠ a_vec i := fun h => hb_not (h ▸ ha_c')
                refine Finset.mem_sdiff.mpr ⟨(hy_p.2.1 i).1 ha_c', ?_⟩
                rw [congrFun hc.1 i, Finset.mem_insert, Finset.mem_erase]
                rintro (h | ⟨h, _⟩)
                · exact hne h.symm
                · exact h rfl
              · have ha_c' := Fintype.mem_piFinset.mp ha i
                have hb_not := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp hb i)).2
                have hb_not_er : b_vec i ∉ (c' i).erase (a_vec i) := fun h => hb_not (Finset.mem_of_mem_erase h)
                rw [congrFun hc.1 i, Finset.erase_insert hb_not_er, Finset.insert_erase ha_c']
            · rfl
          · rfl
        rw [hLHS0, hRHS0]
        simp
    · have hgood' : ¬ (isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
          isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)) :=
        fun h => hgood ⟨h.2, h.1⟩
      rw [ite_eq_right hgood, ite_eq_right hgood']
      simp
  rw [hpt_eq]
  have hR_le : R_SI ≤ (max V_max V_min⁻¹) ^ k := by
    dsimp only [R_SI]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hV_le : V_min ≤ V_max :=
        le_trans (hV_lo ⟨0, Nat.pos_of_ne_zero hk0⟩) (hV_hi ⟨0, Nat.pos_of_ne_zero hk0⟩)
      have h1_le : (1 : ℝ) ≤ max V_max V_min⁻¹ := by
        rcases le_total 1 V_max with h1 | h1
        · exact le_trans h1 (le_max_left _ _)
        · exact le_trans ((one_le_inv₀ hV_min).mpr (le_trans hV_le h1)) (le_max_right _ _)
      calc (∏ i : Fin k, if i ∈ S ∧ i ∉ I then V_i i else if i ∉ S ∧ i ∈ I then (V_i i)⁻¹ else 1)
          ≤ ∏ _i : Fin k, max V_max V_min⁻¹ := by
            refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
            · split_ifs
              · exact (hV_pos i).le
              · exact inv_nonneg.mpr (hV_pos i).le
              · exact zero_le_one
            · split_ifs
              · exact le_trans (hV_hi i) (le_max_left _ _)
              · exact le_trans (inv_anti₀ hV_min (hV_lo i)) (le_max_right _ _)
              · exact h1_le
        _ = (max V_max V_min⁻¹) ^ k := by simp [Finset.prod_const]
  exact mul_le_mul_of_nonneg_right hR_le (norm_nonneg _)

/-- For any primitive `w`, fixed determinant `j₁ : ℤ`, and `s ∈ [1, 16]`, at most `17` vectors
`w' ∈ W_set` satisfy `det2 w w' = j₁` and `tauPlusR r̃ w' / tauPlusR r̃ w ∈ [1/16, 16]`. -/
lemma card_targets_fixed_det2_le_17 {W_set : Finset Vec2} {w : Vec2} {j₁ : ℤ} {rTilde : ℝ}
    (hw : IsPrimitive w) (htau_pos : 0 < tauPlusR rTilde w) :
    (W_set.filter fun w' => det2 w w' = j₁ ∧
      (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde w ∧
      tauPlusR rTilde w' / tauPlusR rTilde w ≤ 16).card ≤ 17 := by
  let w_hat := bezoutComp w
  have hbez : det2 w w_hat = 1 := det2_bezoutComp hw
  let x₀ : ℝ := (j₁ : ℝ) * rhoRatio w w_hat rTilde
  let I_j0 : Finset ℤ := Finset.Icc ⌈(1 : ℝ) / 16 - x₀⌉ ⌊(16 : ℝ) - x₀⌋
  have hsub :
      (W_set.filter fun w' => det2 w w' = j₁ ∧
        (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde w ∧
        tauPlusR rTilde w' / tauPlusR rTilde w ≤ 16) ⊆
      I_j0.image fun j₀ => (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2) := by
    intro w' hw'
    rcases (Finset.mem_filter.mp hw').2 with ⟨hdet, hlo, hhi⟩
    obtain ⟨j₀, hj₀⟩ := (det2_eq_iff_linear_comb hbez j₁).mp hdet
    refine Finset.mem_image.mpr ⟨j₀, ?_, hj₀.symm⟩
    have hrat : tauPlusR rTilde w' / tauPlusR rTilde w = (j₀ : ℝ) + x₀ := by
      rw [hj₀]
      dsimp only [x₀]
      unfold rhoRatio
      rw [div_eq_iff htau_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ htau_pos.ne']
      unfold tauPlusR; dsimp only; push_cast; ring
    rw [hrat] at hlo hhi
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  calc _ ≤ (I_j0.image fun j₀ => (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2)).card :=
        Finset.card_le_card hsub
    _ ≤ I_j0.card := Finset.card_image_le
    _ ≤ 17 := by
        dsimp only [I_j0]
        rw [Int.card_Icc]
        have h1 : (1 : ℝ) / 16 - x₀ ≤ (⌈(1 : ℝ) / 16 - x₀⌉ : ℝ) := Int.le_ceil _
        have h2 : (⌊(16 : ℝ) - x₀⌋ : ℝ) ≤ 16 - x₀ := Int.floor_le _
        have hdiff : ((⌊(16 : ℝ) - x₀⌋ - ⌈(1 : ℝ) / 16 - x₀⌉ : ℤ) : ℝ) ≤ 16 := by
          push_cast; linarith
        have hdiffZ : (⌊(16 : ℝ) - x₀⌋ : ℤ) - (⌈(1 : ℝ) / 16 - x₀⌉ : ℤ) ≤ 16 := by
          exact_mod_cast hdiff
        omega

end ContinuousModelSpace

/-! ### 3A.4 Single-Step `unlink-min` Operator Norm Bound (`S = I = ∅`) -/

section UnlinkMinNorm

/-- Orthogonality of `eReal (θ * k)` on `[0, 1)` for integer frequencies `k : ℤ`. -/
private lemma integral_Ico_eReal_int (k : ℤ) :
    ∫ θ in Set.Ico (0 : ℝ) 1, eReal (θ * (k : ℝ)) = if k = 0 then (1 : ℂ) else 0 := by
  have hIco : ∫ θ in Set.Ico (0 : ℝ) 1, eReal (θ * (k : ℝ)) =
      ∫ θ in (0 : ℝ)..1, eReal (θ * (k : ℝ)) := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [hIco]
  split_ifs with hk
  · subst hk; simp [eReal]
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (eReal (θ * (k : ℝ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 := h1.cexp.div_const c
      have heq : Complex.exp (c * (θ : ℂ)) * c / c = eReal (θ * (k : ℝ)) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        unfold eReal; congr 1; dsimp only [c]; push_cast; ring
      rwa [heq] at h2
    have hcont : Continuous (fun θ : ℝ => eReal (θ * (k : ℝ))) := by
      unfold eReal; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      have : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1, div_eq_mul_inv]

/-- Finite Parseval identity on `[0, 1)` for distinct integer frequencies `f : ι → ℤ`. -/
private lemma parseval_Ico_eReal {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (hf : Set.InjOn f (S : Set ι)) (c : ι → ℂ) :
    ∫ θ in Set.Ico (0 : ℝ) 1, ‖∑ i ∈ S, c i * eReal (θ * (f i : ℝ))‖ ^ 2 =
      ∑ i ∈ S, ‖c i‖ ^ 2 := by
  have hint_pair : ∀ i j : ι,
      IntegrableOn (fun θ : ℝ => c i * starRingEnd ℂ (c j) * eReal (θ * ((f i - f j : ℤ) : ℝ)))
        (Set.Ico (0 : ℝ) 1) volume := by
    intro i j
    have hcont : Continuous (fun θ : ℝ =>
        c i * starRingEnd ℂ (c j) * eReal (θ * ((f i - f j : ℤ) : ℝ))) := by
      unfold eReal; fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hpt : ∀ θ : ℝ,
      ‖∑ i ∈ S, c i * eReal (θ * (f i : ℝ))‖ ^ 2 =
        (∑ i ∈ S, ∑ j ∈ S,
          c i * starRingEnd ℂ (c j) * eReal (θ * ((f i - f j : ℤ) : ℝ))).re := by
    intro θ
    have hsq : (‖∑ i ∈ S, c i * eReal (θ * (f i : ℝ))‖ ^ 2 : ℝ) =
        ((∑ i ∈ S, c i * eReal (θ * (f i : ℝ))) *
          starRingEnd ℂ (∑ i ∈ S, c i * eReal (θ * (f i : ℝ)))).re := by
      rw [Complex.mul_conj']; norm_cast
    rw [hsq]
    congr 1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, star_eReal]
    have hexp : eReal (θ * (f i : ℝ)) * eReal (-(θ * (f j : ℝ))) =
        eReal (θ * ((f i - f j : ℤ) : ℝ)) := by
      rw [← eReal_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  simp_rw [hpt]
  have hint_sum : IntegrableOn (fun θ : ℝ =>
      ∑ i ∈ S, ∑ j ∈ S, c i * starRingEnd ℂ (c j) * eReal (θ * ((f i - f j : ℤ) : ℝ)))
      (Set.Ico (0 : ℝ) 1) volume :=
    integrable_finsetSum S fun i _ => integrable_finsetSum S fun j _ => hint_pair i j
  rw [show (∫ θ in Set.Ico (0 : ℝ) 1,
      (∑ i ∈ S, ∑ j ∈ S, c i * starRingEnd ℂ (c j) * eReal (θ * ((f i - f j : ℤ) : ℝ))).re) =
      (∫ θ in Set.Ico (0 : ℝ) 1,
        ∑ i ∈ S, ∑ j ∈ S, c i * starRingEnd ℂ (c j) * eReal (θ * ((f i - f j : ℤ) : ℝ))).re from
    Complex.reCLM.integral_comp_comm hint_sum]
  rw [integral_finsetSum S fun i _ => integrable_finsetSum S fun j _ => hint_pair i j]
  simp_rw [integral_finsetSum S fun j _ => hint_pair _ j, integral_const_mul, integral_Ico_eReal_int]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum, Finset.sum_eq_single i]
  · simp [Complex.mul_conj', ← Complex.ofReal_pow]
  · intro j hj hne
    have hfne : f i - f j ≠ 0 := by
      intro h0
      exact hne (hf (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) (sub_eq_zero.mp h0)).symm
    simp [hfne]
  · intro hnot; exact absurd hi hnot

/-- Finite Bessel inequality on measurable `A ⊆ [0, 1)` for distinct integer frequencies `f : ι → ℤ`. -/
private lemma bessel_Ico_eReal {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (hf : Set.InjOn f (S : Set ι)) {A : Set ℝ} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1) {g : ℝ → ℂ} (hg : Continuous g) :
    ∑ i ∈ S, ‖∫ θ in A, eReal (-(θ * (f i : ℝ))) * g θ‖ ^ 2 ≤
      ∫ θ in A, ‖g θ‖ ^ 2 := by
  let c : ι → ℂ := fun i => ∫ θ in A, eReal (-(θ * (f i : ℝ))) * g θ
  let P : ℝ → ℂ := fun θ => ∑ i ∈ S, c i * eReal (θ * (f i : ℝ))
  let G : ℝ → ℂ := A.indicator g
  have hP_cont : Continuous P := continuous_finsetSum S fun i _ => by
    unfold eReal; fun_prop
  have hG_int : IntegrableOn G (Set.Ico (0 : ℝ) 1) volume :=
    (hg.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator hA_meas
  have hG2_int : IntegrableOn (fun θ => ‖G θ‖ ^ 2) (Set.Ico (0 : ℝ) 1) volume := by
    have heq : (fun θ => ‖G θ‖ ^ 2) = A.indicator (fun θ => ‖g θ‖ ^ 2) := by
      ext θ; by_cases hθ : θ ∈ A <;> simp [G, hθ]
    rw [heq]
    exact ((hg.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator hA_meas
  have hP2_int : IntegrableOn (fun θ => ‖P θ‖ ^ 2) (Set.Ico (0 : ℝ) 1) volume :=
    (hP_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hcross_term_int : ∀ i ∈ S,
      IntegrableOn (fun θ => c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (G θ))
        (Set.Ico (0 : ℝ) 1) volume := by
    intro i _
    have hcont : Continuous (fun θ : ℝ => c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (g θ)) := by
      have h1 : Continuous (fun θ : ℝ => c i * eReal (θ * (f i : ℝ))) := by unfold eReal; fun_prop
      exact h1.mul (Complex.continuous_conj.comp hg)
    have heq : (fun θ : ℝ => c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (G θ)) =
        A.indicator (fun θ => c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (g θ)) := by
      ext θ; by_cases hθ : θ ∈ A <;> simp [G, hθ]
    rw [heq]
    exact (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator hA_meas
  have hcross_int : IntegrableOn (fun θ => (P θ * starRingEnd ℂ (G θ)).re)
      (Set.Ico (0 : ℝ) 1) volume := by
    have heq : (fun θ => P θ * starRingEnd ℂ (G θ)) =
        fun θ => ∑ i ∈ S, c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (G θ) := by
      ext θ; dsimp only [P]; rw [Finset.sum_mul]
    have hci : IntegrableOn (fun θ => P θ * starRingEnd ℂ (G θ)) (Set.Ico (0 : ℝ) 1) volume := by
      rw [heq]; exact integrable_finsetSum S hcross_term_int
    exact Complex.reCLM.integrable_comp hci
  have hnonneg : 0 ≤ ∫ θ in Set.Ico (0 : ℝ) 1, ‖G θ - P θ‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hexpand : ∀ θ : ℝ,
      ‖G θ - P θ‖ ^ 2 = ‖G θ‖ ^ 2 - 2 * (P θ * starRingEnd ℂ (G θ)).re + ‖P θ‖ ^ 2 := by
    intro θ
    have h1 : (‖G θ - P θ‖ ^ 2 : ℝ) = ((G θ - P θ) * starRingEnd ℂ (G θ - P θ)).re := by
      rw [Complex.mul_conj']; norm_cast
    have h2 : (‖G θ‖ ^ 2 : ℝ) = (G θ * starRingEnd ℂ (G θ)).re := by
      rw [Complex.mul_conj']; norm_cast
    have h3 : (‖P θ‖ ^ 2 : ℝ) = (P θ * starRingEnd ℂ (P θ)).re := by
      rw [Complex.mul_conj']; norm_cast
    have hconj : (G θ * starRingEnd ℂ (P θ)).re = (P θ * starRingEnd ℂ (G θ)).re := by
      have : starRingEnd ℂ (P θ * starRingEnd ℂ (G θ)) = G θ * starRingEnd ℂ (P θ) := by
        simp [mul_comm]
      rw [← this, Complex.conj_re]
    rw [h1, h2, h3, map_sub]
    have hmul : (G θ - P θ) * (starRingEnd ℂ (G θ) - starRingEnd ℂ (P θ)) =
        G θ * starRingEnd ℂ (G θ) - G θ * starRingEnd ℂ (P θ) -
        P θ * starRingEnd ℂ (G θ) + P θ * starRingEnd ℂ (P θ) := by ring
    rw [hmul, Complex.add_re, Complex.sub_re, Complex.sub_re, hconj]
    ring
  simp_rw [hexpand] at hnonneg
  have hsub_int : IntegrableOn (fun θ => ‖G θ‖ ^ 2 - 2 * (P θ * starRingEnd ℂ (G θ)).re)
      (Set.Ico (0 : ℝ) 1) volume := hG2_int.sub (hcross_int.const_mul 2)
  rw [integral_add hsub_int hP2_int,
    integral_sub hG2_int (hcross_int.const_mul 2), integral_const_mul] at hnonneg
  have hG2_eq : ∫ θ in Set.Ico (0 : ℝ) 1, ‖G θ‖ ^ 2 = ∫ θ in A, ‖g θ‖ ^ 2 := by
    have heq : (fun θ => ‖G θ‖ ^ 2) = A.indicator (fun θ => ‖g θ‖ ^ 2) := by
      ext θ; by_cases hθ : θ ∈ A <;> simp [G, hθ]
    rw [heq, setIntegral_indicator hA_meas, Set.inter_eq_right.mpr hA_sub]
  have hP2_eq : ∫ θ in Set.Ico (0 : ℝ) 1, ‖P θ‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 :=
    parseval_Ico_eReal S f hf c
  have hcross_eq : ∫ θ in Set.Ico (0 : ℝ) 1, (P θ * starRingEnd ℂ (G θ)).re =
      ∑ i ∈ S, ‖c i‖ ^ 2 := by
    have heq : (fun θ => P θ * starRingEnd ℂ (G θ)) =
        fun θ => ∑ i ∈ S, c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (G θ) := by
      ext θ; dsimp only [P]; rw [Finset.sum_mul]
    have hci : IntegrableOn (fun θ => P θ * starRingEnd ℂ (G θ)) (Set.Ico (0 : ℝ) 1) volume := by
      rw [heq]; exact integrable_finsetSum S hcross_term_int
    rw [show (∫ θ in Set.Ico (0 : ℝ) 1, (P θ * starRingEnd ℂ (G θ)).re) =
        (∫ θ in Set.Ico (0 : ℝ) 1, P θ * starRingEnd ℂ (G θ)).re from
      Complex.reCLM.integral_comp_comm hci]
    rw [heq, integral_finsetSum S hcross_term_int, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hind : (fun θ => c i * eReal (θ * (f i : ℝ)) * starRingEnd ℂ (G θ)) =
        A.indicator (fun θ => c i * (eReal (θ * (f i : ℝ)) * starRingEnd ℂ (g θ))) := by
      ext θ; by_cases hθ : θ ∈ A <;> simp [G, hθ, mul_assoc]
    rw [hind, setIntegral_indicator hA_meas, Set.inter_eq_right.mpr hA_sub, integral_const_mul]
    have hstar : ∫ θ in A, eReal (θ * (f i : ℝ)) * starRingEnd ℂ (g θ) = starRingEnd ℂ (c i) := by
      have hconj_int : ∫ θ in A, starRingEnd ℂ (eReal (-(θ * (f i : ℝ))) * g θ) =
          starRingEnd ℂ (∫ θ in A, eReal (-(θ * (f i : ℝ))) * g θ) := by
        exact integral_conj
      rw [← hconj_int]
      refine setIntegral_congr_fun hA_meas fun θ _ => ?_
      rw [map_mul, star_eReal, neg_neg]
    rw [hstar, Complex.mul_conj']
    norm_cast
  rw [hG2_eq, hP2_eq, hcross_eq] at hnonneg
  linarith

/-- Weighted integral `L²` Cauchy-Schwarz inequality (Minkowski substitute):
for any finite index set `S_fin`, measurable `E_set ⊆ ℝ`, integrable weight `w : ℝ → ℂ`, and
continuous bounded `H : ℝ → Ω → ℂ`,
if `∀ v ∈ E_set, ∑ ω ∈ S_fin, ‖H v ω‖² ≤ M² * B`, then
`∑ ω ∈ S_fin, ‖∫ v in E_set, w v * H v ω‖² ≤ ((∫ v in E_set, ‖w v‖) * M)² * B`. -/
private lemma weighted_integral_l2_bound {Ω : Type*} (S_fin : Finset Ω)
    {E_set : Set ℝ} (hE_meas : MeasurableSet E_set)
    {w : ℝ → ℂ} (hw_int : IntegrableOn w E_set volume)
    (H : ℝ → Ω → ℂ)
    (hH_cont : ∀ ω ∈ S_fin, Continuous (fun v => H v ω))
    (hH_bdd : ∀ ω ∈ S_fin, ∃ C : ℝ, ∀ v ∈ E_set, ‖H v ω‖ ≤ C)
    {M B : ℝ} (_hM : 0 ≤ M) (_hB : 0 ≤ B)
    (hL2 : ∀ v ∈ E_set, ∑ ω ∈ S_fin, ‖H v ω‖ ^ 2 ≤ M ^ 2 * B) :
    ∑ ω ∈ S_fin, ‖∫ v in E_set, w v * H v ω‖ ^ 2 ≤
      ((∫ v in E_set, ‖w v‖) * M) ^ 2 * B := by
  let I_w : ℝ := ∫ v in E_set, ‖w v‖
  have hIw_nn : 0 ≤ I_w := integral_nonneg fun _ => norm_nonneg _
  have hwH_int : ∀ ω ∈ S_fin, IntegrableOn (fun v => ‖w v‖ * ‖H v ω‖) E_set volume := by
    intro ω hω
    obtain ⟨C, hC⟩ := hH_bdd ω hω
    refine Integrable.mono' (hw_int.norm.const_mul (max C 0))
      (hw_int.norm.aestronglyMeasurable.mul (hH_cont ω hω).norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hE_meas] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC v hv).trans (le_max_left C 0)) (norm_nonneg _)
  have hwH2_int : ∀ ω ∈ S_fin, IntegrableOn (fun v => ‖w v‖ * ‖H v ω‖ ^ 2) E_set volume := by
    intro ω hω
    obtain ⟨C, hC⟩ := hH_bdd ω hω
    refine Integrable.mono' (hw_int.norm.const_mul ((max C 0) ^ 2))
      (hw_int.norm.aestronglyMeasurable.mul ((hH_cont ω hω).norm.pow 2).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hE_meas] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((hC v hv).trans (le_max_left C 0)) 2) (norm_nonneg _)
  have hterm : ∀ ω ∈ S_fin,
      ‖∫ v in E_set, w v * H v ω‖ ^ 2 ≤ I_w * ∫ v in E_set, ‖w v‖ * ‖H v ω‖ ^ 2 := by
    intro ω hω
    have hnorm : ‖∫ v in E_set, w v * H v ω‖ ≤ ∫ v in E_set, ‖w v‖ * ‖H v ω‖ := by
      calc ‖∫ v in E_set, w v * H v ω‖
          ≤ ∫ v in E_set, ‖w v * H v ω‖ := norm_integral_le_integral_norm _
        _ = ∫ v in E_set, ‖w v‖ * ‖H v ω‖ := by simp_rw [norm_mul]
    have hsq : ‖∫ v in E_set, w v * H v ω‖ ^ 2 ≤ (∫ v in E_set, ‖w v‖ * ‖H v ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hsq.trans ?_
    by_cases hIw0 : I_w = 0
    · have hae : (fun v => ‖w v‖) =ᵐ[volume.restrict E_set] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          hw_int.norm).mp hIw0
      have h0 : ∫ v in E_set, ‖w v‖ * ‖H v ω‖ = 0 := by
        have hzero_ae : (fun v => ‖w v‖ * ‖H v ω‖) =ᵐ[volume.restrict E_set] fun _ => (0 : ℝ) :=
          hae.mono fun v hv => by change ‖w v‖ = 0 at hv; simp [hv]
        rw [integral_congr_ae hzero_ae, integral_zero]
      rw [h0, hIw0]; norm_num
    · have hIw_pos : 0 < I_w := lt_of_le_of_ne hIw_nn (Ne.symm hIw0)
      let t : ℝ := (∫ v in E_set, ‖w v‖ * ‖H v ω‖) / I_w
      have hquad_nn : 0 ≤ ∫ v in E_set, ‖w v‖ * (‖H v ω‖ - t) ^ 2 :=
        integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
      have heq : (fun v => ‖w v‖ * (‖H v ω‖ - t) ^ 2) =
          fun v => (‖w v‖ * ‖H v ω‖ ^ 2 - (2 * t) * (‖w v‖ * ‖H v ω‖)) + t ^ 2 * ‖w v‖ := by
        ext v; ring
      have hsub_int : IntegrableOn (fun v => ‖w v‖ * ‖H v ω‖ ^ 2 - (2 * t) * (‖w v‖ * ‖H v ω‖))
          E_set volume := (hwH2_int ω hω).sub ((hwH_int ω hω).const_mul (2 * t))
      rw [heq, integral_add hsub_int (hw_int.norm.const_mul (t ^ 2)),
        integral_sub (hwH2_int ω hω) ((hwH_int ω hω).const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hquad_nn
      have hid : (∫ v in E_set, ‖w v‖ * ‖H v ω‖ ^ 2) -
          2 * t * (∫ v in E_set, ‖w v‖ * ‖H v ω‖) + t ^ 2 * I_w =
          (∫ v in E_set, ‖w v‖ * ‖H v ω‖ ^ 2) - (∫ v in E_set, ‖w v‖ * ‖H v ω‖) ^ 2 / I_w := by
        dsimp only [t]; field_simp [hIw_pos.ne']; ring
      have hquad2 : 0 ≤ (∫ v in E_set, ‖w v‖ * ‖H v ω‖ ^ 2) -
          (∫ v in E_set, ‖w v‖ * ‖H v ω‖) ^ 2 / I_w := by
        simpa only [I_w] using (hid ▸ hquad_nn)
      rw [sub_nonneg, div_le_iff₀ hIw_pos, mul_comm] at hquad2
      exact hquad2
  calc ∑ ω ∈ S_fin, ‖∫ v in E_set, w v * H v ω‖ ^ 2
      ≤ ∑ ω ∈ S_fin, (I_w * ∫ v in E_set, ‖w v‖ * ‖H v ω‖ ^ 2) := Finset.sum_le_sum hterm
    _ = I_w * ∑ ω ∈ S_fin, ∫ v in E_set, ‖w v‖ * ‖H v ω‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = I_w * ∫ v in E_set, ∑ ω ∈ S_fin, ‖w v‖ * ‖H v ω‖ ^ 2 := by
        rw [integral_finsetSum S_fin hwH2_int]
    _ = I_w * ∫ v in E_set, ‖w v‖ * ∑ ω ∈ S_fin, ‖H v ω‖ ^ 2 := by
        congr 1; refine setIntegral_congr_fun hE_meas fun v _ => (Finset.mul_sum _ _ _).symm
    _ ≤ I_w * ∫ v in E_set, ‖w v‖ * (M ^ 2 * B) := by
        refine mul_le_mul_of_nonneg_left ?_ hIw_nn
        refine setIntegral_mono_on ?_ (hw_int.norm.mul_const (M ^ 2 * B)) hE_meas fun v hv =>
          mul_le_mul_of_nonneg_left (hL2 v hv) (norm_nonneg _)
        have : (fun v => ‖w v‖ * ∑ ω ∈ S_fin, ‖H v ω‖ ^ 2) =
            fun v => ∑ ω ∈ S_fin, ‖w v‖ * ‖H v ω‖ ^ 2 := by
          ext v; exact Finset.mul_sum _ _ _
        rw [this]; exact integrable_finsetSum S_fin hwH2_int
    _ = I_w * (I_w * (M ^ 2 * B)) := by rw [integral_mul_const]
    _ = (I_w * M) ^ 2 * B := by ring

private lemma isMinorArc_neg {Q₀ Y ξ : ℝ} (h : IsMinorArc Q₀ Y ξ) : IsMinorArc Q₀ Y (-ξ) := by
  intro a q hq1 hqQ hcop
  have h1 := h (-a) q hq1 hqQ (by simpa [Int.natAbs_neg] using hcop)
  have heq : |-ξ - (a : ℝ) / (q : ℝ)| = |ξ - ((-a : ℤ) : ℝ) / (q : ℝ)| := by
    rw [← abs_neg (-ξ - (a : ℝ) / (q : ℝ))]; congr 1; push_cast; ring
  rwa [heq]

/-- Margin between `majorArcs` (radius `2 L^{A₀} / Y`) and `IsMinorArc` (radius `L^{A₀} / (q Y)`):
for every `θ ∈ [0, 1) \ majorArcs L_val A₀ Y` and every `|v| ≤ L_val ^ A₀`,
the shifted frequency `θ + v / Y` still satisfies `IsMinorArc (L_val ^ A₀) Y (θ + v / Y)`. -/
private lemma isMinorArc_add_div_Y {L_val A₀ Y θ v : ℝ}
    (hL : 0 < L_val) (hY : 0 < Y)
    (hIco : θ ∈ Set.Ico (0 : ℝ) 1) (hnot : θ ∉ majorArcs L_val A₀ Y)
    (hv : |v| ≤ L_val ^ A₀) :
    IsMinorArc (L_val ^ A₀) Y (θ + v / Y) := by
  intro a q hq1 hqL hcop
  have hq_pos : 0 < q := by omega
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  let j : ℕ := (a % (q : ℤ)).toNat
  have hrem_nn : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a hqZ_pos.ne'
  have hrem_lt : a % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a hqZ_pos
  have hj_cast : (j : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hj_lt : j < q := by omega
  have hdiv_mod : a = (q : ℤ) * (a / (q : ℤ)) + (j : ℤ) := by
    rw [hj_cast, Int.mul_ediv_add_emod]
  have hcop_j : Nat.Coprime j q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd j q).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpj : p ∣ j := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left j q)
    have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right j q)
    have hpaZ : (p : ℤ) ∣ a := by
      rw [hdiv_mod]
      exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpq) _)
        (Int.natCast_dvd_natCast.mpr hpj)
    have hpg : p ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd (Int.natCast_dvd.mp hpaZ) hpq
    rw [hcop.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hnot_arc : θ ∉ majorArc L_val A₀ Y q j := by
    intro hmem
    apply hnot
    unfold majorArcs
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hqL⟩) ?_
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hcop_j⟩) hmem
  have htd_gt : 2 * L_val ^ A₀ / Y < torusDist (θ - (j : ℝ) / (q : ℝ)) := by
    by_contra hle; push Not at hle; exact hnot_arc ⟨hIco, hle⟩
  have hrat_shift : θ - (j : ℝ) / (q : ℝ) = (θ - (a : ℝ) / (q : ℝ)) + ((a / (q : ℤ) : ℤ) : ℝ) := by
    have hdivR : (a : ℝ) = (q : ℝ) * ((a / (q : ℤ) : ℤ) : ℝ) + (j : ℝ) := by exact_mod_cast hdiv_mod
    rw [hdivR]; field_simp [hqR_pos.ne']; ring
  have htd_le : torusDist (θ - (j : ℝ) / (q : ℝ)) ≤ |θ - (a : ℝ) / (q : ℝ)| := by
    rw [hrat_shift, torusDist_add_int]
    simpa using torusDist_le_abs_sub_int (θ - (a : ℝ) / (q : ℝ)) 0
  have hrev : |θ - (a : ℝ) / (q : ℝ)| - |v / Y| ≤ |(θ + v / Y) - (a : ℝ) / (q : ℝ)| := by
    have htri := abs_add_le ((θ + v / Y) - (a : ℝ) / (q : ℝ)) (-(v / Y))
    rw [abs_neg] at htri
    have hsimp : (θ + v / Y) - (a : ℝ) / (q : ℝ) + -(v / Y) = θ - (a : ℝ) / (q : ℝ) := by ring
    rw [hsimp] at htri
    linarith
  have hvY : |v / Y| ≤ L_val ^ A₀ / Y := by
    rw [abs_div, abs_of_pos hY]
    exact div_le_div_of_nonneg_right hv hY.le
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hle_q : L_val ^ A₀ / ((q : ℝ) * Y) ≤ L_val ^ A₀ / Y :=
    div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hL A₀).le hY (by nlinarith)
  have hsub_eq : 2 * L_val ^ A₀ / Y - L_val ^ A₀ / Y = L_val ^ A₀ / Y := by ring
  linarith

/-- Trivial Schur/Cauchy-Schwarz bound on a reduced box `R_box = [-A', A'] × [-B', B']`
with `A' B' ≤ C_box Y`: for ANY `ξ ∈ ℝ`, `‖K_d(ξ) x‖₂² ≤ (9 C_box)² ‖x‖₂²` (used on the
Fourier tail `|v| > L^{A₀}`). -/
private lemma unlinkDetKernel_box_trivial_bound {Y C_box ξ : ℝ} {A' B' : ℕ}
    (hY : 0 < Y) (hA' : 1 ≤ A') (hB' : 1 ≤ B') (hAB : (A' : ℝ) * (B' : ℝ) ≤ C_box * Y)
    (x : Vec2 → ℂ) :
    let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
    ∑ k ∈ R_box, ‖∑ l ∈ R_box, unlinkDetKernel Y ξ k l * x l‖ ^ 2 ≤
      (9 * C_box) ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
  intro R_box
  have hcard : (R_box.card : ℝ) ≤ 9 * C_box * Y := by
    have h1 : R_box.card = (2 * A' + 1) * (2 * B' + 1) := by
      dsimp only [R_box]
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      congr 1 <;> omega
    have hA_le : (2 * A' + 1 : ℝ) ≤ 3 * (A' : ℝ) := by
      have : (1 : ℝ) ≤ (A' : ℝ) := by exact_mod_cast hA'
      linarith
    have hB_le : (2 * B' + 1 : ℝ) ≤ 3 * (B' : ℝ) := by
      have : (1 : ℝ) ≤ (B' : ℝ) := by exact_mod_cast hB'
      linarith
    rw [h1, Nat.cast_mul]
    push_cast
    calc (2 * (A' : ℝ) + 1) * (2 * (B' : ℝ) + 1)
        ≤ (3 * (A' : ℝ)) * (3 * (B' : ℝ)) :=
          mul_le_mul hA_le hB_le (by positivity) (by positivity)
      _ = 9 * ((A' : ℝ) * (B' : ℝ)) := by ring
      _ ≤ 9 * (C_box * Y) := by linarith
      _ = 9 * C_box * Y := by ring
  have hpt : ∀ k ∈ R_box,
      ‖∑ l ∈ R_box, unlinkDetKernel Y ξ k l * x l‖ ^ 2 ≤
        (R_box.card : ℝ) / Y ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
    intro k _
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq R_box (fun l => unlinkDetKernel Y ξ k l * x l)
    have hnorm_sum : ∑ l ∈ R_box, ‖unlinkDetKernel Y ξ k l * x l‖ ^ 2 =
        (1 / Y ^ 2) * ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold unlinkDetKernel
      rw [norm_mul, norm_mul, norm_eReal, mul_one, norm_div, norm_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hY, mul_pow, div_pow, one_pow]
    rw [hnorm_sum] at hcs
    linarith [show (R_box.card : ℝ) * ((1 / Y ^ 2) * ∑ l ∈ R_box, ‖x l‖ ^ 2) =
      (R_box.card : ℝ) / Y ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 by ring]
  have hdiv : ((R_box.card : ℝ) / Y) ^ 2 ≤ (9 * C_box) ^ 2 := by
    have h1 : (R_box.card : ℝ) / Y ≤ 9 * C_box := (div_le_iff₀ hY).mpr hcard
    exact pow_le_pow_left₀ (by positivity) h1 2
  calc ∑ k ∈ R_box, ‖∑ l ∈ R_box, unlinkDetKernel Y ξ k l * x l‖ ^ 2
      ≤ ∑ _k ∈ R_box, ((R_box.card : ℝ) / Y ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2) := Finset.sum_le_sum hpt
    _ = ((R_box.card : ℝ) / Y) ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 := by
        simp [Finset.sum_const]; ring
    _ ≤ (9 * C_box) ^ 2 * ∑ l ∈ R_box, ‖x l‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdiv (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Divisor tuples `d_tuple` obtained from a model state `x = (w, c, m)` by erasing one prime per window. -/
private def stateDivTuples {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (x : ModelState P J M₀_mem W_set) :
    Finset (Fin k → Finset ℕ) :=
  (Fintype.piFinset x.val.2.1).image fun b_vec i => (x.val.2.1 i).erase (b_vec i)

/-- Explicit recovery of the unique erased prime tuple `b_vec` from `(c, d_tuple)` when
`d_tuple i = (c i).erase (b_vec i)`. -/
private noncomputable def bVecOfDiv {k : ℕ} (c d_tuple : Fin k → Finset ℕ) : Fin k → ℕ :=
  fun i => if h : (c i \ d_tuple i).Nonempty then (c i \ d_tuple i).min' h else 0

private lemma bVecOfDiv_eq_of_erase {k : ℕ} {c : Fin k → Finset ℕ} {b_vec : Fin k → ℕ}
    (hb : ∀ i, b_vec i ∈ c i) :
    bVecOfDiv c (fun i => (c i).erase (b_vec i)) = b_vec := by
  funext i
  unfold bVecOfDiv
  have hsdiff : c i \ (c i).erase (b_vec i) = {b_vec i} := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hnot⟩; by_contra hne; exact hnot ⟨hne, hp⟩
    · rintro rfl; exact ⟨hb i, fun h => h.1 rfl⟩
  have hne : (c i \ (c i).erase (b_vec i)).Nonempty := by rw [hsdiff]; exact Finset.singleton_nonempty _
  rw [dite_eq_left hne]
  have hmem : (c i \ (c i).erase (b_vec i)).min' hne ∈ ({b_vec i} : Finset ℕ) := by
    rw [← hsdiff]; exact Finset.min'_mem _ hne
  exact Finset.mem_singleton.mp hmem

private lemma stateDivTuples_props {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (x : ModelState P J M₀_mem W_set) :
    stateDivTuples x ⊆ padTuples P J ∧
    (stateDivTuples x).card ≤ shimProd J ∧
    ∀ d_tuple ∈ stateDivTuples x,
      let b_vec := bVecOfDiv x.val.2.1 d_tuple
      (∀ i, b_vec i ∈ x.val.2.1 i) ∧
      (∀ i, d_tuple i = (x.val.2.1 i).erase (b_vec i)) ∧
      (∀ i, x.val.2.1 i = insert (b_vec i) (d_tuple i)) := by
  have hx := modelState_props x
  refine ⟨?_, ?_, ?_⟩
  · intro d_tuple hd
    obtain ⟨b_vec, hb_mem, rfl⟩ := Finset.mem_image.mp hd
    have hb := Fintype.mem_piFinset.mp hb_mem
    unfold padTuples
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_powersetCard]
    exact ⟨(Finset.erase_subset _ _).trans (hx.2.1 i).1,
      by rw [Finset.card_erase_of_mem (hb i), (hx.2.1 i).2]; omega⟩
  · calc (stateDivTuples x).card
        ≤ (Fintype.piFinset x.val.2.1).card := Finset.card_image_le
      _ = ∏ i : Fin k, (x.val.2.1 i).card := Fintype.card_piFinset _
      _ = shimProd J := Finset.prod_congr rfl fun i _ => (hx.2.1 i).2
  · intro d_tuple hd
    obtain ⟨b_vec, hb_mem, rfl⟩ := Finset.mem_image.mp hd
    have hb := Fintype.mem_piFinset.mp hb_mem
    have hrec : bVecOfDiv x.val.2.1 (fun i => (x.val.2.1 i).erase (b_vec i)) = b_vec :=
      bVecOfDiv_eq_of_erase hb
    dsimp only
    rw [hrec]
    exact ⟨hb, fun _ => rfl, fun i => (Finset.insert_erase (hb i)).symm⟩

/-- Exact measure ratio along a common divisor tuple `d_tuple` and identical memory `m`:
`modelMeasure V_i x * ∏ i, primeWeight (V_i i) (a_vec i) =
 modelMeasure V_i y * ∏ i, primeWeight (V_i i) (b_vec i)`. -/
private lemma modelMeasure_ratio_common_div {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} {V_i : Fin k → ℝ}
    {x y : ModelState P J M₀_mem W_set} {d_tuple : Fin k → Finset ℕ}
    (hm_eq : y.val.2.2 = x.val.2.2)
    (hx_d : d_tuple ∈ stateDivTuples x) (hy_d : d_tuple ∈ stateDivTuples y) :
    let b_vec := bVecOfDiv x.val.2.1 d_tuple
    let a_vec := bVecOfDiv y.val.2.1 d_tuple
    modelMeasure V_i x * (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) =
      modelMeasure V_i y * (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) := by
  intro b_vec a_vec
  have hx := (stateDivTuples_props x).2.2 d_tuple hx_d
  have hy := (stateDivTuples_props y).2.2 d_tuple hy_d
  unfold modelMeasure
  rw [hm_eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold windowStateWeight
  have hb_not : b_vec i ∉ d_tuple i := by rw [hx.2.1 i]; exact Finset.notMem_erase _ _
  have ha_not : a_vec i ∉ d_tuple i := by rw [hy.2.1 i]; exact Finset.notMem_erase _ _
  have hcx : ∏ p ∈ x.val.2.1 i, primeWeight (V_i i) p =
      primeWeight (V_i i) (b_vec i) * ∏ p ∈ d_tuple i, primeWeight (V_i i) p := by
    rw [hx.2.2 i, Finset.prod_insert hb_not]
  have hcy : ∏ p ∈ y.val.2.1 i, primeWeight (V_i i) p =
      primeWeight (V_i i) (a_vec i) * ∏ p ∈ d_tuple i, primeWeight (V_i i) p := by
    rw [hy.2.2 i, Finset.prod_insert ha_not]
  rw [hcx, hcy]
  ring

/-- Mod-`d` projective line equivalence key for a vector `w` relative to `d_tuple`. -/
private noncomputable def modDClassKey {k : ℕ} (d_tuple : Fin k → Finset ℕ) (w : Vec2) :
    Fin k → Finset (ℕ × Option ℕ) :=
  fun i => (d_tuple i).image fun p => (p, lineCode p w)

private lemma modDClassKey_eq_iff_dvd_det2 {k : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {d_tuple : Fin k → Finset ℕ} (hd_sub : ∀ i, d_tuple i ⊆ P i)
    {w w' : Vec2} (hw : IsPrimitive w) (hw' : IsPrimitive w') :
    modDClassKey d_tuple w = modDClassKey d_tuple w' ↔
      (tupleProd d_tuple : ℤ) ∣ det2 w w' := by
  have hall_iff :
      modDClassKey d_tuple w = modDClassKey d_tuple w' ↔
        ∀ i : Fin k, ∀ p ∈ d_tuple i, lineCode p w = lineCode p w' := by
    constructor
    · intro h i p hp
      have hmem : (p, lineCode p w) ∈ modDClassKey d_tuple w' i := by
        rw [← h]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
      have hpq : q = p := congrArg Prod.fst hq
      subst hpq
      exact (congrArg Prod.snd hq).symm
    · intro hall
      funext i
      unfold modDClassKey
      refine Finset.image_congr fun p hp => ?_
      rw [hall i p hp]
  rw [hall_iff]
  have hd_prime_iff : (∀ i : Fin k, ∀ p ∈ d_tuple i, lineCode p w = lineCode p w') ↔
      ∀ i : Fin k, ∀ p ∈ d_tuple i, (p : ℤ) ∣ det2 w w' := by
    refine forall_congr' fun i => forall₂_congr fun p hp => ?_
    exact lineCode_eq_iff_dvd_det2 (hP_prime i p (hd_sub i hp)) hw hw'
  rw [hd_prime_iff]
  unfold tupleProd
  constructor
  · intro hall
    have hnat : (∏ i : Fin k, ∏ p ∈ d_tuple i, p) ∣ (det2 w w').natAbs := by
      have hcop_win : ∀ i j : Fin k, i ≠ j →
          Nat.Coprime (∏ p ∈ d_tuple i, p) (∏ p ∈ d_tuple j, p) := by
        intro i j hij
        refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
        have hpi := hP_prime i p (hd_sub i hp)
        have hqj := hP_prime j q (hd_sub j hq)
        exact (Nat.coprime_primes hpi hqj).mpr fun heq =>
          Finset.disjoint_left.mp (hP_disj i j hij) (hd_sub i hp) (heq ▸ hd_sub j hq)
      have hwin_dvd : ∀ i : Fin k, (∏ p ∈ d_tuple i, p) ∣ (det2 w w').natAbs := by
        intro i
        have haux : ∀ S : Finset ℕ, S ⊆ d_tuple i → (∏ p ∈ S, p) ∣ (det2 w w').natAbs := by
          intro S
          induction S using Finset.induction with
          | empty => intro _; simp
          | @insert q s hqs ih =>
            intro hsub
            rw [Finset.prod_insert hqs]
            have hq_mem : q ∈ d_tuple i := hsub (Finset.mem_insert_self q s)
            have hq_pr := hP_prime i q (hd_sub i hq_mem)
            have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
              Nat.Coprime.prod_right fun p hp =>
                (Nat.coprime_primes hq_pr (hP_prime i p (hd_sub i (hsub (Finset.mem_insert_of_mem hp))))).mpr
                  fun h => hqs (h ▸ hp)
            exact hcop.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp (hall i q hq_mem))
              (ih fun p hp => hsub (Finset.mem_insert_of_mem hp))
        exact haux (d_tuple i) (Finset.Subset.refl _)
      have hfin : ∀ T : Finset (Fin k), (∏ i ∈ T, ∏ p ∈ d_tuple i, p) ∣ (det2 w w').natAbs := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | @insert i s his ih =>
          rw [Finset.prod_insert his]
          have hcop : Nat.Coprime (∏ p ∈ d_tuple i, p) (∏ j ∈ s, ∏ p ∈ d_tuple j, p) :=
            Nat.Coprime.prod_right fun j hj => hcop_win i j (fun h => his (h ▸ hj))
          exact hcop.mul_dvd_of_dvd_of_dvd (hwin_dvd i) ih
      exact hfin Finset.univ
    exact Int.ofNat_dvd_left.mpr hnat
  · intro hdvd i p hp
    have hp_dvd : p ∣ ∏ j : Fin k, ∏ q ∈ d_tuple j, q :=
      dvd_trans (Finset.dvd_prod_of_mem (fun q => q) hp)
        (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ d_tuple j, q) (Finset.mem_univ i))
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hdvd

/-- Uncoupled `d_tuple`-fiber operator for `unlink-min` (allowing `a_vec i = b_vec i`). -/
private noncomputable def unlinkFiberOp {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (tw : Fin k → ℕ → ℂ) (d_tuple : Fin k → Finset ℕ)
    (f : ModelState P J M₀_mem W_set → ℂ) (x : ModelState P J M₀_mem W_set) : ℂ :=
  let d : ℕ := tupleProd d_tuple
  if d_tuple ∈ stateDivTuples x ∧
     isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
     D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
    let b_vec := bVecOfDiv x.val.2.1 d_tuple
    ((D / (d : ℝ) : ℝ) : ℂ) *
      ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
          y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
          isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
          (d : ℤ) ∣ det2 x.val.1 y.val.1),
        let a_vec := bVecOfDiv y.val.2.1 d_tuple
        (∏ i : Fin k, tw i (a_vec i)) *
          ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
          ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
          H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
            ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y
  else 0

/-- Helper: Fourier-lifted input `F_vec θ l` on the reduced box `R_box` for a single unlink block. -/
private noncomputable def unlinkBlockF {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (V_i : Fin k → ℝ) (η_Y : ℕ → ℝ) (tw : Fin k → ℕ → ℂ)
    (d_tuple : Fin k → Finset ℕ) (phi : Vec2 → Vec2)
    (Y_blk : Finset (ModelState P J M₀_mem W_set))
    (f : ModelState P J M₀_mem W_set → ℂ) (θ : ℝ) (l : Vec2) : ℂ :=
  ∑ y ∈ Y_blk.filter (fun y => phi y.val.1 = l),
    let a_vec := bVecOfDiv y.val.2.1 d_tuple
    ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
      ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) *
      eReal (θ * ((∏ i, a_vec i : ℕ) : ℝ)) *
      (((Real.sqrt (modelMeasure V_i y) : ℝ) : ℂ) * f y)

/-- Helper: frequency-`v` 2D determinant operator output `U_vec v θ k_vec` on `R_box`. -/
private noncomputable def unlinkBlockU {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (V_i : Fin k → ℝ) (Y : ℝ) (η_Y : ℕ → ℝ)
    (tw : Fin k → ℕ → ℂ) (d_tuple : Fin k → Finset ℕ) (R_box : Finset Vec2) (phi : Vec2 → Vec2)
    (Y_blk : Finset (ModelState P J M₀_mem W_set))
    (f : ModelState P J M₀_mem W_set → ℂ) (v θ : ℝ) (k_vec : Vec2) : ℂ :=
  ∑ l ∈ R_box, eReal (-(θ + v / Y) * (det2 k_vec l : ℝ)) *
    unlinkBlockF V_i η_Y tw d_tuple phi Y_blk f θ l

/-- Helper: frequency-`v` weighted minor-arc output `H_v v x` for a single unlink block. -/
private noncomputable def unlinkBlockH {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ)
    (tw : Fin k → ℕ → ℂ) (d_tuple : Fin k → Finset ℕ) (R_box : Finset Vec2) (phi : Vec2 → Vec2)
    (Y_blk : Finset (ModelState P J M₀_mem W_set))
    (f : ModelState P J M₀_mem W_set → ℂ) (v : ℝ) (x : ModelState P J M₀_mem W_set) : ℂ :=
  let d := tupleProd d_tuple
  let b_vec := bVecOfDiv x.val.2.1 d_tuple
  ((D / (d : ℝ) : ℝ) : ℂ) *
    ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) : ℝ) : ℂ) *
    ((η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
    ∫ θ in Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y,
      eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
        unlinkBlockU V_i Y η_Y tw d_tuple R_box phi Y_blk f v θ (phi x.val.1)

/-- Exact Fourier inversion representation of a single unlink block:
`√(μ x) * (block sum at x) = ∫ v : ℝ, 𝓕 ψ₁C v * unlinkBlockH ... v x`. -/
private lemma unlink_block_fourier_rep {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i : Fin k → ℝ} {L_val A₀ Y D : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hF_int : Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hF_inv : ∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x))
    (d_tuple : Fin k → Finset ℕ) (m_mem : Fin k → Finset (ℕ × Option ℕ))
    (R_box : Finset Vec2) (phi : Vec2 → Vec2)
    (X_blk Y_blk : Finset (ModelState P J M₀_mem W_set))
    (hX_sub : ∀ x ∈ X_blk, x.val.2.2 = m_mem ∧ d_tuple ∈ stateDivTuples x)
    (hY_sub : ∀ y ∈ Y_blk, y.val.2.2 = m_mem ∧ d_tuple ∈ stateDivTuples y)
    (hphi_mem : ∀ y ∈ Y_blk, phi y.val.1 ∈ R_box)
    (hphi_det : ∀ x ∈ X_blk, ∀ y ∈ Y_blk,
      det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ) = -det2 (phi x.val.1) (phi y.val.1))
    (f : ModelState P J M₀_mem W_set → ℂ)
    {x : ModelState P J M₀_mem W_set} (hx : x ∈ X_blk) :
    let d := tupleProd d_tuple
    ((Real.sqrt (modelMeasure V_i x) : ℝ) : ℂ) *
      (((D / (d : ℝ) : ℝ) : ℂ) * ∑ y ∈ Y_blk,
        let b_vec := bVecOfDiv x.val.2.1 d_tuple
        let a_vec := bVecOfDiv y.val.2.1 d_tuple
        (∏ i : Fin k, tw i (a_vec i)) *
          ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
          ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
          H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
            ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y) =
    ∫ v : ℝ, 𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v *
      unlinkBlockH V_i L_val A₀ Y D η_Y tw d_tuple R_box phi Y_blk f v x := by
  intro d
  set minor : Set ℝ := Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y
  have hminor_sub : minor ⊆ Set.Ico (0 : ℝ) 1 := Set.sdiff_subset
  set b_vec := bVecOfDiv x.val.2.1 d_tuple
  let c_x : ℂ := ((D / (d : ℝ) : ℝ) : ℂ) *
    ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) : ℝ) : ℂ) *
    ((η_Y (∏ i, b_vec i) : ℝ) : ℂ)
  let g_hat : ModelState P J M₀_mem W_set → ℂ :=
    fun y => ((Real.sqrt (modelMeasure V_i y) : ℝ) : ℂ) * f y
  -- Step 1: rewrite `unlinkBlockH ... v x` as a finite sum over `y ∈ Y_blk`.
  have hHv_sum : ∀ v : ℝ,
      unlinkBlockH V_i L_val A₀ Y D η_Y tw d_tuple R_box phi Y_blk f v x =
        ∑ y ∈ Y_blk,
          let a_vec := bVecOfDiv y.val.2.1 d_tuple
          let t_tilde : ℤ := det2 x.val.1 y.val.1 / (d : ℤ)
          c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
            eReal (v * ((t_tilde : ℝ) / Y)) *
            ∫ θ in minor, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((t_tilde : ℂ) - ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, a_vec i : ℕ) : ℂ))) := by
    intro v
    have hU_y : ∀ θ : ℝ,
        eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
          unlinkBlockU V_i Y η_Y tw d_tuple R_box phi Y_blk f v θ (phi x.val.1) =
        ∑ y ∈ Y_blk,
          let a_vec := bVecOfDiv y.val.2.1 d_tuple
          let t_tilde : ℤ := det2 x.val.1 y.val.1 / (d : ℤ)
          ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
            eReal (v * ((t_tilde : ℝ) / Y)) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              ((t_tilde : ℂ) - ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, a_vec i : ℕ) : ℂ))) := by
      intro θ
      unfold unlinkBlockU
      rw [Finset.mul_sum]
      have hfib : ∑ l ∈ R_box,
          eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
            (eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) *
              unlinkBlockF V_i η_Y tw d_tuple phi Y_blk f θ l) =
          ∑ l ∈ R_box, ∑ y ∈ Y_blk.filter (fun y => phi y.val.1 = l),
            let a_vec := bVecOfDiv y.val.2.1 d_tuple
            let t_tilde : ℤ := det2 x.val.1 y.val.1 / (d : ℤ)
            ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
              ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
              eReal (v * ((t_tilde : ℝ) / Y)) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                ((t_tilde : ℂ) - ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, a_vec i : ℕ) : ℂ))) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold unlinkBlockF
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyY := (Finset.mem_filter.mp hy).1
        have hphiy : phi y.val.1 = l := (Finset.mem_filter.mp hy).2
        have hdet_y : det2 x.val.1 y.val.1 / (d : ℤ) = -det2 (phi x.val.1) l := by
          rw [← hphiy]; exact hphi_det x hx y hyY
        have hexp_eq :
            eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
              eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) *
              eReal (θ * ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℝ)) =
            eReal (v * (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℝ) / Y)) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℂ) -
                  ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℂ))) := by
          rw [hdet_y, ← eReal_add, ← eReal_add]
          unfold eReal
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        dsimp only [g_hat]
        calc eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
              (eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) *
                (((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) : ℝ) : ℂ) *
                  ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
                  (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
                  eReal (θ * ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℝ)) *
                  (((Real.sqrt (modelMeasure V_i y) : ℝ) : ℂ) * f y)))
            = (((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) : ℝ) : ℂ) *
                ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
                (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
                (((Real.sqrt (modelMeasure V_i y) : ℝ) : ℂ) * f y)) *
              (eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
                eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) *
                eReal (θ * ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hexp_eq]; ring
      rw [hfib, Finset.sum_fiberwise_of_maps_to (g := fun y : ModelState P J M₀_mem W_set => phi y.val.1) hphi_mem]
    unfold unlinkBlockH
    change c_x * ∫ θ in minor, eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
        unlinkBlockU V_i Y η_Y tw d_tuple R_box phi Y_blk f v θ (phi x.val.1) = _
    simp_rw [hU_y]
    rw [integral_finsetSum Y_blk fun y _ => by
      have hcont : Continuous (fun θ : ℝ =>
          ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) : ℝ) : ℂ) *
            ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
            (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) * g_hat y *
            eReal (v * (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℝ) / Y)) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
              (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℂ) -
                ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℂ)))) := by fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set (hminor_sub.trans Set.Ico_subset_Icc_self)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul]; ring
  -- Step 2: integrate over `v` term-by-term and apply Fourier inversion + measure ratio.
  simp_rw [hHv_sum, Finset.mul_sum]
  rw [integral_finsetSum Y_blk fun y _ => by
    have h1 : Integrable (fun v : ℝ => 𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v *
        eReal (v * (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℝ) / Y))) := by
      refine Integrable.mono' hF_int.norm ?_ (Filter.Eventually.of_forall fun v => by rw [norm_mul, norm_eReal, mul_one])
      have hc : Continuous (fun v : ℝ => eReal (v * (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℝ) / Y))) := by
        unfold eReal; fun_prop
      exact hF_int.aestronglyMeasurable.mul hc.aestronglyMeasurable
    have hrearr : (fun v : ℝ => 𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v *
        (c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) : ℝ) : ℂ) *
          ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
          (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) * g_hat y *
          eReal (v * (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℝ) / Y)) *
          ∫ θ in minor, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℂ) -
              ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℂ))))) =
        fun v => (c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) : ℝ) : ℂ) *
          ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
          (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) * g_hat y *
          ∫ θ in minor, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℂ) -
              ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℂ)))) *
          (𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v *
            eReal (v * (((det2 x.val.1 y.val.1 / (d : ℤ) : ℤ) : ℝ) / Y))) := by ext v; ring
    rw [hrearr]; exact h1.const_mul _]
  refine Finset.sum_congr rfl fun y hy => ?_
  set a_vec := bVecOfDiv y.val.2.1 d_tuple
  set t_tilde : ℤ := det2 x.val.1 y.val.1 / (d : ℤ)
  have hint_y :
      (∫ v : ℝ, 𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v *
        (c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
          ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
          eReal (v * ((t_tilde : ℝ) / Y)) *
          ∫ θ in minor, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((t_tilde : ℂ) - ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, a_vec i : ℕ) : ℂ))))) =
      c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
        ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
        H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) := by
    have hrearr : (fun v : ℝ => 𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v *
        (c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
          ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
          eReal (v * ((t_tilde : ℝ) / Y)) *
          ∫ θ in minor, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((t_tilde : ℂ) - ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, a_vec i : ℕ) : ℂ))))) =
        fun v => (c_x * ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
          ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) * g_hat y *
          ∫ θ in minor, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            ((t_tilde : ℂ) - ((∏ i, b_vec i : ℕ) : ℂ) + ((∏ i, a_vec i : ℕ) : ℂ)))) *
          (𝓕 (fun t : ℝ => (ψ₁ t : ℂ)) v * eReal (v * ((t_tilde : ℝ) / Y))) := by ext v; ring
    rw [hrearr, integral_const_mul, ← hF_inv ((t_tilde : ℝ) / Y)]
    unfold H_min; dsimp only [minor]; push_cast; ring
  rw [hint_y]
  have hsqrt_id :
      Real.sqrt (modelMeasure V_i x) * (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) =
        Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) *
          Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * Real.sqrt (modelMeasure V_i y) := by
    have hm_eq : y.val.2.2 = x.val.2.2 := (hY_sub y hy).1.trans (hX_sub x hx).1.symm
    have hrat := modelMeasure_ratio_common_div (V_i := V_i) hm_eq (hX_sub x hx).2 (hY_sub y hy).2
    have hpa_nn : 0 ≤ ∏ i : Fin k, primeWeight (V_i i) (a_vec i) :=
      Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _
    have hsq : Real.sqrt (modelMeasure V_i x) * Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) =
        Real.sqrt (modelMeasure V_i y) * Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) := by
      rw [← Real.sqrt_mul (modelMeasure_pos hV_pos x).le, ← Real.sqrt_mul (modelMeasure_pos hV_pos y).le]
      exact congrArg Real.sqrt hrat
    calc Real.sqrt (modelMeasure V_i x) * (∏ i : Fin k, primeWeight (V_i i) (a_vec i))
        = (Real.sqrt (modelMeasure V_i x) * Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i))) *
            Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) := by
          rw [mul_assoc, Real.mul_self_sqrt hpa_nn]
      _ = (Real.sqrt (modelMeasure V_i y) * Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i))) *
            Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) := by rw [hsq]
      _ = _ := by ring
  have hsqrt_C :
      ((Real.sqrt (modelMeasure V_i x) : ℝ) : ℂ) * ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) =
        ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) : ℝ) : ℂ) *
          ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) : ℝ) : ℂ) *
          ((Real.sqrt (modelMeasure V_i y) : ℝ) : ℂ) := by
    exact_mod_cast hsqrt_id
  dsimp only [c_x, g_hat]
  calc ((Real.sqrt (modelMeasure V_i x) : ℝ) : ℂ) *
        (((D / (d : ℝ) : ℝ) : ℂ) *
          ((∏ i : Fin k, tw i (a_vec i)) *
            ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y))
      = (((Real.sqrt (modelMeasure V_i x) : ℝ) : ℂ) * ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ)) *
          (((D / (d : ℝ) : ℝ) : ℂ) * (∏ i : Fin k, tw i (a_vec i)) *
            ((η_Y (∏ i, a_vec i) : ℝ) : ℂ) * ((η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y) := by
          rw [Complex.ofReal_mul]; ring
    _ = _ := by rw [hsqrt_C]; ring

/-- Single-block `L²` operator bound for `unlinkFiberOp` on a fixed `(d_tuple, m, mod-d class)`
and slope-block pair `(X_blk, Y_blk)` whenever `X_blk` and `Y_blk` lie within `2 * W_x` of a good
representative `x₀ ∈ X_blk` (exact `1/Y` cancellation via Fourier inversion + Bessel + Parseval +
`Unlink.unlink_min_operator_bound`). -/
private lemma unlink_single_block_l2_bound {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min L_val A₀ β Y D rTilde C_psi C_log C_F : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hY : 16 ≤ Y) (hL : 2 ≤ L_val) (hA₀ : 0 < A₀) (hβ : 0 ≤ β)
    (hD : 0 < D) (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log)
    (hLQY : L_val ^ A₀ ≤ Y) (hlogY : 1 + Real.log Y ≤ C_log * L_val ^ β)
    (hCF_pos : 0 < C_F)
    (hF_int : Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hF_inv : ∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x))
    (hF_l1 : (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖) ≤ 2 * Real.pi * C_F)
    (hF_tail : ∀ U : ℝ, 1 ≤ U →
      ∫ v in {v : ℝ | U < |v|}, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖ ≤ C_F / U ^ 2)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16)
    (d_tuple : Fin k → Finset ℕ) (hd_mem : d_tuple ∈ padTuples P J)
    (hd_lo : D ≤ (tupleProd d_tuple : ℝ))
    (m_mem : Fin k → Finset (ℕ × Option ℕ))
    (X_blk Y_blk : Finset (ModelState P J M₀_mem W_set))
    (hX_sub : ∀ x ∈ X_blk, x.val.2.2 = m_mem ∧ d_tuple ∈ stateDivTuples x ∧
      isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde))
    (hY_sub : ∀ y ∈ Y_blk, y.val.2.2 = m_mem ∧ d_tuple ∈ stateDivTuples y)
    (hX_div : ∀ x ∈ X_blk, ∀ x' ∈ X_blk, (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 x'.val.1)
    (hXY_div : ∀ x ∈ X_blk, ∀ y ∈ Y_blk, (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1)
    (hX_near : ∀ x ∈ X_blk, ∀ x' ∈ X_blk,
      |(det2 x.val.1 x'.val.1 : ℝ)| ≤ 2 * 256 ^ 2 * C_psi * (tupleProd d_tuple : ℝ) * Y)
    (hXY_near : ∀ x ∈ X_blk, ∀ y ∈ Y_blk,
      |(det2 x.val.1 y.val.1 : ℝ)| ≤ 2 * 256 ^ 2 * C_psi * (tupleProd d_tuple : ℝ) * Y)
    (f : ModelState P J M₀_mem W_set → ℂ) :
    let d := tupleProd d_tuple
    let C' : ℝ := max 2 (2 * (131072 * C_psi + 256))
    let C_box : ℝ := 4 * C' ^ 2
    let B_blk : ℝ := ((2 * Real.pi * 192 + 9) * C_F * C_box / V_min ^ k) *
      (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)
    ∑ x ∈ X_blk, modelMeasure V_i x *
      ‖((D / (d : ℝ) : ℝ) : ℂ) * ∑ y ∈ Y_blk,
          let b_vec := bVecOfDiv x.val.2.1 d_tuple
          let a_vec := bVecOfDiv y.val.2.1 d_tuple
          (∏ i : Fin k, tw i (a_vec i)) *
            ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y‖ ^ 2 ≤
      B_blk ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
  intro d C' C_box B_blk
  have hY_pos : 0 < Y := by linarith
  have hL_pos : 0 < L_val := by linarith
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hd_sub : ∀ i, d_tuple i ⊆ P i := fun i =>
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hd_mem i)).1
  have hd_ge1 : 1 ≤ d := by
    dsimp only [d]; unfold tupleProd
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun p hp => (hP_prime i p (hd_sub i hp)).pos
  have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hB_nn : 0 ≤ B_blk := by
    dsimp only [B_blk, C_box, C']
    positivity
  by_cases hX_empty : X_blk = ∅
  · subst hX_empty
    simp only [Finset.sum_empty]
    exact mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _))
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hX_empty
  set w₀ := x₀.val.1
  have hw₀_p := hW_prim w₀ (modelState_props x₀).1
  set w_hat₀ := bezoutComp w₀
  have hbez₀ : det2 w₀ w_hat₀ = 1 := det2_bezoutComp hw₀_p.1
  set r₀ := rhoRatio w₀ w_hat₀ rTilde
  -- Good-State Test 1 at `(w₀, d)` gives reduced lattice box `R_box = [-A', A'] × [-B', B']`.
  have hd_in_D : d ∈ D_set_of x₀.val.2.1 := by
    obtain ⟨b₀, hb₀_mem, hb₀_eq⟩ := Finset.mem_image.mp (hX_sub x₀ hx₀).2.1
    refine Finset.mem_image.mpr ⟨b₀, hb₀_mem, ?_⟩
    dsimp only [d]; rw [hb₀_eq]
  have htest1 : GoodStateTest1 Y (d : ℝ) r₀ := (hX_sub x₀ hx₀).2.2.1 d hd_in_D
  obtain ⟨u₁₁, u₁₂, u₂₁, u₂₂, A', B', hdetU, _, _, _, _, _, _, hA', hB', hAB, hA_le, hB_le, hmap⟩ :=
    unlink_lattice_box_bounds hY hdR_ge1 (by positivity : (0 : ℝ) ≤ 131072 * C_psi)
      (by norm_num : (0 : ℝ) ≤ 256) htest1
  let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
  have hC'_ge2 : 2 ≤ C' := le_max_left _ _
  have hCbox_ge1 : 1 ≤ C_box := by dsimp only [C_box]; nlinarith
  -- Explicit `SL₂(ℤ)` coordinate embedding `phi : Vec2 → Vec2`.
  let lCoord : Vec2 → ℤ := fun w => det2 w₀ w / (d : ℤ)
  let h0Coord : Vec2 → ℤ := fun w => det2 w w_hat₀
  let phi : Vec2 → Vec2 := fun w =>
    (u₂₂ * lCoord w - u₂₁ * h0Coord w, -u₁₂ * lCoord w + u₁₁ * h0Coord w)
  have hbasis_decomp : ∀ w : Vec2, (d : ℤ) ∣ det2 w₀ w →
      w = ((d : ℤ) * lCoord w * w_hat₀.1 + h0Coord w * w₀.1,
           (d : ℤ) * lCoord w * w_hat₀.2 + h0Coord w * w₀.2) := by
    intro w hdvd
    have hdl : (d : ℤ) * lCoord w = det2 w₀ w := Int.mul_ediv_cancel' hdvd
    rw [hdl]
    unfold h0Coord det2 at hbez₀ ⊢
    ext
    · dsimp only; linear_combination -w.1 * hbez₀
    · dsimp only; linear_combination -w.2 * hbez₀
  have hphi_inj : ∀ w₁ w₂ : Vec2, (d : ℤ) ∣ det2 w₀ w₁ → (d : ℤ) ∣ det2 w₀ w₂ →
      phi w₁ = phi w₂ → w₁ = w₂ := by
    intro w₁ w₂ hd1 hd2 heq
    have h1 : u₂₂ * lCoord w₁ - u₂₁ * h0Coord w₁ = u₂₂ * lCoord w₂ - u₂₁ * h0Coord w₂ :=
      congrArg Prod.fst heq
    have h2 : -u₁₂ * lCoord w₁ + u₁₁ * h0Coord w₁ = -u₁₂ * lCoord w₂ + u₁₁ * h0Coord w₂ :=
      congrArg Prod.snd heq
    have hl : lCoord w₁ = lCoord w₂ := by
      linear_combination (lCoord w₂ - lCoord w₁) * hdetU + u₁₁ * h1 + u₂₁ * h2
    have hh : h0Coord w₁ = h0Coord w₂ := by
      linear_combination (h0Coord w₂ - h0Coord w₁) * hdetU + u₁₂ * h1 + u₂₂ * h2
    rw [hbasis_decomp w₁ hd1, hbasis_decomp w₂ hd2, hl, hh]
  have hphi_det : ∀ w₁ w₂ : Vec2, (d : ℤ) ∣ det2 w₀ w₁ → (d : ℤ) ∣ det2 w₀ w₂ →
      det2 w₁ w₂ / (d : ℤ) = -det2 (phi w₁) (phi w₂) := by
    intro w₁ w₂ hd1 hd2
    have hdet_eq : det2 w₁ w₂ = (d : ℤ) * (-det2 (phi w₁) (phi w₂)) := by
      have hsl := det2_sl2_inv hdetU (lCoord w₁, h0Coord w₁) (lCoord w₂, h0Coord w₂)
      have hphi_eq : det2 (phi w₁) (phi w₂) = det2 (lCoord w₁, h0Coord w₁) (lCoord w₂, h0Coord w₂) :=
        hsl
      rw [hphi_eq]
      conv_lhs => rw [hbasis_decomp w₁ hd1, hbasis_decomp w₂ hd2]
      unfold det2 at hbez₀ ⊢
      dsimp only
      linear_combination -(d : ℤ) * (lCoord w₁ * h0Coord w₂ - h0Coord w₁ * lCoord w₂) * hbez₀
    rw [hdet_eq, Int.mul_ediv_cancel_left _ hdZ_ne]
  have hphi_mem : ∀ w ∈ W_set, (d : ℤ) ∣ det2 w₀ w →
      |(det2 w₀ w : ℝ)| ≤ 2 * 256 ^ 2 * C_psi * (d : ℝ) * Y →
      phi w ∈ R_box := by
    intro w hwW hdvd hnear
    have hw_p := hW_prim w hwW
    have hdl : (d : ℤ) * lCoord w = det2 w₀ w := Int.mul_ediv_cancel' hdvd
    have hl_bd : |(lCoord w : ℝ) / Y| ≤ 131072 * C_psi := by
      have hcast : (d : ℝ) * (lCoord w : ℝ) = (det2 w₀ w : ℝ) := by exact_mod_cast hdl
      rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]
      have h1 : (d : ℝ) * |(lCoord w : ℝ)| = |(det2 w₀ w : ℝ)| := by
        rw [← abs_of_pos hd_pos, ← abs_mul, hcast]
      have h2 : (d : ℝ) * |(lCoord w : ℝ)| ≤ (d : ℝ) * (131072 * C_psi * Y) := by
        rw [h1]; linarith
      exact le_of_mul_le_mul_left h2 hd_pos
    have hh0_bd : |(h0Coord w : ℝ) + (lCoord w : ℝ) * (d : ℝ) * r₀| ≤ 256 := by
      have htw0_pos : 0 < tauPlusR rTilde w₀ := by linarith [hw₀_p.2.1]
      have htw_pos : 0 < tauPlusR rTilde w := by linarith [hw_p.2.1]
      have htau_eq : (h0Coord w : ℝ) + (lCoord w : ℝ) * (d : ℝ) * r₀ =
          tauPlusR rTilde w / tauPlusR rTilde w₀ := by
        dsimp only [r₀]; unfold rhoRatio
        rw [eq_div_iff htw0_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ htw0_pos.ne']
        conv_rhs => rw [hbasis_decomp w hdvd]
        unfold tauPlusR; dsimp only; push_cast; ring
      rw [htau_eq, abs_of_pos (div_pos htw_pos htw0_pos), div_le_iff₀ htw0_pos]
      linarith [hw₀_p.2.1, hw_p.2.2]
    have hm := hmap (lCoord w) (h0Coord w) hl_bd hh0_bd
    exact Finset.mem_product.mpr ⟨hm.2.1, hm.2.2⟩
  -- Key weight bound: `(∏ i, primeWeight (V_i i) (a_vec i)) * |η_Y a|² ≤ (V_min^k * Y)⁻¹`.
  have hwt_le_VY : ∀ (a_vec : Fin k → ℕ), (∀ i, a_vec i ∈ P i) →
      (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * |η_Y (∏ i, a_vec i)| ^ 2 ≤
        (V_min ^ k * Y)⁻¹ := by
    intro a_vec haP
    by_cases hη0 : η_Y (∏ i, a_vec i) = 0
    · rw [hη0, abs_zero, sq, mul_zero, mul_zero]; positivity
    · have haY : Y ≤ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) := (hη_supp _ hη0).1
      have hη1 : |η_Y (∏ i, a_vec i)| ^ 2 ≤ 1 := by
        calc |η_Y (∏ i, a_vec i)| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hη_bdd _) 2
          _ = 1 := one_pow 2
      have hpw_le : ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤ (V_min ^ k * Y)⁻¹ := by
        have h1 : ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤
            ∏ i : Fin k, (V_min * (a_vec i : ℝ))⁻¹ := by
          refine Finset.prod_le_prod₀ (fun i _ => primeWeight_nonneg' (hV_pos i).le _) (fun i _ => ?_)
          unfold primeWeight
          have hp_pos : (0 : ℝ) < (a_vec i : ℝ) := by exact_mod_cast (hP_prime i _ (haP i)).pos
          rw [div_eq_mul_inv, ← mul_inv]
          refine inv_anti₀ (mul_pos hV_min hp_pos) ?_
          exact mul_le_mul (hV_lo i) (by linarith) hp_pos.le (hV_pos i).le
        have h2 : ∏ i : Fin k, (V_min * (a_vec i : ℝ))⁻¹ =
            (V_min ^ k * ((∏ i : Fin k, a_vec i : ℕ) : ℝ))⁻¹ := by
          rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Nat.cast_prod]
        rw [h2] at h1
        exact h1.trans (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left haY (pow_nonneg hV_min.le k)))
      calc (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * |η_Y (∏ i, a_vec i)| ^ 2
          ≤ (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * 1 :=
            mul_le_mul_of_nonneg_left hη1 (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
        _ = ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := mul_one _
        _ ≤ (V_min ^ k * Y)⁻¹ := hpw_le
  -- Injectivity of `z ↦ ∏ i, bVecOfDiv z.val.2.1 d_tuple i` on a fixed `phi`-fiber inside `X_blk` or `Y_blk`.
  have hprod_inj_fiber : ∀ (S_blk : Finset (ModelState P J M₀_mem W_set)),
      (∀ z ∈ S_blk, z.val.2.2 = m_mem ∧ d_tuple ∈ stateDivTuples z ∧ (d : ℤ) ∣ det2 w₀ z.val.1) →
      ∀ k_vec : Vec2,
        Set.InjOn (fun z : ModelState P J M₀_mem W_set => ((∏ i : Fin k, bVecOfDiv z.val.2.1 d_tuple i : ℕ) : ℤ))
          ((S_blk.filter fun z => phi z.val.1 = k_vec) : Set (ModelState P J M₀_mem W_set)) := by
    intro S_blk hS k_vec z₁ hz₁ z₂ hz₂ heq
    have hz₁' := Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)
    have hz₂' := Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)
    have h1 := hS z₁ hz₁'.1
    have h2 := hS z₂ hz₂'.1
    have hw_eq : z₁.val.1 = z₂.val.1 := hphi_inj _ _ h1.2.2 h2.2.2 (hz₁'.2.trans hz₂'.2.symm)
    have hnat_eq : ∏ i : Fin k, bVecOfDiv z₁.val.2.1 d_tuple i =
        ∏ i : Fin k, bVecOfDiv z₂.val.2.1 d_tuple i := Int.ofNat.inj heq
    have hb₁ := (stateDivTuples_props z₁).2.2 d_tuple h1.2.1
    have hb₂ := (stateDivTuples_props z₂).2.2 d_tuple h2.2.1
    have hb_eq : ∀ i : Fin k, bVecOfDiv z₁.val.2.1 d_tuple i = bVecOfDiv z₂.val.2.1 d_tuple i :=
      fun i => window_prod_unique_factorization hP_prime hP_disj Finset.univ
        (fun j _ => ((modelState_props z₁).2.1 j).1 (hb₁.1 j))
        (fun j _ => ((modelState_props z₂).2.1 j).1 (hb₂.1 j)) hnat_eq i (Finset.mem_univ i)
    have hc_eq : z₁.val.2.1 = z₂.val.2.1 := funext fun i => by
      rw [hb₁.2.2 i, hb₂.2.2 i, hb_eq i]
    have hm_eq : z₁.val.2.2 = z₂.val.2.2 := h1.1.trans h2.1.symm
    exact Subtype.ext (Prod.ext hw_eq (Prod.ext hc_eq hm_eq))
  -- Reweighted input vector `g_hat y = √(μ y) * f y` and Fourier lift `F_vec θ l`.
  let g_hat : ModelState P J M₀_mem W_set → ℂ :=
    fun y => ((Real.sqrt (modelMeasure V_i y) : ℝ) : ℂ) * f y
  have hg_hat_sq : ∀ y : ModelState P J M₀_mem W_set, ‖g_hat y‖ ^ 2 = modelMeasure V_i y * ‖f y‖ ^ 2 := by
    intro y; dsimp only [g_hat]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (modelMeasure_pos hV_pos y).le]
  let minor : Set ℝ := Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y
  have hminor_meas : MeasurableSet minor := measurableSet_Ico.diff (measurableSet_majorArcs L_val A₀ Y)
  have hminor_sub : minor ⊆ Set.Ico (0 : ℝ) 1 := Set.sdiff_subset
  let F_vec : ℝ → Vec2 → ℂ := unlinkBlockF V_i η_Y tw d_tuple phi Y_blk f
  have hF_cont : ∀ l : Vec2, Continuous (fun θ => F_vec θ l) := fun l =>
    continuous_finsetSum _ fun y _ => by unfold eReal; fun_prop
  -- Parseval bound on `∫_{minor} ∑_{l ∈ R_box} ‖F_vec θ l‖² ≤ (V_min^k * Y)⁻¹ * ∑_{y ∈ Y_blk} μ y ‖f y‖²`.
  have hF_energy :
      ∫ θ in minor, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) ≤
        (V_min ^ k * Y)⁻¹ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
    have hF_int_Ico : ∀ l ∈ R_box, IntegrableOn (fun θ => ‖F_vec θ l‖ ^ 2) (Set.Ico (0 : ℝ) 1) volume :=
      fun l _ => ((hF_cont l).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hsum_int_Ico : IntegrableOn (fun θ => ∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) (Set.Ico (0 : ℝ) 1) volume :=
      integrable_finsetSum R_box hF_int_Ico
    have hmono_set : ∫ θ in minor, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) ≤
        ∫ θ in Set.Ico (0 : ℝ) 1, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) :=
      setIntegral_mono_set hsum_int_Ico (Filter.Eventually.of_forall fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) hminor_sub.eventuallyLE
    have hparseval_l : ∀ l ∈ R_box,
        ∫ θ in Set.Ico (0 : ℝ) 1, ‖F_vec θ l‖ ^ 2 ≤
          (V_min ^ k * Y)⁻¹ * ∑ y ∈ Y_blk.filter (fun y => phi y.val.1 = l),
            modelMeasure V_i y * ‖f y‖ ^ 2 := by
      intro l _
      have hinj := hprod_inj_fiber Y_blk (fun y hy => ⟨(hY_sub y hy).1, (hY_sub y hy).2, hXY_div x₀ hx₀ y hy⟩) l
      have hF_rew : ∀ θ : ℝ, F_vec θ l =
          ∑ y ∈ Y_blk.filter (fun y => phi y.val.1 = l),
            (((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) : ℝ) : ℂ) *
              ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
              (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) * g_hat y) *
              eReal (θ * ((((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ) : ℝ))) := by
        intro θ; dsimp only [F_vec, g_hat]; unfold unlinkBlockF
        refine Finset.sum_congr rfl fun y _ => by push_cast; ring
      simp_rw [hF_rew]
      rw [parseval_Ico_eReal _ _ hinj]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have hyY := (Finset.mem_filter.mp hy).1
      set a_vec := bVecOfDiv y.val.2.1 d_tuple
      have haP : ∀ i, a_vec i ∈ P i := fun i =>
        ((modelState_props y).2.1 i).1 (((stateDivTuples_props y).2.2 d_tuple (hY_sub y hyY).2).1 i)
      have htw_norm : ‖∏ i : Fin k, tw i (a_vec i)‖ = 1 := by
        rw [norm_prod]; exact Finset.prod_eq_one fun i _ => htw_one i (a_vec i)
      have hpw_nn : 0 ≤ ∏ i : Fin k, primeWeight (V_i i) (a_vec i) :=
        Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _
      rw [norm_mul, norm_mul, norm_mul, htw_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt hpw_nn, hg_hat_sq y]
      exact mul_le_mul_of_nonneg_right (hwt_le_VY a_vec haP)
        (mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _))
    have hpart_Y : ∑ l ∈ R_box, ∑ y ∈ Y_blk.filter (fun y => phi y.val.1 = l),
        modelMeasure V_i y * ‖f y‖ ^ 2 = ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : ModelState P J M₀_mem W_set => phi y.val.1)
        (fun y hy => hphi_mem y.val.1 (modelState_props y).1 (hXY_div x₀ hx₀ y hy) (hXY_near x₀ hx₀ y hy))]
    calc ∫ θ in minor, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2)
        ≤ ∫ θ in Set.Ico (0 : ℝ) 1, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) := hmono_set
      _ = ∑ l ∈ R_box, ∫ θ in Set.Ico (0 : ℝ) 1, ‖F_vec θ l‖ ^ 2 := integral_finsetSum R_box hF_int_Ico
      _ ≤ ∑ l ∈ R_box, ((V_min ^ k * Y)⁻¹ * ∑ y ∈ Y_blk.filter (fun y => phi y.val.1 = l),
            modelMeasure V_i y * ‖f y‖ ^ 2) := Finset.sum_le_sum hparseval_l
      _ = (V_min ^ k * Y)⁻¹ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
            rw [← Finset.mul_sum, hpart_Y]
  -- Define the frequency-`v` 2D determinant operator output `U_vec v θ k` and `H_v v x`.
  let U_vec : ℝ → ℝ → Vec2 → ℂ := unlinkBlockU V_i Y η_Y tw d_tuple R_box phi Y_blk f
  have hU_cont : ∀ v : ℝ, ∀ k_vec : Vec2, Continuous (fun θ => U_vec v θ k_vec) := fun v k_vec =>
    continuous_finsetSum R_box fun l _ => by
      have h1 : Continuous (fun θ : ℝ => eReal (-(θ + v / Y) * (det2 k_vec l : ℝ))) := by
        unfold eReal; fun_prop
      exact h1.mul (hF_cont l)
  let H_v : ℝ → ModelState P J M₀_mem W_set → ℂ :=
    unlinkBlockH V_i L_val A₀ Y D η_Y tw d_tuple R_box phi Y_blk f
  -- Fixed-`v` `L²` bound on `H_v v` from ANY uniform `R_box` operator norm bound `M_box`.
  have hHv_from_box : ∀ (v M_box : ℝ), 0 ≤ M_box →
      (∀ θ ∈ minor, ∑ k_vec ∈ R_box, ‖∑ l ∈ R_box, unlinkDetKernel Y (-(θ + v / Y)) k_vec l * F_vec θ l‖ ^ 2 ≤
        M_box ^ 2 * ∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) →
      ∑ x ∈ X_blk, ‖H_v v x‖ ^ 2 ≤
        (M_box / V_min ^ k) ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
    intro v M_box hM_box hbox
    have hDd1 : |D / (d : ℝ)| ^ 2 ≤ 1 := by
      have h1 : |D / (d : ℝ)| ≤ 1 := by
        rw [abs_of_pos (div_pos hD hd_pos), div_le_one hd_pos]; exact hd_lo
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow 2)
    have hpart_X : ∑ x ∈ X_blk, ‖H_v v x‖ ^ 2 =
        ∑ k_vec ∈ R_box, ∑ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec), ‖H_v v x‖ ^ 2 := by
      rw [Finset.sum_fiberwise_of_maps_to (g := fun x : ModelState P J M₀_mem W_set => phi x.val.1)
        (fun x hx => hphi_mem x.val.1 (modelState_props x).1 (hX_div x₀ hx₀ x hx) (hX_near x₀ hx₀ x hx))]
    have hfiber_k : ∀ k_vec ∈ R_box,
        ∑ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec), ‖H_v v x‖ ^ 2 ≤
          (V_min ^ k * Y)⁻¹ * ∫ θ in minor, ‖U_vec v θ k_vec‖ ^ 2 := by
      intro k_vec _
      have hinj := hprod_inj_fiber X_blk
        (fun x hx => ⟨(hX_sub x hx).1, (hX_sub x hx).2.1, hX_div x₀ hx₀ x hx⟩) k_vec
      have hpt_x : ∀ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec),
          ‖H_v v x‖ ^ 2 ≤ (V_min ^ k * Y)⁻¹ *
            ‖∫ θ in minor, eReal (-(θ * ((((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ) : ℝ)))) *
              U_vec v θ k_vec‖ ^ 2 := by
        intro x hx
        have hxX := (Finset.mem_filter.mp hx).1
        have hphix : phi x.val.1 = k_vec := (Finset.mem_filter.mp hx).2
        set b_vec := bVecOfDiv x.val.2.1 d_tuple
        have hbP : ∀ i, b_vec i ∈ P i := fun i =>
          ((modelState_props x).2.1 i).1 (((stateDivTuples_props x).2.2 d_tuple (hX_sub x hxX).2.1).1 i)
        have hpw_nn : 0 ≤ ∏ i : Fin k, primeWeight (V_i i) (b_vec i) :=
          Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _
        dsimp only [H_v, U_vec]; unfold unlinkBlockH
        rw [hphix, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpw_nn]
        have hcoef : |D / (d : ℝ)| ^ 2 * (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) *
            |η_Y (∏ i, b_vec i)| ^ 2 ≤ (V_min ^ k * Y)⁻¹ := by
          calc |D / (d : ℝ)| ^ 2 * (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) * |η_Y (∏ i, b_vec i)| ^ 2
              = |D / (d : ℝ)| ^ 2 * ((∏ i : Fin k, primeWeight (V_i i) (b_vec i)) * |η_Y (∏ i, b_vec i)| ^ 2) := by ring
            _ ≤ 1 * (V_min ^ k * Y)⁻¹ := mul_le_mul hDd1 (hwt_le_VY b_vec hbP) (by positivity) zero_le_one
            _ = (V_min ^ k * Y)⁻¹ := one_mul _
        simpa only [Int.cast_natCast] using mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      calc ∑ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec), ‖H_v v x‖ ^ 2
          ≤ ∑ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec),
              (V_min ^ k * Y)⁻¹ * ‖∫ θ in minor,
                eReal (-(θ * ((((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ) : ℝ)))) *
                  U_vec v θ k_vec‖ ^ 2 := Finset.sum_le_sum hpt_x
        _ = (V_min ^ k * Y)⁻¹ * ∑ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec),
              ‖∫ θ in minor, eReal (-(θ * ((((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ) : ℝ)))) *
                U_vec v θ k_vec‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (V_min ^ k * Y)⁻¹ * ∫ θ in minor, ‖U_vec v θ k_vec‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (bessel_Ico_eReal _ _ hinj hminor_meas hminor_sub (hU_cont v k_vec)) (by positivity)
    have hU_int : ∀ k_vec ∈ R_box, IntegrableOn (fun θ => ‖U_vec v θ k_vec‖ ^ 2) minor volume :=
      fun k_vec _ => ((hU_cont v k_vec).norm.pow 2).continuousOn.integrableOn_Icc.mono_set
        (hminor_sub.trans Set.Ico_subset_Icc_self)
    have hF_int_min : IntegrableOn (fun θ => ∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) minor volume :=
      integrable_finsetSum R_box fun l _ =>
        ((hF_cont l).norm.pow 2).continuousOn.integrableOn_Icc.mono_set
          (hminor_sub.trans Set.Ico_subset_Icc_self)
    have hU_eq_Y : ∀ θ : ℝ, ∀ k_vec : Vec2,
        ‖U_vec v θ k_vec‖ ^ 2 =
          Y ^ 2 * ‖∑ l ∈ R_box, unlinkDetKernel Y (-(θ + v / Y)) k_vec l * F_vec θ l‖ ^ 2 := by
      intro θ k_vec
      have hpull : U_vec v θ k_vec =
          (Y : ℂ) * ∑ l ∈ R_box, unlinkDetKernel Y (-(θ + v / Y)) k_vec l * F_vec θ l := by
        dsimp only [U_vec, F_vec]; unfold unlinkBlockU; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        unfold unlinkDetKernel
        have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_pos.ne'
        field_simp [hYC]
      rw [hpull, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY_pos]
    have hU_mono : ∫ θ in minor, (∑ k_vec ∈ R_box, ‖U_vec v θ k_vec‖ ^ 2) ≤
        (Y * M_box) ^ 2 * ∫ θ in minor, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (integrable_finsetSum R_box hU_int)
        (hF_int_min.const_mul ((Y * M_box) ^ 2)) hminor_meas fun θ hθ => ?_
      simp_rw [hU_eq_Y θ, ← Finset.mul_sum]
      calc Y ^ 2 * ∑ k_vec ∈ R_box, ‖∑ l ∈ R_box, unlinkDetKernel Y (-(θ + v / Y)) k_vec l * F_vec θ l‖ ^ 2
          ≤ Y ^ 2 * (M_box ^ 2 * ∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hbox θ hθ) (sq_nonneg Y)
        _ = (Y * M_box) ^ 2 * ∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2 := by ring
    calc ∑ x ∈ X_blk, ‖H_v v x‖ ^ 2
        = ∑ k_vec ∈ R_box, ∑ x ∈ X_blk.filter (fun x => phi x.val.1 = k_vec), ‖H_v v x‖ ^ 2 := hpart_X
      _ ≤ ∑ k_vec ∈ R_box, ((V_min ^ k * Y)⁻¹ * ∫ θ in minor, ‖U_vec v θ k_vec‖ ^ 2) :=
            Finset.sum_le_sum hfiber_k
      _ = (V_min ^ k * Y)⁻¹ * ∑ k_vec ∈ R_box, ∫ θ in minor, ‖U_vec v θ k_vec‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = (V_min ^ k * Y)⁻¹ * ∫ θ in minor, (∑ k_vec ∈ R_box, ‖U_vec v θ k_vec‖ ^ 2) := by
            rw [integral_finsetSum R_box hU_int]
      _ ≤ (V_min ^ k * Y)⁻¹ * ((Y * M_box) ^ 2 * ∫ θ in minor, (∑ l ∈ R_box, ‖F_vec θ l‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hU_mono (by positivity)
      _ ≤ (V_min ^ k * Y)⁻¹ * ((Y * M_box) ^ 2 *
            ((V_min ^ k * Y)⁻¹ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2)) := by
            gcongr
      _ = (M_box / V_min ^ k) ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
            have hVk_ne : V_min ^ k ≠ 0 := (pow_pos hV_min k).ne'
            field_simp [hY_pos.ne', hVk_ne]
  -- Continuity and uniform boundedness of `v ↦ H_v v x` for every `x ∈ X_blk`.
  have hHv_cont_bdd : ∀ x ∈ X_blk,
      Continuous (fun v => H_v v x) ∧ ∃ C : ℝ, ∀ v : ℝ, ‖H_v v x‖ ≤ C := by
    intro x _
    set b_vec := bVecOfDiv x.val.2.1 d_tuple
    let c_x : ℂ := ((D / (d : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (∏ i : Fin k, primeWeight (V_i i) (b_vec i)) : ℝ) : ℂ) *
      ((η_Y (∏ i, b_vec i) : ℝ) : ℂ)
    have hH_rew : (fun v => H_v v x) = fun v =>
        c_x * ∑ l ∈ R_box, eReal (-(v / Y) * (det2 (phi x.val.1) l : ℝ)) *
          ∫ θ in minor, eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ)) - θ * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l := by
      ext v
      change c_x * ∫ θ in minor, eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
          (∑ l ∈ R_box, eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l) = _
      congr 1
      have hterm_int : ∀ l ∈ R_box,
          IntegrableOn (fun θ : ℝ =>
            eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
              (eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l)) minor volume := by
        intro l _
        have hcont : Continuous (fun θ : ℝ =>
            eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
              (eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l)) := by
          have h1 : Continuous (fun θ : ℝ => eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ)))) := by
            unfold eReal; fun_prop
          have h2 : Continuous (fun θ : ℝ => eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ))) := by
            unfold eReal; fun_prop
          exact h1.mul (h2.mul (hF_cont l))
        exact hcont.continuousOn.integrableOn_Icc.mono_set (hminor_sub.trans Set.Ico_subset_Icc_self)
      have hswap : ∫ θ in minor, eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
          (∑ l ∈ R_box, eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l) =
          ∑ l ∈ R_box, ∫ θ in minor, eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
            (eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l) := by
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum R_box hterm_int
      rw [hswap]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hminor_meas fun θ _ => ?_
      have hexp : eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
          eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) =
          eReal (-(v / Y) * (det2 (phi x.val.1) l : ℝ)) *
          eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ)) - θ * (det2 (phi x.val.1) l : ℝ)) := by
        rw [← eReal_add, ← eReal_add]; congr 1; ring
      calc eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
              (eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l)
          = (eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ))) *
              eReal (-(θ + v / Y) * (det2 (phi x.val.1) l : ℝ))) * F_vec θ l := by ring
        _ = eReal (-(v / Y) * (det2 (phi x.val.1) l : ℝ)) *
              (eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ)) - θ * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l) := by
            rw [hexp]; ring
    refine ⟨?_, ‖c_x‖ * ∑ l ∈ R_box, ‖∫ θ in minor,
        eReal (-(θ * ((∏ i, b_vec i : ℕ) : ℝ)) - θ * (det2 (phi x.val.1) l : ℝ)) * F_vec θ l‖, fun v => ?_⟩
    · rw [hH_rew]
      exact continuous_const.mul (continuous_finsetSum R_box fun l _ => by
        have h1 : Continuous (fun v : ℝ => eReal (-(v / Y) * (det2 (phi x.val.1) l : ℝ))) := by
          unfold eReal; fun_prop
        exact h1.mul continuous_const)
    · rw [congrFun hH_rew v, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)) (norm_nonneg _)
      rw [norm_mul, norm_eReal, one_mul]
  -- Exact identity: `√(μ x) * (block sum at x) = ∫ v : ℝ, 𝓕 ψ₁C v * H_v v x`.
  let ψ₁C : ℝ → ℂ := fun t => (ψ₁ t : ℂ)
  have hFourier_rep : ∀ x ∈ X_blk,
      ((Real.sqrt (modelMeasure V_i x) : ℝ) : ℂ) *
        (((D / (d : ℝ) : ℝ) : ℂ) * ∑ y ∈ Y_blk,
          let b_vec := bVecOfDiv x.val.2.1 d_tuple
          let a_vec := bVecOfDiv y.val.2.1 d_tuple
          (∏ i : Fin k, tw i (a_vec i)) *
            ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y) =
      ∫ v : ℝ, 𝓕 ψ₁C v * H_v v x :=
    fun x hx => unlink_block_fourier_rep hV_pos hF_int hF_inv d_tuple m_mem R_box phi X_blk Y_blk
      (fun z hz => ⟨(hX_sub z hz).1, (hX_sub z hz).2.1⟩) hY_sub
      (fun y hy => hphi_mem y.val.1 (modelState_props y).1 (hXY_div x₀ hx₀ y hy) (hXY_near x₀ hx₀ y hy))
      (fun z hz y hy => hphi_det z.val.1 y.val.1 (hX_div x₀ hx₀ z hz) (hXY_div x₀ hx₀ y hy)) f hx
  -- Split `∫ v : ℝ = ∫_{S₁} + ∫_{S₂}` at cutoff `U = L_val ^ A₀` and bound each via `weighted_integral_l2_bound`.
  let U : ℝ := L_val ^ A₀
  have hU_ge1 : 1 ≤ U := Real.one_le_rpow (by linarith) hA₀.le
  let S₁ : Set ℝ := {v : ℝ | |v| ≤ U}
  let S₂ : Set ℝ := {v : ℝ | U < |v|}
  have hS₁_meas : MeasurableSet S₁ := measurableSet_le continuous_abs.measurable measurable_const
  have hS₂_meas : MeasurableSet S₂ := measurableSet_lt measurable_const continuous_abs.measurable
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro v h1 h2; exact not_lt.mpr (show |v| ≤ U from h1) h2
  have hS_univ : S₁ ∪ S₂ = Set.univ := by
    ext v; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_or_gt |v| U
  let B₁ : ℝ := (2 * Real.pi * 192 * C_F * C_box / V_min ^ k) *
    (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)
  let B₂ : ℝ := (9 * C_F * C_box / V_min ^ k) *
    (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hE_Y_nn : 0 ≤ ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 :=
    Finset.sum_nonneg fun y _ => mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _)
  -- Piece 1 (`|v| ≤ L_val ^ A₀`): minor-arc `unlink_min_operator_bound` + `L¹` norm `≤ 2 π C_F`.
  have hPiece1 :
      ∑ x ∈ X_blk, ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ ^ 2 ≤
        B₁ ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
    let M₁ : ℝ := 192 * C_box * (C_log * L_val ^ (β - A₀) + Y ^ (-1 / 10 : ℝ) * Real.log Y)
    have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
    have hbound1 := weighted_integral_l2_bound X_blk hS₁_meas hF_int.integrableOn H_v
      (fun x hx => (hHv_cont_bdd x hx).1)
      (fun x hx => let ⟨C, hC⟩ := (hHv_cont_bdd x hx).2; ⟨C, fun v _ => hC v⟩)
      (div_nonneg hM₁_nn (pow_nonneg hV_min.le k)) hE_Y_nn (fun v hv => by
        refine hHv_from_box v M₁ hM₁_nn fun θ hθ => ?_
        have hmin_v : IsMinorArc (L_val ^ A₀) Y (-(θ + v / Y)) :=
          isMinorArc_neg (isMinorArc_add_div_Y hL_pos hY_pos hθ.1 hθ.2 hv)
        exact unlink_min_operator_bound hY hL hA₀ hCbox_ge1 hLQY hlogY hA' hB' hAB hA_le hB_le
          hmin_v (F_vec θ))
    have hIw1 : ∫ v in S₁, ‖𝓕 ψ₁C v‖ ≤ 2 * Real.pi * C_F :=
      (setIntegral_le_integral hF_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans hF_l1
    have hcoef1 : (∫ v in S₁, ‖𝓕 ψ₁C v‖) * (M₁ / V_min ^ k) ≤ B₁ := by
      have h1 : (∫ v in S₁, ‖𝓕 ψ₁C v‖) * (M₁ / V_min ^ k) ≤ (2 * Real.pi * C_F) * (M₁ / V_min ^ k) :=
        mul_le_mul_of_nonneg_right hIw1 (div_nonneg hM₁_nn (pow_nonneg hV_min.le k))
      have h2 : (2 * Real.pi * C_F) * (M₁ / V_min ^ k) = B₁ := by
        dsimp only [M₁, B₁]; ring_nf
      linarith
    exact hbound1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (div_nonneg hM₁_nn (pow_nonneg hV_min.le k))) hcoef1 2) hE_Y_nn)
  -- Piece 2 (`|v| > L_val ^ A₀`): trivial `9 C_box` bound + Fourier tail `≤ C_F / L_val^(2 A₀)`.
  have hPiece2 :
      ∑ x ∈ X_blk, ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖ ^ 2 ≤
        B₂ ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
    let M₂ : ℝ := 9 * C_box
    have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; linarith
    have hbound2 := weighted_integral_l2_bound X_blk hS₂_meas hF_int.integrableOn H_v
      (fun x hx => (hHv_cont_bdd x hx).1)
      (fun x hx => let ⟨C, hC⟩ := (hHv_cont_bdd x hx).2; ⟨C, fun v _ => hC v⟩)
      (div_nonneg hM₂_nn (pow_nonneg hV_min.le k)) hE_Y_nn (fun v _ =>
        hHv_from_box v M₂ hM₂_nn fun θ _ =>
          unlinkDetKernel_box_trivial_bound hY_pos hA' hB' hAB (F_vec θ))
    have hIw2 : ∫ v in S₂, ‖𝓕 ψ₁C v‖ ≤ C_F / U ^ 2 := hF_tail U hU_ge1
    have hU2_le : 1 / U ^ 2 ≤ C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y := by
      have hpow : 1 / U ^ 2 = L_val ^ (-2 * A₀) := by
        dsimp only [U]
        rw [one_div, ← Real.rpow_natCast (L_val ^ A₀) 2, ← Real.rpow_mul hL_pos.le,
          ← Real.rpow_neg hL_pos.le]
        congr 1; push_cast; ring
      rw [hpow]
      have h1 : L_val ^ (-2 * A₀) ≤ L_val ^ (β - A₀) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : L_val ^ (β - A₀) ≤ C_log * L_val ^ (β - A₀) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hL_pos.le _) hC_log
      have h3 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) * Real.log Y :=
        mul_nonneg (Real.rpow_nonneg hY_pos.le _) hlogY_nn
      exact (h1.trans h2).trans (le_add_of_nonneg_right h3)
    have hcoef2 : (∫ v in S₂, ‖𝓕 ψ₁C v‖) * (M₂ / V_min ^ k) ≤ B₂ := by
      have h1 : (∫ v in S₂, ‖𝓕 ψ₁C v‖) * (M₂ / V_min ^ k) ≤ (C_F / U ^ 2) * (M₂ / V_min ^ k) :=
        mul_le_mul_of_nonneg_right hIw2 (div_nonneg hM₂_nn (pow_nonneg hV_min.le k))
      have h2 : (C_F / U ^ 2) * (M₂ / V_min ^ k) = (9 * C_F * C_box / V_min ^ k) * (1 / U ^ 2) := by
        dsimp only [M₂]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hU2_le (by positivity))
    exact hbound2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (div_nonneg hM₂_nn (pow_nonneg hV_min.le k))) hcoef2 2) hE_Y_nn)
  -- Combine Piece 1 + Piece 2 by `L²` triangle inequality (`B₁ + B₂ = B_blk`).
  have hsplit_x : ∀ x ∈ X_blk,
      ∫ v : ℝ, 𝓕 ψ₁C v * H_v v x =
        (∫ v in S₁, 𝓕 ψ₁C v * H_v v x) + (∫ v in S₂, 𝓕 ψ₁C v * H_v v x) := by
    intro x hx
    obtain ⟨C, hC⟩ := (hHv_cont_bdd x hx).2
    have hint_all : Integrable (fun v => 𝓕 ψ₁C v * H_v v x) := by
      refine Integrable.mono' (hF_int.norm.const_mul (max C 0))
        (hF_int.aestronglyMeasurable.mul (hHv_cont_bdd x hx).1.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hC v).trans (le_max_left C 0)) (norm_nonneg _)
    rw [← MeasureTheory.setIntegral_univ, ← hS_univ,
      setIntegral_union hS_disj hS₂_meas hint_all.integrableOn hint_all.integrableOn]
  have hLHS_eq :
      ∑ x ∈ X_blk, modelMeasure V_i x *
        ‖((D / (d : ℝ) : ℝ) : ℂ) * ∑ y ∈ Y_blk,
            let b_vec := bVecOfDiv x.val.2.1 d_tuple
            let a_vec := bVecOfDiv y.val.2.1 d_tuple
            (∏ i : Fin k, tw i (a_vec i)) *
              ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
              ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
              H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y‖ ^ 2 =
      ∑ x ∈ X_blk, ‖(∫ v in S₁, 𝓕 ψ₁C v * H_v v x) + (∫ v in S₂, 𝓕 ψ₁C v * H_v v x)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    conv_rhs =>
      rw [← hsplit_x x hx, ← hFourier_rep x hx, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (modelMeasure_pos hV_pos x).le]
  rw [hLHS_eq]
  -- `L²` triangle inequality on `X_blk`.
  have hcs : ∑ x ∈ X_blk, ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ * ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖ ≤
      B₁ * B₂ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq X_blk
      (fun x => ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖) (fun x => ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖)
    have h2 : (∑ x ∈ X_blk, ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ * ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖) ^ 2 ≤
        (B₁ * B₂ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2) ^ 2 := by
      calc _ ≤ (∑ x ∈ X_blk, ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ ^ 2) *
                (∑ x ∈ X_blk, ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖ ^ 2) := h1
        _ ≤ (B₁ ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2) *
              (B₂ ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2) :=
            mul_le_mul hPiece1 hPiece2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (B₁ * B₂ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq h2 (mul_nonneg (mul_nonneg hB₁_nn hB₂_nn) hE_Y_nn)
  have hB_sum : B₁ + B₂ = B_blk := by dsimp only [B₁, B₂, B_blk]; ring
  calc ∑ x ∈ X_blk, ‖(∫ v in S₁, 𝓕 ψ₁C v * H_v v x) + (∫ v in S₂, 𝓕 ψ₁C v * H_v v x)‖ ^ 2
      ≤ ∑ x ∈ X_blk, (‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ ^ 2 +
          2 * (‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ * ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖) +
          ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖ ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
          (∫ v in S₁, 𝓕 ψ₁C v * H_v v x) (∫ v in S₂, 𝓕 ψ₁C v * H_v v x)) 2
        linarith [show (‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ + ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖) ^ 2 =
          ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ ^ 2 +
          2 * (‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ * ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖) +
          ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖ ^ 2 by ring]
    _ = (∑ x ∈ X_blk, ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ ^ 2) +
          2 * (∑ x ∈ X_blk, ‖∫ v in S₁, 𝓕 ψ₁C v * H_v v x‖ * ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖) +
          (∑ x ∈ X_blk, ‖∫ v in S₂, 𝓕 ψ₁C v * H_v v x‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (B₁ + B₂) ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by
        linarith [hPiece1, hPiece2, hcs, show (B₁ + B₂) ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 =
          B₁ ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 +
          2 * (B₁ * B₂ * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2) +
          B₂ ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 by ring]
    _ = B_blk ^ 2 * ∑ y ∈ Y_blk, modelMeasure V_i y * ‖f y‖ ^ 2 := by rw [hB_sum]

/-- Full `d_tuple`-fiber `L²` bound for `unlinkFiberOp` via `(m, mod-d class)` block-diagonality
and 3-diagonal slope-block decomposition (`δ ∈ {-1, 0, 1}`). -/
private lemma unlinkFiberOp_l2_bound {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min L_val A₀ β Y D rTilde C_psi C_log C_F : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hY : 16 ≤ Y) (hL : 2 ≤ L_val) (hA₀ : 0 < A₀) (hβ : 0 ≤ β)
    (hD : 0 < D) (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log)
    (hLQY : L_val ^ A₀ ≤ Y) (hlogY : 1 + Real.log Y ≤ C_log * L_val ^ β)
    (hCF_pos : 0 < C_F)
    (hF_int : Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hF_inv : ∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x))
    (hF_l1 : (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖) ≤ 2 * Real.pi * C_F)
    (hF_tail : ∀ U : ℝ, 1 ≤ U →
      ∫ v in {v : ℝ | U < |v|}, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖ ≤ C_F / U ^ 2)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16)
    (d_tuple : Fin k → Finset ℕ) (hd_mem : d_tuple ∈ padTuples P J)
    (f : ModelState P J M₀_mem W_set → ℂ) :
    let C' : ℝ := max 2 (2 * (131072 * C_psi + 256))
    let C_box : ℝ := 4 * C' ^ 2
    let C_main_u : ℝ := 3 * (2 * Real.pi * 192 + 9) * C_F * C_box / V_min ^ k
    ∑ x ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set => d_tuple ∈ stateDivTuples x),
        modelMeasure V_i x *
          ‖unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x‖ ^ 2 ≤
      (C_main_u * (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)) ^ 2 *
        ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set => d_tuple ∈ stateDivTuples y),
          modelMeasure V_i y * ‖f y‖ ^ 2 := by
  intro C' C_box C_main_u
  have hY_pos : 0 < Y := by linarith
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hd_sub : ∀ i, d_tuple i ⊆ P i := fun i =>
    (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hd_mem i)).1
  set d : ℕ := tupleProd d_tuple
  have hd_ge1 : 1 ≤ d := by
    dsimp only [d]; unfold tupleProd
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun p hp => (hP_prime i p (hd_sub i hp)).pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge1
  by_cases hd_range : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D
  · -- Slope coordinate `xSlope w = w.2 / tauPlusR rTilde w` and block index `blk w = ⌊xSlope w / W_x⌋`.
    let W_x : ℝ := 256 * C_psi * (d : ℝ) * Y
    have hWx_pos : 0 < W_x := by dsimp only [W_x]; positivity
    let xSlope : Vec2 → ℝ := fun w => (w.2 : ℝ) / tauPlusR rTilde w
    let blk : Vec2 → ℤ := fun w => ⌊xSlope w / W_x⌋
    have hslope_diff : ∀ w₁ w₂ : Vec2, w₁ ∈ W_set → w₂ ∈ W_set →
        xSlope w₂ - xSlope w₁ = (det2 w₁ w₂ : ℝ) / (tauPlusR rTilde w₁ * tauPlusR rTilde w₂) := by
      intro w₁ w₂ h1 h2
      have ht1 : 0 < tauPlusR rTilde w₁ := by linarith [(hW_prim w₁ h1).2.1]
      have ht2 : 0 < tauPlusR rTilde w₂ := by linarith [(hW_prim w₂ h2).2.1]
      dsimp only [xSlope]
      field_simp [ht1.ne', ht2.ne']
      unfold tauPlusR det2; push_cast; ring
    have hfar_zero : ∀ w₁ w₂ : Vec2, w₁ ∈ W_set → w₂ ∈ W_set → (d : ℤ) ∣ det2 w₁ w₂ →
        blk w₂ - blk w₁ ∉ ({-1, 0, 1} : Finset ℤ) →
        ∀ a b : ℤ, H_min L_val A₀ Y ψ₁ (det2 w₁ w₂ / (d : ℤ)) a b = 0 := by
      intro w₁ w₂ h1 h2 hdvd hfar a b
      have hdiff_ge2 : (2 : ℤ) ≤ |blk w₂ - blk w₁| := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hfar
        have h1' : blk w₂ - blk w₁ ≠ -1 := hfar.1
        have h2' : blk w₂ - blk w₁ ≠ 0 := hfar.2.1
        have h3' : blk w₂ - blk w₁ ≠ 1 := hfar.2.2
        rcases abs_cases (blk w₂ - blk w₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hx_gt : W_x < |xSlope w₂ - xSlope w₁| := by
        have hfl1 := Int.floor_le (xSlope w₁ / W_x)
        have hlt1 := Int.lt_floor_add_one (xSlope w₁ / W_x)
        have hfl2 := Int.floor_le (xSlope w₂ / W_x)
        have hlt2 := Int.lt_floor_add_one (xSlope w₂ / W_x)
        have hdiv_gt : 1 < |xSlope w₂ / W_x - xSlope w₁ / W_x| := by
          have h2R : (2 : ℝ) ≤ |(blk w₂ - blk w₁ : ℤ)| := by exact_mod_cast hdiff_ge2
          push_cast at h2R
          rcases le_or_gt (blk w₁) (blk w₂) with hle | hgt
          · have hge2 : (2 : ℝ) ≤ (blk w₂ : ℝ) - (blk w₁ : ℝ) := by
              rw [abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hle))] at h2R; exact h2R
            have hlt : 1 < xSlope w₂ / W_x - xSlope w₁ / W_x := by linarith
            exact lt_of_lt_of_le hlt (le_abs_self _)
          · have hge2 : (2 : ℝ) ≤ (blk w₁ : ℝ) - (blk w₂ : ℝ) := by
              rw [abs_of_neg (by exact_mod_cast (sub_neg.mpr hgt))] at h2R; linarith
            have hlt : 1 < xSlope w₁ / W_x - xSlope w₂ / W_x := by linarith
            have habs : |xSlope w₂ / W_x - xSlope w₁ / W_x| = |xSlope w₁ / W_x - xSlope w₂ / W_x| := by
              rw [← abs_neg]; ring_nf
            rw [habs]
            exact lt_of_lt_of_le hlt (le_abs_self _)
        rw [← sub_div, abs_div, abs_of_pos hWx_pos, one_lt_div hWx_pos] at hdiv_gt
        exact hdiv_gt
      have hdet_gt : C_psi * (d : ℝ) * Y < |(det2 w₁ w₂ : ℝ)| := by
        have ht1 := (hW_prim w₁ h1).2.1
        have ht2 := (hW_prim w₂ h2).2.1
        have hprod_ge : (1 : ℝ) / 256 ≤ tauPlusR rTilde w₁ * tauPlusR rTilde w₂ := by nlinarith
        have hprod_pos : 0 < tauPlusR rTilde w₁ * tauPlusR rTilde w₂ := by linarith
        have hsd := hslope_diff w₁ w₂ h1 h2
        rw [hsd, abs_div, abs_of_pos hprod_pos, lt_div_iff₀ hprod_pos] at hx_gt
        have hmul : C_psi * (d : ℝ) * Y ≤ W_x * (tauPlusR rTilde w₁ * tauPlusR rTilde w₂) := by
          dsimp only [W_x]; nlinarith [show 0 ≤ C_psi * (d : ℝ) * Y by positivity]
        linarith
      have hgt_C : C_psi < |((det2 w₁ w₂ / (d : ℤ) : ℤ) : ℝ) / Y| := by
        have hmul : (d : ℝ) * ((det2 w₁ w₂ / (d : ℤ) : ℤ) : ℝ) = (det2 w₁ w₂ : ℝ) := by
          exact_mod_cast Int.mul_ediv_cancel' hdvd
        rw [abs_div, abs_of_pos hY_pos, lt_div_iff₀ hY_pos]
        have h1 : (d : ℝ) * |((det2 w₁ w₂ / (d : ℤ) : ℤ) : ℝ)| = |(det2 w₁ w₂ : ℝ)| := by
          rw [← abs_of_pos hd_pos, ← abs_mul, hmul]
        have h2 : (d : ℝ) * (C_psi * Y) < (d : ℝ) * |((det2 w₁ w₂ / (d : ℤ) : ℤ) : ℝ)| := by
          rw [h1]; linarith
        exact lt_of_mul_lt_mul_left h2 hd_pos.le
      unfold H_min
      rw [hψ_supp _ hgt_C, Complex.ofReal_zero, zero_mul]
    have hnear_of_blk : ∀ w₁ w₂ : Vec2, w₁ ∈ W_set → w₂ ∈ W_set →
        |blk w₂ - blk w₁| ≤ 1 →
        |(det2 w₁ w₂ : ℝ)| ≤ 2 * 256 ^ 2 * C_psi * (d : ℝ) * Y := by
      intro w₁ w₂ h1 h2 hle1
      have hfl1 := Int.floor_le (xSlope w₁ / W_x)
      have hlt1 := Int.lt_floor_add_one (xSlope w₁ / W_x)
      have hfl2 := Int.floor_le (xSlope w₂ / W_x)
      have hlt2 := Int.lt_floor_add_one (xSlope w₂ / W_x)
      have h1R : |(blk w₂ : ℝ) - (blk w₁ : ℝ)| ≤ 1 := by exact_mod_cast hle1
      rw [abs_le] at h1R
      have hdiv_le : |xSlope w₂ / W_x - xSlope w₁ / W_x| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos hWx_pos, div_le_iff₀ hWx_pos] at hdiv_le
      have hsd := hslope_diff w₁ w₂ h1 h2
      have ht1 := (hW_prim w₁ h1).2
      have ht2 := (hW_prim w₂ h2).2
      have hprod_pos : 0 < tauPlusR rTilde w₁ * tauPlusR rTilde w₂ := by nlinarith [ht1.1, ht2.1]
      have hprod_le : tauPlusR rTilde w₁ * tauPlusR rTilde w₂ ≤ 256 := by nlinarith [ht1.2, ht2.2]
      rw [hsd, abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos] at hdiv_le
      calc |(det2 w₁ w₂ : ℝ)|
          ≤ 2 * W_x * (tauPlusR rTilde w₁ * tauPlusR rTilde w₂) := hdiv_le
        _ ≤ 2 * W_x * 256 := by nlinarith [hWx_pos]
        _ = 2 * 256 ^ 2 * C_psi * (d : ℝ) * Y := by dsimp only [W_x]; ring
    -- Split `unlinkFiberOp` into 3 diagonal operators `T_δ` (`δ ∈ {-1, 0, 1}`).
    let S_d : Finset (ModelState P J M₀_mem W_set) :=
      Finset.univ.filter fun x => d_tuple ∈ stateDivTuples x
    let T_diag : ℤ → ModelState P J M₀_mem W_set → ℂ := fun δ x =>
      if d_tuple ∈ stateDivTuples x ∧
         isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) then
        let b_vec := bVecOfDiv x.val.2.1 d_tuple
        ((D / (d : ℝ) : ℝ) : ℂ) *
          ∑ y ∈ S_d.filter (fun y =>
              y.val.2.2 = x.val.2.2 ∧
              isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
              modDClassKey d_tuple y.val.1 = modDClassKey d_tuple x.val.1 ∧
              blk y.val.1 = blk x.val.1 + δ),
            let a_vec := bVecOfDiv y.val.2.1 d_tuple
            (∏ i : Fin k, tw i (a_vec i)) *
              ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
              ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
              H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y
      else 0
    have hsum_3diag : ∀ x ∈ S_d,
        unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x =
          ∑ δ ∈ ({-1, 0, 1} : Finset ℤ), T_diag δ x := by
      intro x hx
      have hx_d : d_tuple ∈ stateDivTuples x := (Finset.mem_filter.mp hx).2
      unfold unlinkFiberOp
      dsimp only [T_diag]
      by_cases hgx : isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)
      · have hcond : d_tuple ∈ stateDivTuples x ∧
            isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
            D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D := ⟨hx_d, hgx, hd_range.1, hd_range.2⟩
        rw [ite_eq_left hcond]
        simp only [hx_d, hgx, and_self, ↓reduceIte]
        rw [← Finset.mul_sum]
        congr 1
        set Y_all := Finset.univ.filter fun y : ModelState P J M₀_mem W_set =>
          y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
          isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
          (d : ℤ) ∣ det2 x.val.1 y.val.1
        have hY_split : ∀ y ∈ Y_all,
            (if blk y.val.1 - blk x.val.1 ∈ ({-1, 0, 1} : Finset ℤ) then (1 : ℂ) else 0) *
              ((∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
                ((∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
                ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) * η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i) : ℝ) : ℂ) *
                H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                  ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                  ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ) * f y) =
            (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
              ((∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
              ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) * η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i) : ℝ) : ℂ) *
              H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ) * f y := by
          intro y hy
          split_ifs with hnear
          · rw [one_mul]
          · rw [zero_mul, hfar_zero x.val.1 y.val.1 (modelState_props x).1 (modelState_props y).1
              (Finset.mem_filter.mp hy).2.2.2.2 hnear, mul_zero, zero_mul]
        rw [← Finset.sum_congr rfl hY_split]
        rw [← Finset.sum_biUnion]
        · simp_rw [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Y_all, S_d]
          constructor
          · rintro ⟨⟨hm, hd_y, hgy, hdvd⟩, hblk⟩
            refine ⟨blk y.val.1 - blk x.val.1, hblk, hd_y, hm, hgy, ?_, by omega⟩
            exact ((modDClassKey_eq_iff_dvd_det2 hP_prime hP_disj hd_sub
              (hW_prim x.val.1 (modelState_props x).1).1 (hW_prim y.val.1 (modelState_props y).1).1).mpr hdvd).symm
          · rintro ⟨δ, hδ, hd_y, hm, hgy, hcls, hblk⟩
            have hdvd : (d : ℤ) ∣ det2 x.val.1 y.val.1 :=
              (modDClassKey_eq_iff_dvd_det2 hP_prime hP_disj hd_sub
                (hW_prim x.val.1 (modelState_props x).1).1 (hW_prim y.val.1 (modelState_props y).1).1).mp hcls.symm
            have hsub_eq : blk y.val.1 - blk x.val.1 = δ := by omega
            exact ⟨⟨hm, hd_y, hgy, hdvd⟩, by rwa [hsub_eq]⟩
        · intro δ₁ _ δ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          have h1 := (Finset.mem_filter.mp hy1).2.2.2.2
          have h2 := (Finset.mem_filter.mp hy2).2.2.2.2
          exact hne (by omega)
      · simp only [hgx, false_and, and_false, ↓reduceIte, Finset.sum_const_zero]
    -- Bound each diagonal `δ ∈ {-1, 0, 1}` by partitioning `S_d` into `(m, cls, m_idx)` blocks.
    let B_blk : ℝ := ((2 * Real.pi * 192 + 9) * C_F * C_box / V_min ^ k) *
      (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)
    have hdiag_bound : ∀ δ ∈ ({-1, 0, 1} : Finset ℤ),
        ∑ x ∈ S_d, modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 ≤
          B_blk ^ 2 * ∑ y ∈ S_d, modelMeasure V_i y * ‖f y‖ ^ 2 := by
      intro δ hδ
      have hδ_abs : |δ| ≤ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
        rcases hδ with rfl | rfl | rfl <;> norm_num
      let blkKey : ModelState P J M₀_mem W_set →
          (Fin k → Finset (ℕ × Option ℕ)) × (Fin k → Finset (ℕ × Option ℕ)) × ℤ :=
        fun x => (x.val.2.2, modDClassKey d_tuple x.val.1, blk x.val.1)
      let Keys := S_d.image blkKey
      have hpart_LHS : ∑ x ∈ S_d, modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 =
          ∑ K ∈ Keys, ∑ x ∈ S_d.filter (fun x => blkKey x = K),
            modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 := by
        rw [Finset.sum_fiberwise_of_maps_to fun x hx => Finset.mem_image_of_mem blkKey hx]
      rw [hpart_LHS]
      have hper_key : ∀ K ∈ Keys,
          ∑ x ∈ S_d.filter (fun x => blkKey x = K), modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 ≤
            B_blk ^ 2 * ∑ y ∈ S_d.filter (fun y => blkKey y = (K.1, K.2.1, K.2.2 + δ)),
              modelMeasure V_i y * ‖f y‖ ^ 2 := by
        intro K _
        let X_blk := (S_d.filter (fun x => blkKey x = K)).filter
          (fun x => isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde))
        let Y_blk := (S_d.filter (fun y => blkKey y = (K.1, K.2.1, K.2.2 + δ))).filter
          (fun y => isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde))
        have hX_lhs : ∑ x ∈ S_d.filter (fun x => blkKey x = K), modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 =
            ∑ x ∈ X_blk, modelMeasure V_i x *
              ‖((D / (d : ℝ) : ℝ) : ℂ) * ∑ y ∈ Y_blk,
                  let b_vec := bVecOfDiv x.val.2.1 d_tuple
                  let a_vec := bVecOfDiv y.val.2.1 d_tuple
                  (∏ i : Fin k, tw i (a_vec i)) *
                    ((∏ i : Fin k, primeWeight (V_i i) (a_vec i) : ℝ) : ℂ) *
                    ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                    H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                      ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) * f y‖ ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not (S_d.filter fun x => blkKey x = K)
            (fun x => isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde))]
          have hbad0 : ∑ x ∈ (S_d.filter fun x => blkKey x = K).filter
              (fun x => ¬ isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)),
              modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hng := (Finset.mem_filter.mp hx).2
            dsimp only [T_diag]; simp [hng]
          rw [hbad0, add_zero]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 := Finset.mem_filter.mp hx
          have hx2 := Finset.mem_filter.mp hx1.1
          have hxd := (Finset.mem_filter.mp hx2.1).2
          have hxk := hx2.2
          dsimp only [T_diag]
          simp only [hxd, hx1.2, and_self, ↓reduceIte]
          refine congrArg (fun z : ℂ => modelMeasure V_i x * ‖((D / (d : ℝ) : ℝ) : ℂ) * z‖ ^ 2) ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          have hxm : x.val.2.2 = K.1 := congrArg Prod.fst hxk
          have hxcls : modDClassKey d_tuple x.val.1 = K.2.1 := congrArg (fun p => p.2.1) hxk
          have hxblk : blk x.val.1 = K.2.2 := congrArg (fun p => p.2.2) hxk
          ext y
          simp only [Y_blk, Finset.mem_filter, blkKey, Prod.ext_iff]
          constructor
          · rintro ⟨hyS, hym, hgy, hycls, hyblk⟩
            exact ⟨⟨hyS, hym.trans hxm, hycls.trans hxcls, by omega⟩, hgy⟩
          · rintro ⟨⟨hyS, hym, hycls, hyblk⟩, hgy⟩
            exact ⟨hyS, hym.trans hxm.symm, hgy, hycls.trans hxcls.symm, by omega⟩
        rw [hX_lhs]
        have hblk_bd := unlink_single_block_l2_bound hV_min hV_lo hY hL hA₀ hβ hD hC_psi hC_log
          hLQY hlogY hCF_pos hF_int hF_inv hF_l1 hF_tail hη_bdd hη_supp htw_one hP_prime hP_disj
          hW_prim d_tuple hd_mem hd_range.1 K.1 X_blk Y_blk
          (fun x hx => by
            have h1 := Finset.mem_filter.mp hx
            have h2 := Finset.mem_filter.mp h1.1
            exact ⟨congrArg Prod.fst h2.2, (Finset.mem_filter.mp h2.1).2, h1.2⟩)
          (fun y hy => by
            have h1 := Finset.mem_filter.mp hy
            have h2 := Finset.mem_filter.mp h1.1
            exact ⟨congrArg Prod.fst h2.2, (Finset.mem_filter.mp h2.1).2⟩)
          (fun x hx x' hx' => by
            have hcls1 : modDClassKey d_tuple x.val.1 = K.2.1 :=
              congrArg (fun p => p.2.1) (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hcls2 : modDClassKey d_tuple x'.val.1 = K.2.1 :=
              congrArg (fun p => p.2.1) (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
            exact (modDClassKey_eq_iff_dvd_det2 hP_prime hP_disj hd_sub
              (hW_prim _ (modelState_props x).1).1 (hW_prim _ (modelState_props x').1).1).mp
              (hcls1.trans hcls2.symm))
          (fun x hx y hy => by
            have hcls1 : modDClassKey d_tuple x.val.1 = K.2.1 :=
              congrArg (fun p => p.2.1) (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hcls2 : modDClassKey d_tuple y.val.1 = K.2.1 :=
              congrArg (fun p => p.2.1) (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
            exact (modDClassKey_eq_iff_dvd_det2 hP_prime hP_disj hd_sub
              (hW_prim _ (modelState_props x).1).1 (hW_prim _ (modelState_props y).1).1).mp
              (hcls1.trans hcls2.symm))
          (fun x hx x' hx' => by
            have hb1 : blk x.val.1 = K.2.2 :=
              congrArg (fun p => p.2.2) (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hb2 : blk x'.val.1 = K.2.2 :=
              congrArg (fun p => p.2.2) (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
            exact hnear_of_blk _ _ (modelState_props x).1 (modelState_props x').1 (by rw [hb1, hb2]; simp))
          (fun x hx y hy => by
            have hb1 : blk x.val.1 = K.2.2 :=
              congrArg (fun p => p.2.2) (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hb2 : blk y.val.1 = K.2.2 + δ :=
              congrArg (fun p => p.2.2) (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
            exact hnear_of_blk _ _ (modelState_props x).1 (modelState_props y).1 (by rw [hb1, hb2]; simpa using hδ_abs))
          f
        refine hblk_bd.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ => mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _)
      have hshift_sum :
          ∑ K ∈ Keys, ∑ y ∈ S_d.filter (fun y => blkKey y = (K.1, K.2.1, K.2.2 + δ)),
            modelMeasure V_i y * ‖f y‖ ^ 2 ≤
          ∑ y ∈ S_d, modelMeasure V_i y * ‖f y‖ ^ 2 := by
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.biUnion_subset.mpr fun K _ => Finset.filter_subset _ _)
            fun y _ _ => mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _)
        · intro K₁ _ K₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          have h1 := (Finset.mem_filter.mp hy1).2
          have h2 := (Finset.mem_filter.mp hy2).2
          have heq := h1.symm.trans h2
          rcases Prod.mk.inj heq with ⟨h1', h2'⟩
          rcases Prod.mk.inj h2' with ⟨h2'', h3''⟩
          exact hne (Prod.ext h1' (Prod.ext h2'' (by omega)))
      calc ∑ K ∈ Keys, ∑ x ∈ S_d.filter (fun x => blkKey x = K), modelMeasure V_i x * ‖T_diag δ x‖ ^ 2
          ≤ ∑ K ∈ Keys, (B_blk ^ 2 * ∑ y ∈ S_d.filter (fun y => blkKey y = (K.1, K.2.1, K.2.2 + δ)),
              modelMeasure V_i y * ‖f y‖ ^ 2) := Finset.sum_le_sum hper_key
        _ = B_blk ^ 2 * ∑ K ∈ Keys, ∑ y ∈ S_d.filter (fun y => blkKey y = (K.1, K.2.1, K.2.2 + δ)),
              modelMeasure V_i y * ‖f y‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ B_blk ^ 2 * ∑ y ∈ S_d, modelMeasure V_i y * ‖f y‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hshift_sum (sq_nonneg _)
    -- Combine the 3 diagonals via `‖∑_{δ ∈ {-1, 0, 1}} T_diag δ x‖² ≤ 3 * ∑_{δ} ‖T_diag δ x‖²`
    -- (gives `9 * B_blk² = (3 * B_blk)²`!).
    have hC_eq : 3 * B_blk = C_main_u * (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y) := by
      dsimp only [B_blk, C_main_u]; ring
    calc ∑ x ∈ S_d, modelMeasure V_i x *
            ‖unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x‖ ^ 2
        = ∑ x ∈ S_d, modelMeasure V_i x * ‖∑ δ ∈ ({-1, 0, 1} : Finset ℤ), T_diag δ x‖ ^ 2 :=
            Finset.sum_congr rfl fun x hx => by rw [hsum_3diag x hx]
      _ ≤ ∑ x ∈ S_d, modelMeasure V_i x *
            ((3 : ℝ) * ∑ δ ∈ ({-1, 0, 1} : Finset ℤ), ‖T_diag δ x‖ ^ 2) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (modelMeasure_pos hV_pos x).le
            have hcs := norm_sum_sq_le_card_mul_sum_norm_sq ({-1, 0, 1} : Finset ℤ) (fun δ => T_diag δ x)
            have hcard3 : (({-1, 0, 1} : Finset ℤ).card : ℝ) = 3 := by norm_num
            rwa [hcard3] at hcs
      _ = 3 * ∑ δ ∈ ({-1, 0, 1} : Finset ℤ), ∑ x ∈ S_d, modelMeasure V_i x * ‖T_diag δ x‖ ^ 2 := by
            simp_rw [← mul_assoc, mul_comm (modelMeasure V_i _) 3, mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ ≤ 3 * ∑ _δ ∈ ({-1, 0, 1} : Finset ℤ), (B_blk ^ 2 * ∑ y ∈ S_d, modelMeasure V_i y * ‖f y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdiag_bound) (by norm_num)
      _ = (3 * B_blk) ^ 2 * ∑ y ∈ S_d, modelMeasure V_i y * ‖f y‖ ^ 2 := by
            have hcard3 : (({-1, 0, 1} : Finset ℤ).card : ℝ) = 3 := by norm_num
            simp only [Finset.sum_const, nsmul_eq_mul, hcard3]; ring
      _ = (C_main_u * (C_log * L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y)) ^ 2 *
            ∑ y ∈ S_d, modelMeasure V_i y * ‖f y‖ ^ 2 := by rw [hC_eq]
  · -- Outside `d ∈ [D, 2D)`, `unlinkFiberOp = 0`.
    have hzero : ∀ x ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set => d_tuple ∈ stateDivTuples x),
        modelMeasure V_i x * ‖unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x‖ ^ 2 = 0 := by
      intro x _
      unfold unlinkFiberOp
      have hfalse : ¬ (d_tuple ∈ stateDivTuples x ∧
          isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
          D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) := fun h => hd_range ⟨h.2.2.1, h.2.2.2⟩
      simp [d, hfalse]
    rw [Finset.sum_eq_zero hzero]
    exact mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _))

/-- Helper: counting targets `w' ∈ W_set` weighted by `‖H_min(det2 w w' / d, a, b)‖` for fixed
`w, d, a, b` gives `≤ 257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)`. -/
private lemma sum_H_min_over_W_le {W_set : Finset Vec2} {rTilde L_val A₀ Y C_psi : ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hC_psi : 0 ≤ C_psi)
    {ψ₁ : ℝ → ℝ} (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16)
    {w : Vec2} (hw : w ∈ W_set) {d : ℕ} (hd : 1 ≤ d) (a b : ℤ) :
    ∑ w' ∈ W_set.filter (fun w' => (d : ℤ) ∣ det2 w w'),
        ‖H_min L_val A₀ Y ψ₁ (det2 w w' / (d : ℤ)) a b‖ ≤
      257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
  have hY_pos : 0 < Y := by linarith
  have hw_p := hW_prim w hw
  have htw_pos : 0 < tauPlusR rTilde w := by linarith [hw_p.2.1]
  have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hH_le : ∀ w' ∈ W_set.filter (fun w' => (d : ℤ) ∣ det2 w w'),
      ‖H_min L_val A₀ Y ψ₁ (det2 w w' / (d : ℤ)) a b‖ ≤
        (if det2 w w' = (d : ℤ) * (b - a) then (1 : ℝ) else 0) +
        (if |((det2 w w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y then 4 * L_val ^ (3 * A₀) / Y else 0) := by
    intro w' hw'
    have hdvd := (Finset.mem_filter.mp hw').2
    set t_tilde : ℤ := det2 w w' / (d : ℤ)
    have hmul : (d : ℤ) * t_tilde = det2 w w' := Int.mul_ediv_cancel' hdvd
    have ht_iff : t_tilde = b - a ↔ det2 w w' = (d : ℤ) * (b - a) := by
      constructor
      · intro h; rw [← hmul, h]
      · intro h; rw [← hmul] at h; exact mul_left_cancel₀ hdZ_ne h
    by_cases hsupp : |(t_tilde : ℝ)| ≤ C_psi * Y
    · rw [ite_eq_left hsupp, H_min_eq_H_raw_sub_H_maj]
      have h1 : ‖H_raw Y ψ₁ t_tilde a b‖ ≤ if t_tilde = b - a then (1 : ℝ) else 0 := by
        unfold H_raw
        split_ifs
        · rw [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bdd _).1]; exact (hψ_bdd _).2
        · simp
      have h2 := H_maj_norm_le t_tilde a b hL hA₀ hY_pos hsep hψ_bdd
      have htri := norm_sub_le (H_raw Y ψ₁ t_tilde a b) (H_maj L_val A₀ Y ψ₁ t_tilde a b)
      by_cases ht : t_tilde = b - a
      · rw [ite_eq_left ht] at h1; rw [ite_eq_left (ht_iff.mp ht)]; linarith
      · rw [ite_eq_right ht] at h1; rw [ite_eq_right (mt ht_iff.mpr ht)]; linarith
    · have hgt : C_psi < |(t_tilde : ℝ) / Y| := by
        rw [abs_div, abs_of_pos hY_pos, lt_div_iff₀ hY_pos]; linarith [not_le.mp hsupp]
      have h0 : H_min L_val A₀ Y ψ₁ t_tilde a b = 0 := by
        unfold H_min; rw [hψ_supp _ hgt, Complex.ofReal_zero, zero_mul]
      rw [h0, norm_zero]
      positivity
  have hcard_257 : ∀ j₁ : ℤ, (W_set.filter fun w' => det2 w w' = j₁).card ≤ 257 := by
    intro j₁
    let w_hat := bezoutComp w
    have hbez : det2 w w_hat = 1 := det2_bezoutComp hw_p.1
    let x₀ : ℝ := (j₁ : ℝ) * rhoRatio w w_hat rTilde
    let I_j0 : Finset ℤ := Finset.Icc ⌈(0 : ℝ) - x₀⌉ ⌊(256 : ℝ) - x₀⌋
    have hsub : W_set.filter (fun w' => det2 w w' = j₁) ⊆
        I_j0.image fun j₀ => (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2) := by
      intro w' hw'
      have hw'W := (Finset.mem_filter.mp hw').1
      have hdet := (Finset.mem_filter.mp hw').2
      obtain ⟨j₀, hj₀⟩ := (det2_eq_iff_linear_comb hbez j₁).mp hdet
      refine Finset.mem_image.mpr ⟨j₀, ?_, hj₀.symm⟩
      have hrat : tauPlusR rTilde w' / tauPlusR rTilde w = (j₀ : ℝ) + x₀ := by
        rw [hj₀]; dsimp only [x₀]; unfold rhoRatio
        rw [div_eq_iff htw_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ htw_pos.ne']
        unfold tauPlusR; dsimp only; push_cast; ring
      have hw'_p := hW_prim w' hw'W
      have hlo : 0 ≤ (j₀ : ℝ) + x₀ := by rw [← hrat]; exact div_nonneg (by linarith [hw'_p.2.1]) htw_pos.le
      have hhi : (j₀ : ℝ) + x₀ ≤ 256 := by rw [← hrat, div_le_iff₀ htw_pos]; linarith [hw_p.2.1, hw'_p.2.2]
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    calc (W_set.filter fun w' => det2 w w' = j₁).card
        ≤ (I_j0.image _).card := Finset.card_le_card hsub
      _ ≤ I_j0.card := Finset.card_image_le
      _ ≤ 257 := by
          dsimp only [I_j0]; rw [Int.card_Icc]
          have h1 : (0 : ℝ) - x₀ ≤ (⌈(0 : ℝ) - x₀⌉ : ℝ) := Int.le_ceil _
          have h2 : (⌊(256 : ℝ) - x₀⌋ : ℝ) ≤ 256 - x₀ := Int.floor_le _
          have hdiff : ((⌊(256 : ℝ) - x₀⌋ - ⌈(0 : ℝ) - x₀⌉ : ℤ) : ℝ) ≤ 256 := by push_cast; linarith
          have hdiffZ : (⌊(256 : ℝ) - x₀⌋ : ℤ) - (⌈(0 : ℝ) - x₀⌉ : ℤ) ≤ 256 := by exact_mod_cast hdiff
          omega
  set W_div := W_set.filter fun w' => (d : ℤ) ∣ det2 w w'
  have hpart1 : ∑ w' ∈ W_div, (if det2 w w' = (d : ℤ) * (b - a) then (1 : ℝ) else 0) ≤ 257 := by
    rw [Finset.sum_boole]
    have hsub : W_div.filter (fun w' => det2 w w' = (d : ℤ) * (b - a)) ⊆
        W_set.filter (fun w' => det2 w w' = (d : ℤ) * (b - a)) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact_mod_cast (Finset.card_le_card hsub).trans (hcard_257 _)
  have hpart2 : ∑ w' ∈ W_div,
      (if |((det2 w w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y then 4 * L_val ^ (3 * A₀) / Y else 0) ≤
      1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set S_supp := W_div.filter fun w' => |((det2 w w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y
    let T_rng : Finset ℤ := Finset.Icc (-⌊C_psi * Y⌋) ⌊C_psi * Y⌋
    have hcard_S : (S_supp.card : ℝ) ≤ 257 * ((2 * C_psi + 1) * Y) := by
      have hmaps : ∀ w' ∈ S_supp, det2 w w' / (d : ℤ) ∈ T_rng := by
        intro w' hw'
        have hle := (Finset.mem_filter.mp hw').2
        rw [abs_le] at hle
        exact Finset.mem_Icc.mpr ⟨by
          have : -(det2 w w' / (d : ℤ)) ≤ ⌊C_psi * Y⌋ := Int.le_floor.mpr (by push_cast; linarith)
          omega, Int.le_floor.mpr hle.2⟩
      have hfib : S_supp.card = ∑ t ∈ T_rng, (S_supp.filter fun w' => det2 w w' / (d : ℤ) = t).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_eq_sum_ones]
      have hper_t : ∀ t ∈ T_rng, (S_supp.filter fun w' => det2 w w' / (d : ℤ) = t).card ≤ 257 := by
        intro t _
        have hsub : S_supp.filter (fun w' => det2 w w' / (d : ℤ) = t) ⊆
            W_set.filter (fun w' => det2 w w' = (d : ℤ) * t) := by
          intro w' hw'
          have hw'1 := Finset.mem_filter.mp hw'
          have hw'2 := Finset.mem_filter.mp (Finset.mem_filter.mp hw'1.1).1
          exact Finset.mem_filter.mpr ⟨hw'2.1, by rw [← hw'1.2, Int.mul_ediv_cancel' hw'2.2]⟩
        exact (Finset.card_le_card hsub).trans (hcard_257 ((d : ℤ) * t))
      have hT_card : (T_rng.card : ℝ) ≤ (2 * C_psi + 1) * Y := by
        dsimp only [T_rng]
        have hfl_nn : 0 ≤ ⌊C_psi * Y⌋ := Int.floor_nonneg.mpr (by positivity)
        have hfl_le : (⌊C_psi * Y⌋ : ℝ) ≤ C_psi * Y := Int.floor_le _
        rw [Int.card_Icc]
        have hcast : (((⌊C_psi * Y⌋ - -⌊C_psi * Y⌋).toNat : ℕ) : ℝ) = 2 * (⌊C_psi * Y⌋ : ℝ) := by
          have : ((⌊C_psi * Y⌋ - -⌊C_psi * Y⌋).toNat : ℤ) = 2 * ⌊C_psi * Y⌋ := by omega
          exact_mod_cast this
        have hcast2 : (((⌊C_psi * Y⌋ + 1 - -⌊C_psi * Y⌋).toNat : ℕ) : ℝ) = 2 * (⌊C_psi * Y⌋ : ℝ) + 1 := by
          have : ((⌊C_psi * Y⌋ + 1 - -⌊C_psi * Y⌋).toNat : ℤ) = 2 * ⌊C_psi * Y⌋ + 1 := by omega
          exact_mod_cast this
        rw [hcast2]; nlinarith
      have hnat : S_supp.card ≤ T_rng.card * 257 := by
        rw [hfib]
        calc ∑ t ∈ T_rng, (S_supp.filter fun w' => det2 w w' / (d : ℤ) = t).card
            ≤ ∑ _t ∈ T_rng, 257 := Finset.sum_le_sum hper_t
          _ = T_rng.card * 257 := by simp [Finset.sum_const]
      calc (S_supp.card : ℝ) ≤ (T_rng.card : ℝ) * 257 := by exact_mod_cast hnat
        _ ≤ ((2 * C_psi + 1) * Y) * 257 := mul_le_mul_of_nonneg_right hT_card (by norm_num)
        _ = 257 * ((2 * C_psi + 1) * Y) := by ring
    calc (S_supp.card : ℝ) * (4 * L_val ^ (3 * A₀) / Y)
        ≤ (257 * ((2 * C_psi + 1) * Y)) * (4 * L_val ^ (3 * A₀) / Y) :=
          mul_le_mul_of_nonneg_right hcard_S (by positivity)
      _ = 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by field_simp [hY_pos.ne']; ring
  calc ∑ w' ∈ W_div, ‖H_min L_val A₀ Y ψ₁ (det2 w w' / (d : ℤ)) a b‖
      ≤ ∑ w' ∈ W_div, ((if det2 w w' = (d : ℤ) * (b - a) then (1 : ℝ) else 0) +
          (if |((det2 w w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y then 4 * L_val ^ (3 * A₀) / Y else 0)) :=
        Finset.sum_le_sum hH_le
    _ = (∑ w' ∈ W_div, if det2 w w' = (d : ℤ) * (b - a) then (1 : ℝ) else 0) +
        (∑ w' ∈ W_div, if |((det2 w w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y then 4 * L_val ^ (3 * A₀) / Y else 0) :=
        Finset.sum_add_distrib
    _ ≤ 257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := add_le_add hpart1 hpart2

/-- Helper: nonneg union bound `∑_{b ∈ s.biUnion t} f b ≤ ∑_{a ∈ s} ∑_{b ∈ t a} f b`. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hsub : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hsub, Finset.sum_union Finset.disjoint_sdiff]
      exact add_le_add le_rfl
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := s.biUnion t) (t := t a))
          fun _ _ _ => hf _)
    linarith

/-- Collision kernel `K_coll` between the exact `(∅, ∅)` model block and the uncoupled divisor-fiber average. -/
private noncomputable def unlinkCollKernel {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (tw : Fin k → ℕ → ℂ)
    (x y : ModelState P J M₀_mem W_set) : ℂ :=
  if isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
     isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
     y.val.2.2 = x.val.2.2 then
    ((1 / (shimProd J : ℝ) : ℝ) : ℂ) *
      ∑ d_tuple ∈ stateDivTuples x,
        if d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
           (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
           (∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = bVecOfDiv x.val.2.1 d_tuple i) then
          ((D / (tupleProd d_tuple : ℝ) : ℝ) : ℂ) *
            (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
            ((∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
            ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) *
              η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
              ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
              ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)
        else 0
  else 0

/-- Exact algebraic identity: `E_coll f x = -(kernelOp (unlinkCollKernel ...) f x)`. -/
private lemma unlinkColl_eq_neg_kernel {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (tw : Fin k → ℕ → ℂ)
    (f : ModelState P J M₀_mem W_set → ℂ) (x : ModelState P J M₀_mem W_set) :
    kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅) f x -
      (1 / (shimProd J : ℂ)) *
        ∑ d_tuple ∈ stateDivTuples x,
          unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x =
    -(kernelOp (unlinkCollKernel V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw) f x) := by
  rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]
  unfold kernelOp
  rw [← Finset.sum_add_distrib]
  by_cases hgx : isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)
  · have hbij_div : Set.InjOn (fun (b_vec : Fin k → ℕ) (i : Fin k) => (x.val.2.1 i).erase (b_vec i))
        (Fintype.piFinset x.val.2.1 : Set (Fin k → ℕ)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      dsimp only at heq
      have h1 := bVecOfDiv_eq_of_erase (Fintype.mem_piFinset.mp hb₁)
      have h2 := bVecOfDiv_eq_of_erase (Fintype.mem_piFinset.mp hb₂)
      rw [← h1, heq, h2]
    have hRHS_rew :
        (1 / (shimProd J : ℂ)) * ∑ d_tuple ∈ stateDivTuples x,
          unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x =
        ∑ y : ModelState P J M₀_mem W_set,
          if isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
             y.val.2.2 = x.val.2.2 then
            (((1 / (shimProd J : ℝ) : ℝ) : ℂ) *
              ∑ d_tuple ∈ stateDivTuples x,
                if d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
                   (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 then
                  ((D / (tupleProd d_tuple : ℝ) : ℝ) : ℂ) *
                    (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
                    ((∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
                    ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) *
                      η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i) : ℝ) : ℂ) *
                    H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
                      ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                      ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)
                else 0) * f y
          else 0 := by
      have hcast_shim : (1 / (shimProd J : ℂ)) = ((1 / (shimProd J : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_shim, Finset.mul_sum]
      have hinner : ∀ d_tuple ∈ stateDivTuples x,
          ((1 / (shimProd J : ℝ) : ℝ) : ℂ) *
            unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x =
          ∑ y : ModelState P J M₀_mem W_set,
            if isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
               y.val.2.2 = x.val.2.2 then
              ((1 / (shimProd J : ℝ) : ℝ) : ℂ) *
                (if d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
                    (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 then
                  ((D / (tupleProd d_tuple : ℝ) : ℝ) : ℂ) *
                    (∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)) *
                    ((∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i) : ℝ) : ℂ) *
                    ((η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) * η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i) : ℝ) : ℂ) *
                    H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
                      ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                      ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)
                else 0) * f y
            else 0 := by
        intro d_tuple hd_x
        unfold unlinkFiberOp
        by_cases hdr : D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D
        · have hcx : d_tuple ∈ stateDivTuples x ∧
              isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
              D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D := ⟨hd_x, hgx, hdr.1, hdr.2⟩
          rw [ite_eq_left hcx]
          dsimp only
          rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hgy : isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
              y.val.2.2 = x.val.2.2
          · by_cases hdy : d_tuple ∈ stateDivTuples y ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1
            · simp only [hgy.1, hgy.2, hdy.1, hdy.2, hdr.1, hdr.2, and_self, ↓reduceIte]; ring
            · have h1 : ¬ (y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
                  isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
                  (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1) := fun h => hdy ⟨h.2.1, h.2.2.2⟩
              have h2 : ¬ (d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
                  (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1) :=
                fun h => hdy ⟨h.1, h.2.2.2⟩
              rw [ite_eq_right h1, ite_eq_left hgy, ite_eq_right h2]
              ring
          · have h1 : ¬ (y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
                isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
                (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1) := fun h => hgy ⟨h.2.2.1, h.1⟩
            simp [hgy, h1]
        · have hcx : ¬ (d_tuple ∈ stateDivTuples x ∧
              isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
              D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D) := fun h => hdr ⟨h.2.2.1, h.2.2.2⟩
          rw [ite_eq_right hcx, mul_zero]
          symm
          refine Finset.sum_eq_zero fun y _ => ?_
          have hcy : ¬ (d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
              (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1) :=
            fun h => hdr ⟨h.2.1, h.2.2.1⟩
          simp [hcy]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hgy : isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
          y.val.2.2 = x.val.2.2
      · simp only [hgy.1, hgy.2, and_self, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
      · simp [hgy]
    rw [hRHS_rew]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hgy : isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
        y.val.2.2 = x.val.2.2
    · rw [ite_eq_left hgy, ← add_mul]
      congr 1
      unfold modelKernelBlock unlinkCollKernel
      simp only [hgx, hgy.1, hgy.2, and_self, ↓reduceIte, Finset.notMem_empty, id_eq]
      rw [← mul_add]
      congr 1
      have hst_x : stateDivTuples x = (Fintype.piFinset x.val.2.1).image
          (fun b_vec i => (x.val.2.1 i).erase (b_vec i)) := rfl
      rw [hst_x, Finset.sum_image hbij_div, Finset.sum_image hbij_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b_vec hb_mem => ?_
      have hb := Fintype.mem_piFinset.mp hb_mem
      set d_tuple : Fin k → Finset ℕ := fun i => (x.val.2.1 i).erase (b_vec i)
      have hbrec : bVecOfDiv x.val.2.1 d_tuple = b_vec := bVecOfDiv_eq_of_erase hb
      rw [hbrec]
      by_cases hdy : d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
          (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1
      · set a_vec := bVecOfDiv y.val.2.1 d_tuple
        have ha_props := (stateDivTuples_props y).2.2 d_tuple hdy.1
        have hcond_d : D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D ∧
            (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 := ⟨hdy.2.1, hdy.2.2.1, hdy.2.2.2⟩
        rw [ite_eq_left hcond_d, ite_eq_left hdy]
        by_cases hcoll : ∃ i : Fin k, a_vec i = b_vec i
        · rw [ite_eq_left ⟨hdy.1, hdy.2.1, hdy.2.2.1, hdy.2.2.2, hcoll⟩]
          have h0 : ∑ a' ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
              (if (y.val.2.1 = fun i => insert (a' i) ((x.val.2.1 i).erase (b_vec i))) ∧
                  (∀ i : Fin k, a' i ∉ (x.val.2.2 i).image Prod.fst) ∧ True then
                (∏ i : Fin k, tw i (a' i)) *
                  ((∏ i : Fin k, windowStepWeight (V_i i) False False (a' i) : ℝ) : ℂ) *
                  ((η_Y (∏ i, a' i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                  H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
                    ((∏ i, a' i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun a' ha' => ?_
            split_ifs with hc
            · exfalso
              obtain ⟨i₀, hi₀⟩ := hcoll
              have ha'_not : a' i₀ ∉ x.val.2.1 i₀ := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha' i₀)).2
              have hy_eq : insert (a_vec i₀) (d_tuple i₀) = insert (a' i₀) (d_tuple i₀) :=
                (ha_props.2.2 i₀).symm.trans (congrFun hc.1 i₀)
              have ha_mem_ins : a_vec i₀ ∈ insert (a' i₀) (d_tuple i₀) :=
                hy_eq ▸ Finset.mem_insert_self _ _
              rw [Finset.mem_insert] at ha_mem_ins
              rcases ha_mem_ins with h_eq | h_in_d
              · exact ha'_not (h_eq ▸ hi₀.symm ▸ hb i₀)
              · exact (Finset.mem_erase.mp h_in_d).1 hi₀
            · rfl
          rw [h0, mul_zero, zero_add]
        · push Not at hcoll
          have hnot_coll : ¬ (d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
              (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
              ∃ i : Fin k, a_vec i = b_vec i) := fun h => let ⟨i, hi⟩ := h.2.2.2.2; hcoll i hi
          rw [ite_eq_right hnot_coll, add_zero]
          have ha_mem_sdiff : ∀ i : Fin k, a_vec i ∈ P i \ x.val.2.1 i := fun i => by
            refine Finset.mem_sdiff.mpr ⟨((modelState_props y).2.1 i).1 (ha_props.1 i), ?_⟩
            intro hmem
            by_cases heq : a_vec i = b_vec i
            · exact hcoll i heq
            · have h_in_d : a_vec i ∈ d_tuple i := Finset.mem_erase.mpr ⟨heq, hmem⟩
              rw [ha_props.2.1 i] at h_in_d
              exact (Finset.mem_erase.mp h_in_d).1 rfl
          have ha_not_mem : ∀ i : Fin k, a_vec i ∉ (x.val.2.2 i).image Prod.fst := fun i => by
            rw [← hgy.2]
            exact Finset.disjoint_left.mp ((modelState_props y).2.2.2.1 i) (ha_props.1 i)
          rw [Finset.sum_eq_single a_vec]
          · have hcond_a : (y.val.2.1 = fun i => insert (a_vec i) ((x.val.2.1 i).erase (b_vec i))) ∧
                (∀ i : Fin k, a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧ True :=
              ⟨funext ha_props.2.2, ha_not_mem, trivial⟩
            rw [ite_eq_left hcond_a]
            have hws : (∏ i : Fin k, windowStepWeight (V_i i) False False (a_vec i)) =
                ∏ i : Fin k, primeWeight (V_i i) (a_vec i) :=
              Finset.prod_congr rfl fun i _ => by simp [windowStepWeight]
            rw [hws]; ring
          · intro a' ha' hne
            split_ifs with hc
            · exfalso; apply hne; funext i
              have ha'_not : a' i ∉ x.val.2.1 i := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha' i)).2
              have ha'_mem : a' i ∈ y.val.2.1 i := by rw [congrFun hc.1 i]; exact Finset.mem_insert_self _ _
              rw [ha_props.2.2 i, Finset.mem_insert] at ha'_mem
              rcases ha'_mem with h | h
              · exact h
              · exact absurd (Finset.mem_of_mem_erase h) ha'_not
            · rfl
          · intro hnot; exact absurd (Fintype.mem_piFinset.mpr ha_mem_sdiff) hnot
      · have hnot_c : ¬ (d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
            (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
            ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = b_vec i) :=
          fun h => hdy ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        rw [ite_eq_right hdy, ite_eq_right hnot_c, add_zero]
        split_ifs with hcond_d
        · convert mul_zero _
          refine Finset.sum_eq_zero fun a' ha' => ?_
          split_ifs with hc
          · exfalso; apply hdy
            refine ⟨?_, hcond_d.1, hcond_d.2.1, hcond_d.2.2⟩
            have ha'_not : ∀ i, a' i ∉ d_tuple i := fun i h =>
              (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha' i)).2 (Finset.mem_of_mem_erase h)
            refine Finset.mem_image.mpr ⟨a', Fintype.mem_piFinset.mpr fun i => ?_, funext fun i => ?_⟩
            · rw [congrFun hc.1 i]; exact Finset.mem_insert_self _ _
            · rw [congrFun hc.1 i, Finset.erase_insert (ha'_not i)]
          · rfl
        · rfl
    · have h1 : ¬ (isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
          isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
          y.val.2.2 = x.val.2.2) := fun h => hgy ⟨h.2.1, h.2.2⟩
      have hK0 : unlinkCollKernel V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw x y = 0 := ite_eq_right h1
      have hM0 : modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅ x y = 0 := by
        unfold modelKernelBlock
        by_cases hgy1 : isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)
        · have hm_ne : y.val.2.2 ≠ x.val.2.2 := fun hm => hgy ⟨hgy1, hm⟩
          simp only [hgx, hgy1, and_self, ↓reduceIte, Finset.notMem_empty, id_eq]
          convert mul_zero _
          refine Finset.sum_eq_zero fun _ _ => ?_
          split_ifs
          · convert mul_zero _
            refine Finset.sum_eq_zero fun _ _ => ?_
            simp [hm_ne]
          · rfl
        · simp [hgy1]
      rw [hM0, hK0, ite_eq_right hgy]; simp
  · have hRHS0 : ∑ d_tuple ∈ stateDivTuples x,
        unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x = 0 := by
      refine Finset.sum_eq_zero fun d_tuple _ => ?_
      unfold unlinkFiberOp; simp [hgx]
    have hLHS0 : ∀ y : ModelState P J M₀_mem W_set,
        modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅ x y * f y +
          unlinkCollKernel V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw x y * f y = 0 := by
      intro y
      unfold modelKernelBlock unlinkCollKernel; simp [hgx]
    rw [Finset.sum_eq_zero fun y _ => hLHS0 y, hRHS0, mul_zero]

/-- Exact decomposition of the `(∅, ∅)` block into the uncoupled divisor-fiber average plus the
diagonal-collision correction operator `E_coll` (`∃ i, a_vec i = b_vec i`), and weighted Schur
bound on `E_coll`. -/
private lemma unlinkCollOp_norm_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde C_psi Δ : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hC_psi : 0 ≤ C_psi) (hΔ_nn : 0 ≤ Δ)
    (hΔ : ∀ i, ∀ p ∈ P i, primeWeight (V_i i) p ≤ Δ)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16) :
    let E_coll : (ModelState P J M₀_mem W_set → ℂ) → (ModelState P J M₀_mem W_set → ℂ) :=
      fun f x =>
        kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅) f x -
          (1 / (shimProd J : ℂ)) *
            ∑ d_tuple ∈ stateDivTuples x,
              unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x
    let C_coll_u : ℝ := (k : ℝ) * (257 + 1028 * (2 * C_psi + 1))
    WeightedOpNormLe (modelMeasure V_i) E_coll (C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ) := by
  intro E_coll C_coll_u
  have hY_pos : 0 < Y := by linarith
  let K_coll := unlinkCollKernel (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set)
    V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw
  have hE_eq_neg_K : ∀ f x, E_coll f x = -(kernelOp K_coll f x) :=
    unlinkColl_eq_neg_kernel V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw
  -- Define the nonneg real majorant `K_coll_abs x y` satisfying `‖K_coll x y‖ ≤ K_coll_abs x y`
  -- and exact weighted symmetry `(μ x / μ y) * K_coll_abs x y = K_coll_abs y x`.
  let K_coll_abs : ModelState P J M₀_mem W_set → ModelState P J M₀_mem W_set → ℝ := fun x y =>
    if y.val.2.2 = x.val.2.2 then
      (1 / (shimProd J : ℝ)) *
        ∑ d_tuple ∈ stateDivTuples x,
          let d := tupleProd d_tuple
          let b_vec := bVecOfDiv x.val.2.1 d_tuple
          let a_vec := bVecOfDiv y.val.2.1 d_tuple
          if d_tuple ∈ stateDivTuples y ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧
             (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧ (∃ i : Fin k, a_vec i = b_vec i) then
            (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
              ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
          else 0
    else 0
  have hK_le_abs : ∀ x y, ‖K_coll x y‖ ≤ K_coll_abs x y := by
    intro x y
    dsimp only [K_coll, K_coll_abs]; unfold unlinkCollKernel
    by_cases hcond : isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
        isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde) ∧
        y.val.2.2 = x.val.2.2
    · have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
      rw [ite_eq_left hcond, ite_eq_left hcond.2.2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (shimProd J : ℝ))]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d_tuple _ => ?_))
        (by positivity)
      split_ifs with hd
      · have hd_pos : (0 : ℝ) < (tupleProd d_tuple : ℝ) := lt_of_lt_of_le hD hd.2.1
        have hDd1 : |D / (tupleProd d_tuple : ℝ)| ≤ 1 := by
          rw [abs_of_pos (div_pos hD hd_pos), div_le_one hd_pos]; exact hd.2.1
        have htw1 : ‖∏ i : Fin k, tw i (bVecOfDiv y.val.2.1 d_tuple i)‖ = 1 := by
          rw [norm_prod]; exact Finset.prod_eq_one fun i _ => htw_one i _
        have hpw_nn : 0 ≤ ∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i) :=
          Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _
        have hη1 : |η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i) * η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i)| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (hη_bdd _) (hη_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        simp only [norm_mul, htw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpw_nn]
        calc |D / (tupleProd d_tuple : ℝ)| *
              (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) *
              (|η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i)| * |η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i)|) *
              ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
                ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)‖
            ≤ 1 * (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) * 1 *
                ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
                  ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                  ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)‖ := by
                have hη1' : |η_Y (∏ i, bVecOfDiv y.val.2.1 d_tuple i)| *
                    |η_Y (∏ i, bVecOfDiv x.val.2.1 d_tuple i)| ≤ 1 := by simpa [abs_mul] using hη1
                have h1 : |D / (tupleProd d_tuple : ℝ)| *
                    (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) ≤
                    1 * (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) :=
                  mul_le_mul_of_nonneg_right hDd1 hpw_nn
                have h2 := mul_le_mul h1 hη1' (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = _ := by ring
      · simp
    · rw [ite_eq_right hcond, norm_zero]
      split_ifs
      · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun d_tuple _ => ?_)
        split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _) (norm_nonneg _)
        · exact le_rfl
      · exact le_rfl
  have hK_abs_symm : ∀ x y, (modelMeasure V_i x / modelMeasure V_i y) * K_coll_abs x y = K_coll_abs y x := by
    intro x y
    dsimp only [K_coll_abs]
    by_cases hm : y.val.2.2 = x.val.2.2
    · rw [ite_eq_left hm, ite_eq_left hm.symm]
      rw [← mul_assoc, mul_comm (modelMeasure V_i x / modelMeasure V_i y), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      -- Restrict both sums to `stateDivTuples x ∩ stateDivTuples y`.
      have hsum_inter : ∀ (A B : Finset (Fin k → Finset ℕ)) (F : (Fin k → Finset ℕ) → ℝ),
          (∀ d ∈ A, d ∉ B → F d = 0) → ∑ d ∈ A, F d = ∑ d ∈ A ∩ B, F d := by
        intro A B F hF
        symm
        exact Finset.sum_subset Finset.inter_subset_left fun d hdA hdAB =>
          hF d hdA (fun hdB => hdAB (Finset.mem_inter.mpr ⟨hdA, hdB⟩))
      rw [hsum_inter (stateDivTuples x) (stateDivTuples y) _ (fun d _ hnot => by simp [hnot]),
        hsum_inter (stateDivTuples y) (stateDivTuples x) _ (fun d _ hnot => by simp [hnot]),
        Finset.inter_comm (stateDivTuples y)]
      refine Finset.sum_congr rfl fun d_tuple hd => ?_
      have hx_d := (Finset.mem_inter.mp hd).1
      have hy_d := (Finset.mem_inter.mp hd).2
      have hcond_iff :
          (d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D ∧
            (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
            ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = bVecOfDiv x.val.2.1 d_tuple i) ↔
          (d_tuple ∈ stateDivTuples x ∧ D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D ∧
            (tupleProd d_tuple : ℤ) ∣ det2 y.val.1 x.val.1 ∧
            ∃ i : Fin k, bVecOfDiv x.val.2.1 d_tuple i = bVecOfDiv y.val.2.1 d_tuple i) := by
        have hdvd_iff : (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ↔
            (tupleProd d_tuple : ℤ) ∣ det2 y.val.1 x.val.1 := by rw [det2_antisymm y.val.1, dvd_neg]
        simp only [hx_d, hy_d, true_and, hdvd_iff]
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun _ => eq_comm
      by_cases hc : d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D ∧
          (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
          ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = bVecOfDiv x.val.2.1 d_tuple i
      · rw [ite_eq_left hc, ite_eq_left (hcond_iff.mp hc)]
        have hrat := modelMeasure_ratio_common_div (V_i := V_i) hm hx_d hy_d
        have hμy_ne : modelMeasure V_i y ≠ 0 := (modelMeasure_pos hV_pos y).ne'
        have hmul_rat : (modelMeasure V_i x / modelMeasure V_i y) *
            (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) =
            ∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv x.val.2.1 d_tuple i) := by
          rw [div_mul_eq_mul_div, hrat, mul_div_cancel_left₀ _ hμy_ne]
        have hH_symm :
            ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
              ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
              ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)‖ =
            ‖H_min L_val A₀ Y ψ₁ (det2 y.val.1 x.val.1 / (tupleProd d_tuple : ℤ))
              ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)
              ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)‖ := by
          have hneg : det2 y.val.1 x.val.1 / (tupleProd d_tuple : ℤ) =
              -(det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ)) := by
            rw [det2_antisymm y.val.1, Int.neg_ediv_of_dvd hc.2.2.2.1]
          rw [hneg, H_min_symm hψ_even]
        rw [← mul_assoc, hmul_rat, hH_symm]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond_iff.mpr h)), mul_zero]
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm), mul_zero]
  -- Row-sum bound on `K_coll_abs`.
  have hrow_abs : ∀ x : ModelState P J M₀_mem W_set,
      ∑ y : ModelState P J M₀_mem W_set, K_coll_abs x y ≤ C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ := by
    intro x
    have hflat : ∑ y : ModelState P J M₀_mem W_set, K_coll_abs x y =
        (1 / (shimProd J : ℝ)) * ∑ d_tuple ∈ stateDivTuples x,
          let d := tupleProd d_tuple
          let b_vec := bVecOfDiv x.val.2.1 d_tuple
          if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
            ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
                (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧ ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = b_vec i),
              (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) *
                ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                  ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
          else 0 := by
      dsimp only [K_coll_abs]
      rw [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun d_tuple _ => ?_
      split_ifs with hdr
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hm : y.val.2.2 = x.val.2.2
        · simp only [hm, hdr.1, hdr.2, true_and, ↓reduceIte]
        · simp [hm]
      · refine Finset.sum_eq_zero fun y _ => ?_
        have hfalse : ¬ (d_tuple ∈ stateDivTuples y ∧ D ≤ (tupleProd d_tuple : ℝ) ∧
            (tupleProd d_tuple : ℝ) < 2 * D ∧ (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
            ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = bVecOfDiv x.val.2.1 d_tuple i) :=
          fun h => hdr ⟨h.2.1, h.2.2.1⟩
        simp [hfalse]
    rw [hflat]
    have hper_d : ∀ d_tuple ∈ stateDivTuples x,
        (if D ≤ (tupleProd d_tuple : ℝ) ∧ (tupleProd d_tuple : ℝ) < 2 * D then
          ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
              y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
              (tupleProd d_tuple : ℤ) ∣ det2 x.val.1 y.val.1 ∧
              ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = bVecOfDiv x.val.2.1 d_tuple i),
            (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) *
              ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (tupleProd d_tuple : ℤ))
                ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ)
                ((∏ i, bVecOfDiv x.val.2.1 d_tuple i : ℕ) : ℤ)‖
        else 0) ≤ C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ := by
      intro d_tuple hd_x
      split_ifs with hdr
      · set d := tupleProd d_tuple
        set b_vec := bVecOfDiv x.val.2.1 d_tuple
        have hd_sub : ∀ i, d_tuple i ⊆ P i := fun i =>
          (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp ((stateDivTuples_props x).1 hd_x) i)).1
        have hd_ge1 : 1 ≤ d := by
          dsimp only [d]; unfold tupleProd
          exact Finset.prod_pos fun i _ => Finset.prod_pos fun p hp => (hP_prime i p (hd_sub i hp)).pos
        -- Inject `(y ↦ (bVecOfDiv y.val.2.1 d_tuple, y.val.1))` into `((Fintype.piFinset P).filter (∃ i, a i = b i)) ×ˢ W_div`.
        let Y_set := Finset.univ.filter fun y : ModelState P J M₀_mem W_set =>
          y.val.2.2 = x.val.2.2 ∧ d_tuple ∈ stateDivTuples y ∧
          (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧ ∃ i : Fin k, bVecOfDiv y.val.2.1 d_tuple i = b_vec i
        let A_coll := (Fintype.piFinset P).filter fun a_vec => ∃ i : Fin k, a_vec i = b_vec i
        let W_div := W_set.filter fun w' => (d : ℤ) ∣ det2 x.val.1 w'
        let emb : ModelState P J M₀_mem W_set → (Fin k → ℕ) × Vec2 := fun y => (bVecOfDiv y.val.2.1 d_tuple, y.val.1)
        have hemb_inj : Set.InjOn emb (Y_set : Set (ModelState P J M₀_mem W_set)) := by
          intro y₁ hy₁ y₂ hy₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
          have ha_eq : bVecOfDiv y₁.val.2.1 d_tuple = bVecOfDiv y₂.val.2.1 d_tuple := congrArg Prod.fst heq
          have hw_eq : y₁.val.1 = y₂.val.1 := congrArg Prod.snd heq
          have hc_eq : y₁.val.2.1 = y₂.val.2.1 := funext fun i => by
            rw [((stateDivTuples_props y₁).2.2 d_tuple h1.2.1).2.2 i,
              ((stateDivTuples_props y₂).2.2 d_tuple h2.2.1).2.2 i, congrFun ha_eq i]
          exact Subtype.ext (Prod.ext hw_eq (Prod.ext hc_eq (h1.1.trans h2.1.symm)))
        have hemb_sub : Y_set.image emb ⊆ A_coll ×ˢ W_div := by
          intro p hp
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
          have hy' := (Finset.mem_filter.mp hy).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
            ((modelState_props y).2.1 i).1 (((stateDivTuples_props y).2.2 d_tuple hy'.2.1).1 i), hy'.2.2.2⟩,
            Finset.mem_filter.mpr ⟨(modelState_props y).1, hy'.2.2.1⟩⟩
        have hstep1 : ∑ y ∈ Y_set,
            (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) *
              ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
            ∑ a_vec ∈ A_coll, (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
              (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) := by
          have hrew : ∑ y ∈ Y_set,
              (∏ i : Fin k, primeWeight (V_i i) (bVecOfDiv y.val.2.1 d_tuple i)) *
                ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                  ((∏ i, bVecOfDiv y.val.2.1 d_tuple i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ =
              ∑ p ∈ Y_set.image emb,
                (∏ i : Fin k, primeWeight (V_i i) (p.1 i)) *
                  ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 p.2 / (d : ℤ))
                    ((∏ i, p.1 i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
            (Finset.sum_image (f := fun p : (Fin k → ℕ) × Vec2 =>
              (∏ i : Fin k, primeWeight (V_i i) (p.1 i)) *
                ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 p.2 / (d : ℤ))
                  ((∏ i, p.1 i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) hemb_inj).symm
          rw [hrew]
          calc ∑ p ∈ Y_set.image emb,
                (∏ i : Fin k, primeWeight (V_i i) (p.1 i)) *
                  ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 p.2 / (d : ℤ))
                    ((∏ i, p.1 i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
              ≤ ∑ p ∈ A_coll ×ˢ W_div,
                  (∏ i : Fin k, primeWeight (V_i i) (p.1 i)) *
                    ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 p.2 / (d : ℤ))
                      ((∏ i, p.1 i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hemb_sub fun _ _ _ =>
                  mul_nonneg (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _) (norm_nonneg _)
            _ = ∑ a_vec ∈ A_coll, (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                  ∑ w' ∈ W_div, ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
                rw [Finset.sum_product]
                refine Finset.sum_congr rfl fun a_vec _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ a_vec ∈ A_coll, (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                  (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) :=
                Finset.sum_le_sum fun a_vec _ => mul_le_mul_of_nonneg_left
                  (sum_H_min_over_W_le hL hA₀ hY hsep hC_psi hψ_bdd hψ_supp hW_prim (modelState_props x).1 hd_ge1 _ _)
                  (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
        -- Union bound `∑_{a_vec ∈ A_coll} ∏ primeWeight ≤ k * Δ` (indicator sum, zero `biUnion` overhead).
        have hA_sum : ∑ a_vec ∈ A_coll, ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤ (k : ℝ) * Δ := by
          have hper_i0 : ∀ i₀ : Fin k,
              ∑ a_vec ∈ (Fintype.piFinset P).filter (fun a_vec => a_vec i₀ = b_vec i₀),
                ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤ Δ := by
            intro i₀
            have hb_in : b_vec i₀ ∈ P i₀ :=
              ((modelState_props x).2.1 i₀).1 (((stateDivTuples_props x).2.2 d_tuple hd_x).1 i₀)
            have hfilt_eq : (Fintype.piFinset P).filter (fun a_vec => a_vec i₀ = b_vec i₀) =
                Fintype.piFinset fun i : Fin k => if i = i₀ then {b_vec i₀} else P i := by
              ext a_vec
              simp only [Finset.mem_filter, Fintype.mem_piFinset]
              constructor
              · rintro ⟨haP, heq⟩ i
                split_ifs with hi
                · subst hi; exact Finset.mem_singleton.mpr heq
                · exact haP i
              · intro hall
                refine ⟨fun i => ?_, Finset.mem_singleton.mp (by simpa using hall i₀)⟩
                have hi := hall i
                by_cases heq : i = i₀
                · subst heq; simp only [↓reduceIte, Finset.mem_singleton] at hi; rwa [hi]
                · simpa [heq] using hi
            rw [hfilt_eq, ← Finset.prod_univ_sum]
            calc ∏ i : Fin k, ∑ p ∈ (if i = i₀ then {b_vec i₀} else P i), primeWeight (V_i i) p
                ≤ ∏ i : Fin k, (if i = i₀ then Δ else (1 : ℝ)) := by
                  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => primeWeight_nonneg' (hV_pos i).le _)
                    fun i _ => ?_
                  split_ifs with hi
                  · subst hi; simp only [Finset.sum_singleton]; exact hΔ i (b_vec i) hb_in
                  · rw [hVi_eq i]
                    exact sum_primeWeight_le_one (fun p hp => (hP_prime i p hp).one_le)
                      (hVi_eq i ▸ hV_pos i)
              _ = Δ := by simp
          have hind_le : ∀ a_vec ∈ A_coll,
              ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤
                (∑ i₀ : Fin k, if a_vec i₀ = b_vec i₀ then (1 : ℝ) else 0) *
                  ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := by
            intro a_vec ha
            obtain ⟨_, i₀, hi₀⟩ := Finset.mem_filter.mp ha
            have h1 : (1 : ℝ) ≤ ∑ j : Fin k, if a_vec j = b_vec j then (1 : ℝ) else 0 := by
              have hmem : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i₀
              have hle := Finset.single_le_sum (f := fun j : Fin k => if a_vec j = b_vec j then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) hmem
              simpa [hi₀] using hle
            have hnn : 0 ≤ ∏ i : Fin k, primeWeight (V_i i) (a_vec i) :=
              Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hnn
          have hswap_ind :
              ∑ a_vec ∈ Fintype.piFinset P,
                (∑ i₀ : Fin k, if a_vec i₀ = b_vec i₀ then (1 : ℝ) else 0) *
                  ∏ i : Fin k, primeWeight (V_i i) (a_vec i) =
              ∑ i₀ : Fin k, ∑ a_vec ∈ (Fintype.piFinset P).filter (fun a_vec => a_vec i₀ = b_vec i₀),
                ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₀ _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a_vec _ => by split_ifs <;> simp
          calc ∑ a_vec ∈ A_coll, ∏ i : Fin k, primeWeight (V_i i) (a_vec i)
              ≤ ∑ a_vec ∈ A_coll,
                  (∑ i₀ : Fin k, if a_vec i₀ = b_vec i₀ then (1 : ℝ) else 0) *
                    ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := Finset.sum_le_sum hind_le
            _ ≤ ∑ a_vec ∈ Fintype.piFinset P,
                  (∑ i₀ : Fin k, if a_vec i₀ = b_vec i₀ then (1 : ℝ) else 0) *
                    ∏ i : Fin k, primeWeight (V_i i) (a_vec i) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  mul_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                    (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
            _ = ∑ i₀ : Fin k, ∑ a_vec ∈ (Fintype.piFinset P).filter (fun a_vec => a_vec i₀ = b_vec i₀),
                  ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := hswap_ind
            _ ≤ ∑ _i₀ : Fin k, Δ := Finset.sum_le_sum fun i₀ _ => hper_i0 i₀
            _ = (k : ℝ) * Δ := by simp [Finset.sum_const]
        have hconst_le : 257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) ≤
            (257 + 1028 * (2 * C_psi + 1)) * (1 + L_val ^ (3 * A₀)) := by
          have h1 : 0 ≤ 257 * L_val ^ (3 * A₀) := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
          have h2 : 0 ≤ 1028 * (2 * C_psi + 1) := by positivity
          linarith
        calc ∑ y ∈ Y_set, _
            ≤ (∑ a_vec ∈ A_coll, ∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) := by
              rw [Finset.sum_mul]; exact hstep1
          _ ≤ ((k : ℝ) * Δ) * ((257 + 1028 * (2 * C_psi + 1)) * (1 + L_val ^ (3 * A₀))) :=
              mul_le_mul hA_sum hconst_le (by positivity) (by positivity)
          _ = C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ := by dsimp only [C_coll_u]; ring
      · positivity
    have hcard_d : ((stateDivTuples x).card : ℝ) ≤ (shimProd J : ℝ) := by
      exact_mod_cast (stateDivTuples_props x).2.1
    have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    calc (1 / (shimProd J : ℝ)) * ∑ d_tuple ∈ stateDivTuples x, _
        ≤ (1 / (shimProd J : ℝ)) * ∑ _d_tuple ∈ stateDivTuples x, (C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_d) (by positivity)
      _ = ((stateDivTuples x).card : ℝ) / (shimProd J : ℝ) * (C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ) := by
          simp [Finset.sum_const]; ring
      _ ≤ 1 * (C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ) :=
          mul_le_mul_of_nonneg_right ((div_le_one hshim_pos).mpr hcard_d) (by positivity)
      _ = C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ := one_mul _
  -- Apply `WeightedOpNormLe.of_schur` to `K_coll`, then negate to get `E_coll`.
  have hB_nn : 0 ≤ C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ := by dsimp only [C_coll_u]; positivity
  have hK_op := WeightedOpNormLe.of_schur (modelMeasure_pos hV_pos) K_coll hB_nn hB_nn
    (fun x => (Finset.sum_le_sum fun y _ => hK_le_abs x y).trans (hrow_abs x))
    (fun y => by
      calc ∑ x : ModelState P J M₀_mem W_set, (modelMeasure V_i x / modelMeasure V_i y) * ‖K_coll x y‖
          ≤ ∑ x : ModelState P J M₀_mem W_set, (modelMeasure V_i x / modelMeasure V_i y) * K_coll_abs x y :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hK_le_abs x y)
              (div_nonneg (modelMeasure_pos hV_pos x).le (modelMeasure_pos hV_pos y).le)
        _ = ∑ x : ModelState P J M₀_mem W_set, K_coll_abs y x :=
            Finset.sum_congr rfl fun x _ => hK_abs_symm x y
        _ ≤ C_coll_u * (1 + L_val ^ (3 * A₀)) * Δ := hrow_abs y)
  rw [Real.sqrt_mul_self hB_nn] at hK_op
  have hneg := hK_op.neg
  refine ⟨hneg.1, fun f => ?_⟩
  have hfun : E_coll f = fun x => -kernelOp K_coll f x := funext (hE_eq_neg_K f)
  rw [hfun]
  exact hneg.2 f

/-- **Complete Single-Step `unlink-min` Operator Norm Bound (`S = I = ∅`)**:
combines `unlinkFiberOp_l2_bound`, `unlinkCollOp_norm_le`, and
`PrimeLifetimeModel.unlink_min_step_norm_le` to bound the `(∅, ∅)` model block for ANY
unit-modulus birth-phase twist `tw`. -/
theorem unlink_min_model_norm_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min L_val A₀ β Y D rTilde C_psi C_log C_F Δ : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hY : 16 ≤ Y) (hL : 2 ≤ L_val) (hA₀ : 0 < A₀) (hβ : 0 ≤ β)
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log)
    (hLQY : L_val ^ A₀ ≤ Y) (hlogY : 1 + Real.log Y ≤ C_log * L_val ^ β)
    (hCF_pos : 0 < C_F)
    (hF_int : Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))))
    (hF_inv : ∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x))
    (hF_l1 : (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖) ≤ 2 * Real.pi * C_F)
    (hF_tail : ∀ U : ℝ, 1 ≤ U →
      ∫ v in {v : ℝ | U < |v|}, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖ ≤ C_F / U ^ 2)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hΔ_nn : 0 ≤ Δ) (hΔ : ∀ i, ∀ p ∈ P i, primeWeight (V_i i) p ≤ Δ)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16) :
    let C' : ℝ := max 2 (2 * (131072 * C_psi + 256))
    let C_box : ℝ := 4 * C' ^ 2
    let C_main_u : ℝ := 3 * (2 * Real.pi * 192 + 9) * C_F * C_box / V_min ^ k
    let C_coll_u : ℝ := (k : ℝ) * (257 + 1028 * (2 * C_psi + 1))
    let C_tot_u : ℝ := max (C_main_u * max C_log 1) C_coll_u
    WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
      (kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅))
      (C_tot_u * (L_val ^ (β - A₀) + Y ^ (-(1 / 10 : ℝ)) * Real.log Y + (1 + L_val ^ (3 * A₀)) * Δ)) := by
  intro C' C_box C_main_u C_coll_u C_tot_u
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  let hshim : HeteroShim k := ⟨J⟩
  have hshim_eq : hshim.shimProduct = shimProd J := rfl
  let E_coll : (ModelState P J M₀_mem W_set → ℂ) → (ModelState P J M₀_mem W_set → ℂ) :=
    fun f x =>
      kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅) f x -
        (1 / (shimProd J : ℂ)) *
          ∑ d_tuple ∈ stateDivTuples x,
            unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x
  have hcoll := unlinkCollOp_norm_le (J := J) (M₀_mem := M₀_mem) (lam := lam)
    hV_pos hVi_eq (by linarith) hA₀.le (by linarith) hsep hD
    (by linarith) hΔ_nn hΔ hψ_even hψ_bdd hψ_supp hη_bdd htw_one hP_prime hW_prim
  have hstep := unlink_min_step_norm_le (modelMeasure_pos hV_pos) hshim
    (padTuples P J) stateDivTuples
    (fun x => (stateDivTuples_props x).1)
    (fun x => (stateDivTuples_props x).2.1)
    (unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw) E_coll
    (L := L_val) (Y := Y) (A₀ := A₀) (β := β) (Δ := Δ)
    (C_main := C_main_u) (C_log := C_log) (C_coll := C_coll_u)
    (by linarith) (by linarith) hΔ_nn (by dsimp only [C_main_u, C_box, C']; positivity) (by linarith)
    (fun f => by
      refine ⟨fun d_tuple => ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
          d_tuple ∈ stateDivTuples y), modelMeasure V_i y * ‖f y‖ ^ 2, ?_, ?_⟩
      · intro d_tuple hd
        exact unlinkFiberOp_l2_bound (lam := lam) hV_min hV_lo hY hL hA₀ hβ hD hC_psi hC_log hLQY hlogY
          hCF_pos hF_int hF_inv hF_l1 hF_tail hψ_supp hη_bdd hη_supp htw_one hP_prime hP_disj
          hW_prim d_tuple hd f
      · have hswap : ∑ d_tuple ∈ padTuples P J,
            ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set => d_tuple ∈ stateDivTuples y),
              modelMeasure V_i y * ‖f y‖ ^ 2 =
            ∑ y : ModelState P J M₀_mem W_set,
              ((stateDivTuples y).card : ℝ) * (modelMeasure V_i y * ‖f y‖ ^ 2) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine congrArg (fun S : Finset (Fin k → Finset ℕ) =>
            (S.card : ℝ) * (modelMeasure V_i y * ‖f y‖ ^ 2)) ?_
          ext d_tuple
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => (stateDivTuples_props y).1 h
        rw [hswap, hshim_eq]
        unfold weightedNormSq
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (stateDivTuples_props y).2.1)
          (mul_nonneg (modelMeasure_pos hV_pos y).le (sq_nonneg _)))
    hcoll
  refine ⟨hstep.1, fun f => ?_⟩
  have hfun : kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅) f =
      fun x => (1 / (hshim.shimProduct : ℂ)) *
        (∑ d_tuple ∈ stateDivTuples x, unlinkFiberOp V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw d_tuple f x) +
        E_coll f x := by
    ext x; dsimp only [E_coll]; rw [hshim_eq]; ring
  rw [hfun]
  exact hstep.2 f

end UnlinkMinNorm

/-! ### 3A.5 Single-Step `link-raw` and `link-maj` Operator Norm Bounds (`S ∪ I ≠ ∅`) -/

section LinkRawAndMajNorm

/-- Join a vector on `I` and a vector on `Finset.univ \ I` into a vector on `Fin k`. -/
private def joinFinVec {k : ℕ} (I : Finset (Fin k))
    (a_I : (i : I) → ℕ) (a_F : (i : (Finset.univ \ I : Finset (Fin k))) → ℕ) : Fin k → ℕ :=
  fun i => if h : i ∈ I then a_I ⟨i, h⟩ else a_F ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩

private lemma joinFinVec_mem {k : ℕ} (I : Finset (Fin k))
    (a_I : (i : I) → ℕ) (a_F : (i : (Finset.univ \ I : Finset (Fin k))) → ℕ)
    {i : Fin k} (hi : i ∈ I) : joinFinVec I a_I a_F i = a_I ⟨i, hi⟩ :=
  dite_eq_left hi

private lemma joinFinVec_notMem {k : ℕ} (I : Finset (Fin k))
    (a_I : (i : I) → ℕ) (a_F : (i : (Finset.univ \ I : Finset (Fin k))) → ℕ)
    {i : Fin k} (hi : i ∉ I) :
    joinFinVec I a_I a_F i = a_F ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩ :=
  dite_eq_right hi

/-- Exact splitting of `∑ a ∈ Fintype.piFinset Q, g a` along `I` and `Finset.univ \ I`. -/
private lemma sum_piFinset_split_I {k : ℕ} {β : Type*} [AddCommMonoid β]
    (Q : Fin k → Finset ℕ) (I : Finset (Fin k)) (g : (Fin k → ℕ) → β) :
    ∑ a ∈ Fintype.piFinset Q, g a =
      ∑ a_I ∈ Fintype.piFinset (fun i : I => Q i.1),
        ∑ a_F ∈ Fintype.piFinset (fun i : (Finset.univ \ I : Finset (Fin k)) => Q i.1),
          g (joinFinVec I a_I a_F) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun a => (fun i : I => a i.1, fun i : (Finset.univ \ I : Finset (Fin k)) => a i.1))
    (fun p => joinFinVec I p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have ha' := Fintype.mem_piFinset.mp ha
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ha' i.1,
      Fintype.mem_piFinset.mpr fun i => ha' i.1⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ I
    · rw [joinFinVec_mem I p.1 p.2 hi]; exact Fintype.mem_piFinset.mp hp1 ⟨i, hi⟩
    · rw [joinFinVec_notMem I p.1 p.2 hi]; exact Fintype.mem_piFinset.mp hp2 _
  · intro a _
    funext i
    by_cases hi : i ∈ I
    · exact joinFinVec_mem I _ _ hi
    · exact joinFinVec_notMem I _ _ hi
  · rintro ⟨a_I, a_F⟩ _
    ext1
    · funext ⟨i, hi⟩; exact joinFinVec_mem I a_I a_F hi
    · funext ⟨i, hi⟩
      have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
      exact joinFinVec_notMem I a_I a_F hni
  · intro a _
    congr 1
    funext i
    dsimp only
    by_cases hi : i ∈ I
    · exact (joinFinVec_mem I (fun j : I => a j.1) (fun j : (Finset.univ \ I : Finset (Fin k)) => a j.1) hi).symm
    · exact (joinFinVec_notMem I (fun j : I => a j.1) (fun j : (Finset.univ \ I : Finset (Fin k)) => a j.1) hi).symm

/-- Universal row-sum majorization for `modelKernelBlock` with ANY edge kernel `K_edge` and
unit-modulus birth-phase twist `tw`. -/
private lemma modelKernelBlock_row_sum_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {Y D rTilde : ℝ} {η_Y : ℕ → ℝ} {K_edge : ℤ → ℤ → ℤ → ℂ}
    {tw : Fin k → ℕ → ℂ}
    (hV_pos : ∀ i, 0 < V_i i) (hD : 0 < D)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (S I : Finset (Fin k)) (x : ModelState P J M₀_mem W_set) :
    ∑ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw S I x y‖ ≤
      if isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) then
        (1 / (shimProd J : ℝ)) *
          ∑ b_vec ∈ Fintype.piFinset x.val.2.1,
            let d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
            let d := tupleProd d_tuple
            if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                ∑ w' ∈ W_set.filter (fun w' =>
                    (d : ℤ) ∣ det2 x.val.1 w' ∧
                    ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                                 else a_vec i ∉ (x.val.2.2 i).image Prod.fst),
                  ‖K_edge (det2 x.val.1 w' / (d : ℤ))
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
            else 0
      else 0 := by
  by_cases hgx : isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)
  · rw [ite_eq_left hgx]
    have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    have hws_nn : ∀ (a_vec : Fin k → ℕ),
        0 ≤ ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) := fun a_vec =>
      Finset.prod_nonneg fun i _ => by
        unfold windowStepWeight primeWeight; split_ifs <;> positivity [hV_pos i]
    have hper_y : ∀ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw S I x y‖ ≤
          (1 / (shimProd J : ℝ)) *
            ∑ b_vec ∈ Fintype.piFinset x.val.2.1,
              let d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
              let d := tupleProd d_tuple
              if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                  if (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                     (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                     (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                   else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                     (y.val.2.2 = fun i =>
                       (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                       (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                        else x.val.2.2 i)) then
                    (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                      ‖K_edge (det2 x.val.1 y.val.1 / (d : ℤ))
                        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                  else 0
              else 0 := by
      intro y
      unfold modelKernelBlock
      by_cases hgy : isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)
      · rw [ite_eq_left ⟨hgx, hgy⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (shimProd J : ℝ))]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b_vec _ => ?_))
          (by positivity)
        set d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
        set d := tupleProd d_tuple
        by_cases hdr : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D
        · rw [ite_eq_left hdr]
          by_cases hdvd : (d : ℤ) ∣ det2 x.val.1 y.val.1
          · rw [ite_eq_left ⟨hdr.1, hdr.2, hdvd⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hdr.1
            have hDd1 : |D / (d : ℝ)| ≤ 1 := by
              rw [abs_of_pos (div_pos hD hd_pos), div_le_one hd_pos]; exact hdr.1
            calc |D / (d : ℝ)| * ‖∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i), _‖
                ≤ 1 * ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i), ‖_‖ :=
                  mul_le_mul hDd1 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
              _ = ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i), ‖_‖ := one_mul _
              _ ≤ _ := by
                  refine Finset.sum_le_sum fun a_vec _ => ?_
                  split_ifs with hc1 hc2
                  · have htw1 : ‖∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)‖ = 1 := by
                      rw [norm_prod]
                      exact Finset.prod_eq_one fun i _ => by split_ifs <;> [exact norm_one; exact htw_one i _]
                    have hη1 : |η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)| ≤ 1 :=
                      (mul_le_mul (hη_bdd _) (hη_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                    simp only [norm_mul, htw1, one_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg (hws_nn a_vec)]
                    calc (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                          (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
                          ‖K_edge (det2 x.val.1 y.val.1 / (d : ℤ))
                            ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                        ≤ (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) * 1 *
                            ‖K_edge (det2 x.val.1 y.val.1 / (d : ℤ))
                              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left hη1 (hws_nn a_vec)) (norm_nonneg _)
                      _ = (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                            ‖K_edge (det2 x.val.1 y.val.1 / (d : ℤ))
                              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by ring
                  · exfalso; exact hc2 ⟨hdvd, hc1.1, hc1.2.1, hc1.2.2⟩
                  · rw [norm_zero]; exact mul_nonneg (hws_nn a_vec) (norm_nonneg _)
                  · rw [norm_zero]
          · have hfalse : ¬ (D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 x.val.1 y.val.1) :=
              fun h => hdvd h.2.2
            rw [ite_eq_right hfalse, norm_zero]
            exact Finset.sum_nonneg fun a_vec _ => by
              split_ifs <;> [exact mul_nonneg (hws_nn a_vec) (norm_nonneg _); exact le_rfl]
        · have hfalse : ¬ (D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 x.val.1 y.val.1) :=
            fun h => hdr ⟨h.1, h.2.1⟩
          rw [ite_eq_right hdr, ite_eq_right hfalse, norm_zero]
      · have hnot : ¬ (isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
            isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)) :=
          fun h => hgy h.2
        rw [ite_eq_right hnot, norm_zero]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun b_vec _ => ?_)
        dsimp only
        split_ifs
        · exact Finset.sum_nonneg fun a_vec _ => by
            split_ifs <;> [exact mul_nonneg (hws_nn a_vec) (norm_nonneg _); exact le_rfl]
        · exact le_rfl
    calc ∑ y : ModelState P J M₀_mem W_set,
            ‖modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw S I x y‖
        ≤ ∑ y : ModelState P J M₀_mem W_set, _ := Finset.sum_le_sum fun y _ => hper_y y
      _ = (1 / (shimProd J : ℝ)) * ∑ b_vec ∈ Fintype.piFinset x.val.2.1,
            let d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
            let d := tupleProd d_tuple
            if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                    (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                    (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                    (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                  else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                    (y.val.2.2 = fun i =>
                      (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                      (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                       else x.val.2.2 i))),
                  ‖K_edge (det2 x.val.1 y.val.1 / (d : ℤ))
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
            else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun b_vec _ => ?_
          dsimp only
          by_cases hdr : D ≤ (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℝ) ∧
              (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℝ) < 2 * D
          · simp only [hdr.1, hdr.2, and_self, ↓reduceIte]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a_vec _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
          · simp only [hdr, ↓reduceIte, Finset.sum_const_zero]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b_vec _ => ?_) (by positivity)
          dsimp only
          split_ifs with hdr
          · refine Finset.sum_le_sum fun a_vec _ => mul_le_mul_of_nonneg_left ?_ (hws_nn a_vec)
            set d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
            set d := tupleProd d_tuple
            set Y_f := Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
              (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
              (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
              (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                            else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
              (y.val.2.2 = fun i =>
                (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                 else x.val.2.2 i)))
            have hinj : Set.InjOn (fun y : ModelState P J M₀_mem W_set => y.val.1)
                (Y_f : Set (ModelState P J M₀_mem W_set)) := by
              intro y₁ hy₁ y₂ hy₂ hw_eq
              have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
              dsimp only at hw_eq
              have hc_eq : y₁.val.2.1 = y₂.val.2.1 := h1.2.1.trans h2.2.1.symm
              have hm_eq : y₁.val.2.2 = y₂.val.2.2 := by rw [h1.2.2.2, h2.2.2.2, hw_eq]
              exact Subtype.ext (Prod.ext hw_eq (Prod.ext hc_eq hm_eq))
            have hsub : Y_f.image (fun y : ModelState P J M₀_mem W_set => y.val.1) ⊆
                W_set.filter (fun w' => (d : ℤ) ∣ det2 x.val.1 w' ∧
                  ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                               else a_vec i ∉ (x.val.2.2 i).image Prod.fst) := by
              intro w' hw'
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
              have hy' := (Finset.mem_filter.mp hy).2
              exact Finset.mem_filter.mpr ⟨(modelState_props y).1, hy'.1, hy'.2.2.1⟩
            have hrew : ∑ y ∈ Y_f, ‖K_edge (det2 x.val.1 y.val.1 / (d : ℤ))
                  ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ =
                ∑ w' ∈ Y_f.image (fun y : ModelState P J M₀_mem W_set => y.val.1),
                  ‖K_edge (det2 x.val.1 w' / (d : ℤ))
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
              (Finset.sum_image (f := fun w' : Vec2 =>
                ‖K_edge (det2 x.val.1 w' / (d : ℤ))
                  ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) hinj).symm
            rw [hrew]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
          · exact le_rfl
  · rw [ite_eq_right hgx]
    refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    unfold modelKernelBlock
    have hnot : ¬ (isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
        isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)) :=
      fun h => hgx h.1
    rw [ite_eq_right hnot, norm_zero]

/-- Product of `primeWeight` over any subset `Q i ⊆ P i` across a subset of windows `F` sums to `≤ 1`. -/
private lemma sum_primeWeight_pi_le_one {k : ℕ} {P Q : Fin k → Finset ℕ} {V_i : Fin k → ℝ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hQ_sub : ∀ i, Q i ⊆ P i) (F : Finset (Fin k)) :
    ∑ a_f ∈ Fintype.piFinset (fun i : F => Q i.1),
        ∏ i : F, primeWeight (V_i i.1) (a_f i) ≤ 1 := by
  rw [← Finset.prod_univ_sum]
  calc ∏ i : F, ∑ p ∈ Q i.1, primeWeight (V_i i.1) p
      ≤ ∏ _i : F, (1 : ℝ) := by
        refine Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg fun _ _ => primeWeight_nonneg' (hV_pos i.1).le _) fun i _ => ?_
        calc ∑ p ∈ Q i.1, primeWeight (V_i i.1) p
            ≤ ∑ p ∈ P i.1, primeWeight (V_i i.1) p :=
              Finset.sum_le_sum_of_subset_of_nonneg (hQ_sub i.1) fun _ _ _ =>
                primeWeight_nonneg' (hV_pos i.1).le _
          _ ≤ 1 := by
              rw [hVi_eq i.1]
              exact sum_primeWeight_le_one (fun p hp => (hP_prime i.1 p hp).one_le)
                (hVi_eq i.1 ▸ hV_pos i.1)
    _ = 1 := by simp

/-- Splitting bound on `∏ i, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a i)` separating
return windows `i ∈ I` (bounded by `max V_min⁻¹ 1`) from fresh-birth windows `i ∉ I`. -/
private lemma prod_windowStepWeight_le_split {k : ℕ} {V_i : Fin k → ℝ} {V_min : ℝ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (S I : Finset (Fin k)) (a : Fin k → ℕ) :
    (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a i)) ≤
      (max V_min⁻¹ 1) ^ k *
        ∏ i : (Finset.univ \ I : Finset (Fin k)), primeWeight (V_i i.1) (a i.1) := by
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have h1_le : (1 : ℝ) ≤ max V_min⁻¹ 1 := le_max_right _ _
  have hsplit : (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a i)) =
      (∏ i ∈ I, (V_i i)⁻¹) * ∏ i ∈ Finset.univ \ I, primeWeight (V_i i) (a i) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => by simp [windowStepWeight, hi]
    · refine Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
        simp [windowStepWeight, hni]
  rw [hsplit, Finset.prod_coe_sort (Finset.univ \ I) (fun i => primeWeight (V_i i) (a i))]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
  calc ∏ i ∈ I, (V_i i)⁻¹
      ≤ ∏ _i ∈ I, max V_min⁻¹ 1 :=
        Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (hV_pos i).le) fun i _ =>
          (inv_anti₀ hV_min (hV_lo i)).trans (le_max_left _ _)
    _ = (max V_min⁻¹ 1) ^ I.card := by simp [Finset.prod_const]
    _ ≤ (max V_min⁻¹ 1) ^ k :=
        pow_le_pow_right₀ h1_le (by simpa [Fintype.card_fin] using Finset.card_le_univ I)

/-- Exact product identity `tupleProd (c.erase b) * ∏ b = tupleProd c = ValidPartialReturn.activeProd c`. -/
private lemma tupleProd_erase_mul_eq {k : ℕ} (c : Fin k → Finset ℕ) {b_vec : Fin k → ℕ}
    (hb : ∀ i, b_vec i ∈ c i) :
    tupleProd (fun i => (c i).erase (b_vec i)) * (∏ i : Fin k, b_vec i) = tupleProd c := by
  unfold tupleProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [mul_comm]
  exact Finset.mul_prod_erase (c i) (fun p => p) (hb i)

/-- From `1 ≤ s * tauPlusR rTilde w ≤ 16` (for `s > 0`), deduce `tauPlusR > 0` and
`tauPlusR w' / tauPlusR w ∈ [1/16, 16]` for any `w, w' ∈ W_set`. -/
private lemma tau_ratio_of_W_s {W_set : Finset Vec2} {s rTilde : ℝ} (hs_pos : 0 < s)
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    {w w' : Vec2} (hw : w ∈ W_set) (hw' : w' ∈ W_set) :
    0 < tauPlusR rTilde w ∧
    (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde w ∧
    tauPlusR rTilde w' / tauPlusR rTilde w ≤ 16 := by
  have hw1 := (hW_s w hw).2
  have hw'1 := (hW_s w' hw').2
  have htw_pos : 0 < tauPlusR rTilde w := by nlinarith
  have hrat : tauPlusR rTilde w' / tauPlusR rTilde w =
      (s * tauPlusR rTilde w') / (s * tauPlusR rTilde w) := by
    field_simp [hs_pos.ne', htw_pos.ne']
  refine ⟨htw_pos, ?_, ?_⟩
  · rw [hrat, le_div_iff₀ (by linarith)]; linarith
  · rw [hrat, div_le_iff₀ (by linarith)]; linarith

/-- **Empty-Return `link-raw` Row Bound (`I = ∅`)**: `≤ 17` uniformly for all `S` and `x`. -/
private lemma link_raw_row_empty_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {Y D s rTilde : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hD : 0 < D) (hs_pos : 0 < s)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (S : Finset (Fin k)) (x : ModelState P J M₀_mem W_set) :
    ∑ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw S ∅ x y‖ ≤ 17 := by
  refine (modelKernelBlock_row_sum_le hV_pos hD hη_bdd htw_one S ∅ x).trans ?_
  split_ifs with hgx
  · have hx_p := modelState_props x
    have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    have hcard_b : (Fintype.piFinset x.val.2.1).card = shimProd J := by
      rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun i _ => (hx_p.2.1 i).2
    have hper_b : ∀ b_vec ∈ Fintype.piFinset x.val.2.1,
        (if D ≤ (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℝ) ∧
            (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℝ) < 2 * D then
          ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
            (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ (∅ : Finset (Fin k))) (a_vec i)) *
            ∑ w' ∈ W_set.filter (fun w' =>
                (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℤ) ∣ det2 x.val.1 w' ∧
                ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                             else a_vec i ∉ (x.val.2.2 i).image Prod.fst),
              ‖H_raw Y ψ₁ (det2 x.val.1 w' / (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
        else 0) ≤ 17 := by
      intro b_vec _
      split_ifs with hdr
      · set d := tupleProd (fun i => (x.val.2.1 i).erase (b_vec i))
        have hd_pos : 0 < d := by
          have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hdr.1
          exact_mod_cast this
        have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hper_a : ∀ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
            ∑ w' ∈ W_set.filter (fun w' =>
                (d : ℤ) ∣ det2 x.val.1 w' ∧
                ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                             else a_vec i ∉ (x.val.2.2 i).image Prod.fst),
              ‖H_raw Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤ 17 := by
          intro a_vec _
          set j₁ : ℤ := (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ))
          have hterm : ∀ w' ∈ W_set.filter (fun w' =>
                (d : ℤ) ∣ det2 x.val.1 w' ∧
                ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                             else a_vec i ∉ (x.val.2.2 i).image Prod.fst),
              ‖H_raw Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
                if det2 x.val.1 w' = j₁ then (1 : ℝ) else 0 := by
            intro w' hw'
            have hdvd := (Finset.mem_filter.mp hw').2.1
            have hiff : det2 x.val.1 w' / (d : ℤ) = ((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ) ↔
                det2 x.val.1 w' = j₁ := by
              have hmul : (d : ℤ) * (det2 x.val.1 w' / (d : ℤ)) = det2 x.val.1 w' := Int.mul_ediv_cancel' hdvd
              constructor
              · intro h; rw [← hmul, h]
              · intro h; rw [← hmul] at h; exact mul_left_cancel₀ hdZ_ne h
            have hle := H_raw_norm_le (Y := Y) hψ_bdd (det2 x.val.1 w' / (d : ℤ))
              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
            by_cases heq : det2 x.val.1 w' = j₁
            · rw [ite_eq_left heq]; exact hle.trans (by split_ifs <;> norm_num)
            · rw [ite_eq_right heq]; rwa [ite_eq_right (mt hiff.mp heq)] at hle
          have hsub : (W_set.filter (fun w' =>
                (d : ℤ) ∣ det2 x.val.1 w' ∧
                ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                             else a_vec i ∉ (x.val.2.2 i).image Prod.fst)).filter (fun w' => det2 x.val.1 w' = j₁) ⊆
              W_set.filter (fun w' => det2 x.val.1 w' = j₁ ∧
                (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde x.val.1 ∧
                tauPlusR rTilde w' / tauPlusR rTilde x.val.1 ≤ 16) := by
            intro w' hw'
            have h1 := Finset.mem_filter.mp hw'
            have hw'W := (Finset.mem_filter.mp h1.1).1
            have hrat := tau_ratio_of_W_s hs_pos hW_s hx_p.1 hw'W
            exact Finset.mem_filter.mpr ⟨hw'W, h1.2, hrat.2.1, hrat.2.2⟩
          calc ∑ w' ∈ _, ‖H_raw _ _ _ _ _‖
              ≤ ∑ w' ∈ _, if det2 x.val.1 w' = j₁ then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
            _ = (((W_set.filter _).filter (fun w' => det2 x.val.1 w' = j₁)).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ ((W_set.filter (fun w' => det2 x.val.1 w' = j₁ ∧
                  (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde x.val.1 ∧
                  tauPlusR rTilde w' / tauPlusR rTilde x.val.1 ≤ 16)).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
            _ ≤ 17 := by
                  exact_mod_cast card_targets_fixed_det2_le_17 (hW_s x.val.1 hx_p.1).1
                    (tau_ratio_of_W_s hs_pos hW_s hx_p.1 hx_p.1).1
        have hws_eq : ∀ a_vec : Fin k → ℕ,
            (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ (∅ : Finset (Fin k))) (a_vec i)) =
              ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := fun a_vec =>
          Finset.prod_congr rfl fun i _ => by simp [windowStepWeight]
        have hsum_pw : ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
            ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤ 1 := by
          rw [← Finset.prod_univ_sum]
          calc ∏ i : Fin k, ∑ p ∈ P i \ x.val.2.1 i, primeWeight (V_i i) p
              ≤ ∏ _i : Fin k, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => primeWeight_nonneg' (hV_pos i).le _)
                  fun i _ => (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
                    primeWeight_nonneg' (hV_pos i).le _).trans (by
                      rw [hVi_eq i]; exact sum_primeWeight_le_one (fun p hp => (hP_prime i p hp).one_le)
                        (hVi_eq i ▸ hV_pos i))
            _ = 1 := by simp
        calc ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i), _
            ≤ ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * 17 := by
              refine Finset.sum_le_sum fun a_vec ha => ?_
              rw [hws_eq a_vec]
              exact mul_le_mul_of_nonneg_left (hper_a a_vec ha)
                (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
          _ = (∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                ∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * 17 := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * 17 := mul_le_mul_of_nonneg_right hsum_pw (by norm_num)
          _ = 17 := one_mul _
      · norm_num
    calc (1 / (shimProd J : ℝ)) * ∑ b_vec ∈ Fintype.piFinset x.val.2.1, _
        ≤ (1 / (shimProd J : ℝ)) * ∑ _b_vec ∈ Fintype.piFinset x.val.2.1, (17 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_b) (by positivity)
      _ = 17 := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_b]
          field_simp [hshim_pos.ne']
  · norm_num

/-- Non-exceptional (`T_f ∉ badTfSet`) part of the `link-raw` row bound for `I.Nonempty`:
uses `ValidPartialReturn`, `PrimeLifetimeModel.link_raw_nonexceptional_card_le_one`, and
`PrimeLifetimeModel.link_raw_nonexceptional_row_sum_le` to prove `≤ (max V_min⁻¹ 1)^k * M₀_mem / shimProd J`. -/
private lemma link_raw_good_part_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min s rTilde : ℝ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hs_pos : 0 < s)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_exp : ∀ i, ∀ p ∈ P i, 16 < p ∧ Real.exp (lam i) < (p : ℝ))
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (I : Finset (Fin k)) (hI : I.Nonempty)
    (x : ModelState P J M₀_mem W_set) :
    let w := x.val.1
    let c := x.val.2.1
    let m := x.val.2.2
    let i_star := I.max' hI
    let r₀ := rhoRatio w (bezoutComp w) rTilde
    let F_set : Finset (Fin k) := Finset.univ \ I
    let A_good := (Fintype.piFinset (fun i : F_set => P i.1 \ c i.1)).filter fun a_F =>
      (∏ i : F_set, a_F i) ∉ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam i_star) r₀
    (1 / (shimProd J : ℝ)) *
      ∑ b_vec ∈ Fintype.piFinset c,
        ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
          ∑ a_F ∈ A_good,
            ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
            ((W_set.filter fun w' =>
              det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                           else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) ≤
      (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) / (shimProd J : ℝ)) := by
  intro w c m i_star r₀ F_set A_good
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hx_p := modelState_props x
  have hw_prim : IsPrimitive w := (hW_s w hx_p.1).1
  have hbez : det2 w (bezoutComp w) = 1 := det2_bezoutComp hw_prim
  have htw_pos : 0 < tauPlusR rTilde w := (tau_ratio_of_W_s hs_pos hW_s hx_p.1 hx_p.1).1
  set J_rem : Finset (Fin k) := I.erase i_star
  have hi_star_mem : i_star ∈ I := Finset.max'_mem I hI
  -- Index `Surv mem_star a_F` of surviving triples `(b_vec, a_I, w')` matching `mem_star ∈ m i_star` and `a_F ∈ A_good`.
  let FullSpace := (Fintype.piFinset c) ×ˢ
    (Fintype.piFinset (fun i : I => P i.1 \ c i.1) ×ˢ W_set)
  let Surv : (ℕ × Option ℕ) → ((i : F_set) → ℕ) →
      Finset ((Fin k → ℕ) × ((i : I) → ℕ) × Vec2) := fun mem_star a_F =>
    FullSpace.filter fun tr =>
      let b_vec := tr.1
      let a_I := tr.2.1
      let w' := tr.2.2
      (a_I ⟨i_star, hi_star_mem⟩, lineCode (a_I ⟨i_star, hi_star_mem⟩) w') = mem_star ∧
      det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
        (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
      ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                   else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst
  -- Key step: `(Surv mem_star a_F).card ≤ 1` for every `mem_star ∈ m i_star` and `a_F ∈ A_good`!
  have hSurv_card : ∀ mem_star ∈ m i_star, ∀ a_F ∈ A_good, (Surv mem_star a_F).card ≤ 1 := by
    intro mem_star hmem_star a_F ha_F
    rcases mem_star with ⟨p_star, ℓ_star⟩
    have ha_F_pi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha_F).1
    have ha_F_good := (Finset.mem_filter.mp ha_F).2
    have hp_star_mem_img : p_star ∈ (m i_star).image Prod.fst :=
      Finset.mem_image.mpr ⟨(p_star, ℓ_star), hmem_star, rfl⟩
    have hp_star_P : p_star ∈ P i_star := by
      have hlc := (hx_p.2.2.1 i_star).1 hmem_star
      unfold lineCodeSet at hlc
      obtain ⟨q, hqP, hq_img⟩ := Finset.mem_biUnion.mp hlc
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hq_img
      have hqp : q = p_star := congrArg Prod.fst heq
      exact hqp ▸ hqP
    have hp_star_not_c : p_star ∉ c i_star :=
      Finset.disjoint_left.mp (hx_p.2.2.2.1 i_star).symm hp_star_mem_img
    have hp_star_prime : p_star.Prime := hP_prime i_star p_star hp_star_P
    have hp_star_ndvd : ¬ p_star ∣ ValidPartialReturn.activeProd c := by
      intro hdvd
      unfold ValidPartialReturn.activeProd at hdvd
      obtain ⟨j, _, hjd⟩ := (hp_star_prime.prime.dvd_finsetProd_iff _).mp hdvd
      obtain ⟨q, hq, hqd⟩ := (hp_star_prime.prime.dvd_finsetProd_iff _).mp hjd
      have hqP : q ∈ P j := (hx_p.2.1 j).1 hq
      have hpq : p_star = q := (Nat.prime_dvd_prime_iff_eq hp_star_prime (hP_prime j q hqP)).mp hqd
      have hij : i_star = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj i_star j hne) hp_star_P (hpq ▸ hqP)
      subst hij; exact hp_star_not_c (hpq ▸ hq)
    set T_f : ℕ := ∏ i : F_set, a_F i
    have hTf_pos : 0 < T_f := Finset.prod_pos fun i _ =>
      (hP_prime i.1 (a_F i) (Finset.mem_sdiff.mp (ha_F_pi i)).1).pos
    have hTf_cop : Nat.Coprime T_f (ValidPartialReturn.activeProd c) := by
      have h1 : T_f = ∏ i ∈ F_set, (if h : i ∈ F_set then a_F ⟨i, h⟩ else 1) := by
        dsimp only [T_f]
        rw [← Finset.prod_coe_sort F_set (fun i => if h : i ∈ F_set then a_F ⟨i, h⟩ else 1)]
        exact Finset.prod_congr rfl fun i _ => by simp [i.2]
      rw [h1]
      exact (active_prod_coprime_return_prod hP_prime hP_disj (fun i => (hx_p.2.1 i).1) F_set
        (fun i hi => by
          rw [dite_eq_left hi]
          exact Finset.mem_sdiff.mp (ha_F_pi ⟨i, hi⟩))).symm
    let ℓ_proj : ProjLine p_star := lineCodeToProjLine hp_star_prime ℓ_star
    -- Helper building a `ValidPartialReturn` from any `tr ∈ Surv (p_star, ℓ_star) a_F`.
    let mkVPR : ∀ tr ∈ Surv (p_star, ℓ_star) a_F,
        ValidPartialReturn P c I hI w (bezoutComp w) r₀ p_star ℓ_proj T_f := fun tr htr =>
      have htr_f := Finset.mem_filter.mp htr
      have hb_pi : tr.1 ∈ Fintype.piFinset c := (Finset.mem_product.mp htr_f.1).1
      have ha_I_pi : tr.2.1 ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1) :=
        (Finset.mem_product.mp (Finset.mem_product.mp htr_f.1).2).1
      have hw'_W : tr.2.2 ∈ W_set := (Finset.mem_product.mp (Finset.mem_product.mp htr_f.1).2).2
      have hstar_eq := htr_f.2.1
      have hdet_eq := htr_f.2.2.1
      have hb_mem : ∀ i, tr.1 i ∈ c i := Fintype.mem_piFinset.mp hb_pi
      have ha_I_mem : ∀ i : I, tr.2.1 i ∈ P i.1 \ c i.1 := Fintype.mem_piFinset.mp ha_I_pi
      have hp_eq : tr.2.1 ⟨i_star, hi_star_mem⟩ = p_star := congrArg Prod.fst hstar_eq
      have hℓ_eq : lineCode p_star tr.2.2 = ℓ_star := hp_eq ▸ congrArg Prod.snd hstar_eq
      have hprod_d : tupleProd (fun i => (c i).erase (tr.1 i)) =
          ValidPartialReturn.activeProd c / (∏ i : Fin k, tr.1 i) := by
        have hmul := tupleProd_erase_mul_eq c hb_mem
        have hb_pos : 0 < ∏ i : Fin k, tr.1 i :=
          Finset.prod_pos fun i _ => (hP_prime i (tr.1 i) ((hx_p.2.1 i).1 (hb_mem i))).pos
        change tupleProd (fun i => (c i).erase (tr.1 i)) = tupleProd c / (∏ i : Fin k, tr.1 i)
        rw [← hmul, Nat.mul_div_cancel _ hb_pos]
      let q_i : Fin k → ℕ := fun i => if h : i ∈ J_rem then tr.2.1 ⟨i, (Finset.mem_erase.mp h).2⟩ else 0
      have hprod_a : ∏ i : Fin k, joinFinVec I tr.2.1 a_F i =
          p_star * (∏ i ∈ J_rem, q_i i) * T_f := by
        rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
        have hI_prod : ∏ i ∈ I, joinFinVec I tr.2.1 a_F i = p_star * ∏ i ∈ J_rem, q_i i := by
          rw [← Finset.mul_prod_erase I _ hi_star_mem]
          congr 1
          · rw [joinFinVec_mem I tr.2.1 a_F hi_star_mem, hp_eq]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
            rw [joinFinVec_mem I tr.2.1 a_F hiI]
            dsimp only [q_i]; rw [dite_eq_left hi]
        have hF_prod : ∏ i ∈ F_set, joinFinVec I tr.2.1 a_F i = T_f := by
          dsimp only [T_f]; rw [← Finset.prod_coe_sort]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact joinFinVec_notMem I tr.2.1 a_F (Finset.mem_sdiff.mp i.2).2
        rw [hI_prod, hF_prod]
      have hdet_vpr : det2 w tr.2.2 =
          (ValidPartialReturn.activeProd c : ℤ) -
            (p_star : ℤ) * (((ValidPartialReturn.activeProd c / (∏ i, tr.1 i)) *
              (∏ i ∈ J_rem, q_i i) * T_f : ℕ) : ℤ) := by
        rw [hdet_eq, hprod_d, hprod_a]
        have hcb : (ValidPartialReturn.activeProd c / (∏ i, tr.1 i)) * (∏ i, tr.1 i) =
            ValidPartialReturn.activeProd c := by
          rw [← hprod_d]; exact tupleProd_erase_mul_eq c hb_mem
        have hcbZ : ((ValidPartialReturn.activeProd c / (∏ i, tr.1 i) : ℕ) : ℤ) * ((∏ i, tr.1 i : ℕ) : ℤ) =
            (ValidPartialReturn.activeProd c : ℤ) := by exact_mod_cast hcb
        simp only [Nat.cast_mul]
        linear_combination hcbZ
      have hex_j0 := (det2_eq_iff_linear_comb hbez _).mp hdet_vpr
      let j₀ : ℤ := hex_j0.choose
      have hj₀ : tr.2.2 = _ := hex_j0.choose_spec
      have hrat := tau_ratio_of_W_s hs_pos hW_s hx_p.1 hw'_W
      have htau_rat : tauPlusR rTilde tr.2.2 / tauPlusR rTilde w =
          (j₀ : ℝ) + ((((ValidPartialReturn.activeProd c : ℤ) -
            (p_star : ℤ) * (((ValidPartialReturn.activeProd c / (∏ i, tr.1 i)) *
              (∏ i ∈ J_rem, q_i i) * T_f : ℕ) : ℤ))) : ℝ) * r₀ := by
        have hstep : tauPlusR rTilde tr.2.2 =
            (j₀ : ℝ) * tauPlusR rTilde w +
              ((((ValidPartialReturn.activeProd c : ℤ) -
                (p_star : ℤ) * (((ValidPartialReturn.activeProd c / (∏ i, tr.1 i)) *
                  (∏ i ∈ J_rem, q_i i) * T_f : ℕ) : ℤ))) : ℝ) * tauPlusR rTilde (bezoutComp w) := by
          rw [hj₀]; unfold tauPlusR; dsimp only [j₀]; push_cast; ring
        rw [hstep, add_div, mul_div_cancel_right₀ _ htw_pos.ne', mul_div_assoc]
        rfl
      { b_i := tr.1
        q_i := q_i
        j₀ := j₀
        w' := tr.2.2
        hb_mem := hb_mem
        hq_mem := fun i hi => by
          dsimp only [q_i]; rw [dite_eq_left hi]
          exact Finset.mem_sdiff.mp (ha_I_mem ⟨i, (Finset.mem_erase.mp hi).2⟩)
        hw'_eq := hj₀
        hline := by
          dsimp only [ℓ_proj]
          rw [← hℓ_eq]
          exact (lineCodeToProjLine_mem_iff hp_star_prime (hW_s _ hw'_W).1).mpr rfl
        harc_lo := by
          change (1 : ℝ) / 16 ≤ (j₀ : ℝ) + ((((ValidPartialReturn.activeProd c : ℤ) -
            (p_star : ℤ) * (((ValidPartialReturn.activeProd c / (∏ i, tr.1 i)) *
              (∏ i ∈ J_rem, q_i i) * T_f : ℕ) : ℤ))) : ℝ) * r₀
          rw [← htau_rat]; exact hrat.2.1
        harc_hi := by
          change (j₀ : ℝ) + ((((ValidPartialReturn.activeProd c : ℤ) -
            (p_star : ℤ) * (((ValidPartialReturn.activeProd c / (∏ i, tr.1 i)) *
              (∏ i ∈ J_rem, q_i i) * T_f : ℕ) : ℤ))) : ℝ) * r₀ ≤ 16
          rw [← htau_rat]; exact hrat.2.2 }
    -- Prove `Surv (p_star, ℓ_star) a_F` has card ≤ 1 by showing any two elements are equal!
    refine Finset.card_le_one.mpr fun tr₁ htr₁ tr₂ htr₂ => ?_
    let T₁ := mkVPR tr₁ htr₁
    let T₂ := mkVPR tr₂ htr₂
    have hTest2 : T₁.d * T₁.Z ≠ T₂.d * T₂.Z →
        100 * Real.exp (-lam i_star) ≤
          circDist ((((T₁.d * T₁.Z : ℕ) : ℤ) - ((T₂.d * T₂.Z : ℕ) : ℤ) : ℝ) * (T_f : ℝ) * r₀) := by
      intro hne
      have hTf_mem : T_f ∈ Tf_set_of P I := Finset.mem_image.mpr
        ⟨a_F, Fintype.mem_piFinset.mpr fun i => (Finset.mem_sdiff.mp (ha_F_pi i)).1, rfl⟩
      have hDZ_mem : ∀ (T : ValidPartialReturn P c I hI w (bezoutComp w) r₀ p_star ℓ_proj T_f),
          T.d * T.Z ∈ DZ_of P c I := by
        intro T
        have hd_mem : T.d ∈ D_set_of c := by
          refine Finset.mem_image.mpr ⟨T.b_i, Fintype.mem_piFinset.mpr T.hb_mem, ?_⟩
          have hmul := tupleProd_erase_mul_eq c T.hb_mem
          have hb_pos : 0 < ∏ i : Fin k, T.b_i i :=
            Finset.prod_pos fun i _ => (hP_prime i (T.b_i i) ((hx_p.2.1 i).1 (T.hb_mem i))).pos
          unfold ValidPartialReturn.d ValidPartialReturn.activeProd ValidPartialReturn.b
          change tupleProd (fun i => (c i).erase (T.b_i i)) = tupleProd c / (∏ i : Fin k, T.b_i i)
          rw [← hmul, Nat.mul_div_cancel _ hb_pos]
        unfold DZ_of
        rw [dite_eq_left hI]
        exact Finset.mem_image.mpr ⟨(T.d, fun i : I.erase i_star => T.q_i i.1),
          Finset.mem_product.mpr ⟨hd_mem, Fintype.mem_piFinset.mpr fun i => (T.hq_mem i.1 i.2).1⟩,
          by dsimp only [ValidPartialReturn.Z]; rw [Finset.prod_coe_sort]⟩
      by_contra hlt
      push Not at hlt
      exact ha_F_good (Finset.mem_filter.mpr ⟨hTf_mem, T₁.d * T₁.Z, hDZ_mem T₁, T₂.d * T₂.Z, hDZ_mem T₂, hne, hlt⟩)
    have huniq := partial_return_unique_transition hP_prime hP_disj (fun i => (hx_p.2.1 i).1)
      hbez I hI hp_star_P (hP_exp i_star p_star hp_star_P).1 (hP_exp i_star p_star hp_star_P).2
      hp_star_ndvd ℓ_proj hTf_pos hTf_cop T₁ T₂ hTest2
    have hb_eq : tr₁.1 = tr₂.1 := funext huniq.2.2.2.1
    have hw'_eq : tr₁.2.2 = tr₂.2.2 := huniq.2.2.2.2.2.2.2
    have haI_eq : tr₁.2.1 = tr₂.2.1 := by
      funext ⟨i, hi⟩
      by_cases his : i = i_star
      · subst his
        have h1 := congrArg Prod.fst (Finset.mem_filter.mp htr₁).2.1
        have h2 := congrArg Prod.fst (Finset.mem_filter.mp htr₂).2.1
        exact h1.trans h2.symm
      · have hiJ : i ∈ J_rem := Finset.mem_erase.mpr ⟨his, hi⟩
        have hq := huniq.2.2.2.2.2.1 i hiJ
        dsimp only [T₁, T₂, mkVPR] at hq
        simpa only [dite_eq_left hiJ] using hq
    exact Prod.ext hb_eq (Prod.ext haI_eq hw'_eq)
  -- Reorganize LHS as `∑ mem_star ∈ m i_star, ∑ a_F ∈ A_good, ∑ tr ∈ Surv mem_star a_F, ...`
  -- and apply `PrimeLifetimeModel.link_raw_nonexceptional_row_sum_le`!
  have hLHS_eq :
      (1 / (shimProd J : ℝ)) *
        ∑ b_vec ∈ Fintype.piFinset c,
          ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
            ∑ a_F ∈ A_good,
              ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
              ((W_set.filter fun w' =>
                det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                  (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                             else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) =
      ∑ mem_star ∈ m i_star, ∑ a_F ∈ A_good, ∑ _tr ∈ Surv mem_star a_F,
        (max V_min⁻¹ 1) ^ k * (∏ i : F_set, primeWeight (V_i i.1) (a_F i)) / (shimProd J : ℝ) := by
    have hRHS_rew :
        ∑ mem_star ∈ m i_star, ∑ a_F ∈ A_good, ∑ _tr ∈ Surv mem_star a_F,
          (max V_min⁻¹ 1) ^ k * (∏ i : F_set, primeWeight (V_i i.1) (a_F i)) / (shimProd J : ℝ) =
        (1 / (shimProd J : ℝ)) *
          ∑ a_F ∈ A_good,
            ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
            ((∑ mem_star ∈ m i_star, (Surv mem_star a_F).card : ℕ) : ℝ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a_F _ => ?_
      rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mem_star _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hRHS_rew]
    congr 1
    -- Swap `a_F` to the outside on LHS and match the cardinality sum!
    have hswap1 :
        ∑ b_vec ∈ Fintype.piFinset c,
          ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
            ∑ a_F ∈ A_good,
              ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
              ((W_set.filter fun w' =>
                det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                  (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                             else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) =
        ∑ a_F ∈ A_good,
          ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
          ∑ b_vec ∈ Fintype.piFinset c,
            ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
              ((W_set.filter fun w' =>
                det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                  (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                             else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) := by
      simp_rw [Finset.sum_comm (s := Fintype.piFinset (fun i : I => P i.1 \ c i.1))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a_F _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b_vec _ => (Finset.mul_sum _ _ _).symm
    rw [hswap1]
    refine Finset.sum_congr rfl fun a_F _ => ?_
    have hnat_eq :
        ∑ b_vec ∈ Fintype.piFinset c, ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
          (W_set.filter fun w' =>
            det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
              (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
            ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                         else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card =
        ∑ mem_star ∈ m i_star, (Surv mem_star a_F).card := by
      let S_all := FullSpace.filter fun tr =>
        det2 w tr.2.2 = (tupleProd (fun i => (c i).erase (tr.1 i)) : ℤ) *
          (((∏ i, tr.1 i : ℕ) : ℤ) - ((∏ i, joinFinVec I tr.2.1 a_F i : ℕ) : ℤ)) ∧
        ∀ i : Fin k, if i ∈ I then (joinFinVec I tr.2.1 a_F i, lineCode (joinFinVec I tr.2.1 a_F i) tr.2.2) ∈ m i
                     else joinFinVec I tr.2.1 a_F i ∉ (m i).image Prod.fst
      have hcard_LHS :
          ∑ b_vec ∈ Fintype.piFinset c, ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
            (W_set.filter fun w' =>
              det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                           else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card = S_all.card := by
        dsimp only [S_all, FullSpace]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun b_vec _ => ?_
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a_I _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hcard_RHS : ∑ mem_star ∈ m i_star, (Surv mem_star a_F).card = S_all.card := by
        rw [Finset.card_eq_sum_ones]
        rw [← Finset.sum_fiberwise_of_maps_to (s := S_all) (t := m i_star)
          (g := fun tr => (tr.2.1 ⟨i_star, hi_star_mem⟩, lineCode (tr.2.1 ⟨i_star, hi_star_mem⟩) tr.2.2))
          (fun tr htr => by
            have hall := (Finset.mem_filter.mp htr).2.2 i_star
            rw [ite_eq_left hi_star_mem, joinFinVec_mem I tr.2.1 a_F hi_star_mem] at hall
            exact hall)]
        refine Finset.sum_congr rfl fun mem_star _ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext tr
        simp only [Surv, S_all, Finset.mem_filter]
        tauto
      rw [hcard_LHS, hcard_RHS]
    have hcast_eq :
        (∑ b_vec ∈ Fintype.piFinset c, ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
          ((W_set.filter fun w' =>
            det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
              (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
            ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                         else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ)) =
        ((∑ mem_star ∈ m i_star, (Surv mem_star a_F).card : ℕ) : ℝ) := by
      rw [← hnat_eq, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => (Nat.cast_sum _ _).symm
    rw [hcast_eq]
  rw [hLHS_eq]
  have hw_sum_le : ∑ a_F ∈ A_good, ∏ i : F_set, primeWeight (V_i i.1) (a_F i) ≤ 1 := by
    calc ∑ a_F ∈ A_good, ∏ i : F_set, primeWeight (V_i i.1) (a_F i)
        ≤ ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1),
            ∏ i : F_set, primeWeight (V_i i.1) (a_F i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i.1).le _
      _ ≤ 1 := sum_primeWeight_pi_le_one hV_pos hVi_eq hP_prime (fun i => Finset.sdiff_subset) F_set
  have hres := link_raw_nonexceptional_row_sum_le (m i_star) M₀_mem (shimProd J)
    (hx_p.2.2.1 i_star).2.1 A_good (fun a_F => ∏ i : F_set, primeWeight (V_i i.1) (a_F i))
    (fun a_F _ => Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i.1).le _)
    hw_sum_le Surv hSurv_card
    (fun _ a_F _ => (max V_min⁻¹ 1) ^ k * (∏ i : F_set, primeWeight (V_i i.1) (a_F i)) / (shimProd J : ℝ))
    (by positivity) (fun _ _ _ _ _ _ => le_rfl)
  simpa [mul_div_assoc] using hres

/-- Exceptional (`T_f ∈ badTfSet`) part of the `link-raw` row bound for `I.Nonempty`:
uses Good-State Test 2 (`≤ exp (-lam₁ / 4)`), `primeWeight_prod_le_w_Tf`, and
`card_targets_fixed_det2_le_17` to prove `≤ 17 * (max V_min⁻¹ 1)^k * M₀_mem^k * exp (-lam₁ / 4)`. -/
private lemma link_raw_bad_part_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min Y s rTilde lam₁ : ℝ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hs_pos : 0 < s) (hlam_ge : ∀ i, lam₁ ≤ lam i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (I : Finset (Fin k)) (hI : I.Nonempty)
    (x : ModelState P J M₀_mem W_set)
    (hgx : isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)) :
    let w := x.val.1
    let c := x.val.2.1
    let m := x.val.2.2
    let i_star := I.max' hI
    let r₀ := rhoRatio w (bezoutComp w) rTilde
    let F_set : Finset (Fin k) := Finset.univ \ I
    let A_bad := (Fintype.piFinset (fun i : F_set => P i.1 \ c i.1)).filter fun a_F =>
      (∏ i : F_set, a_F i) ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam i_star) r₀
    (1 / (shimProd J : ℝ)) *
      ∑ b_vec ∈ Fintype.piFinset c,
        ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
          ∑ a_F ∈ A_bad,
            ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
            ((W_set.filter fun w' =>
              det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                           else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) ≤
      17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) := by
  intro w c m i_star r₀ F_set A_bad
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hx_p := modelState_props x
  have hw_prim : IsPrimitive w := (hW_s w hx_p.1).1
  have htw_pos : 0 < tauPlusR rTilde w := (tau_ratio_of_W_s hs_pos hW_s hx_p.1 hx_p.1).1
  have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
  have hcard_b : (Fintype.piFinset c).card = shimProd J := by
    rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun i _ => (hx_p.2.1 i).2
  -- Bound `∑ a_F ∈ A_bad, ∏ i : F_set, primeWeight ≤ exp (-lam₁ / 4)` using Test 2!
  have hAbad_sum : ∑ a_F ∈ A_bad, ∏ i : F_set, primeWeight (V_i i.1) (a_F i) ≤ Real.exp (-lam₁ / 4) := by
    have hinj_prod : Set.InjOn (fun a_F : (i : F_set) → ℕ => ∏ i : F_set, a_F i)
        (A_bad : Set ((i : F_set) → ℕ)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1
      have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1
      let g₁ : Fin k → ℕ := fun i => if h : i ∈ F_set then a₁ ⟨i, h⟩ else 0
      let g₂ : Fin k → ℕ := fun i => if h : i ∈ F_set then a₂ ⟨i, h⟩ else 0
      have hprod_eq : (∏ i ∈ F_set, g₁ i) = ∏ i ∈ F_set, g₂ i := by
        rw [← Finset.prod_coe_sort F_set g₁, ← Finset.prod_coe_sort F_set g₂]
        have he1 : (∏ i : F_set, g₁ i.1) = ∏ i : F_set, a₁ i :=
          Finset.prod_congr rfl fun i _ => dite_eq_left i.2
        have he2 : (∏ i : F_set, g₂ i.1) = ∏ i : F_set, a₂ i :=
          Finset.prod_congr rfl fun i _ => dite_eq_left i.2
        rw [he1, he2]; exact heq
      have huniq := window_prod_unique_factorization hP_prime hP_disj F_set
        (fun i hi => by dsimp only [g₁]; rw [dite_eq_left hi]; exact (Finset.mem_sdiff.mp (h1 ⟨i, hi⟩)).1)
        (fun i hi => by dsimp only [g₂]; rw [dite_eq_left hi]; exact (Finset.mem_sdiff.mp (h2 ⟨i, hi⟩)).1)
        hprod_eq
      funext ⟨i, hi⟩
      have := huniq i hi
      dsimp only [g₁, g₂] at this
      rwa [dite_eq_left hi, dite_eq_left hi] at this
    have hsub_bad : A_bad.image (fun a_F : (i : F_set) → ℕ => ∏ i : F_set, a_F i) ⊆
        badTfSet (Tf_set_of P I) (DZ_of P c I) (lam i_star) r₀ := by
      intro T_f hT
      obtain ⟨a_F, ha_F, rfl⟩ := Finset.mem_image.mp hT
      exact (Finset.mem_filter.mp ha_F).2
    have hpt : ∀ a_F ∈ A_bad,
        ∏ i : F_set, primeWeight (V_i i.1) (a_F i) ≤ w_Tf P V_i I (∏ i : F_set, a_F i) := by
      intro a_F ha_F
      have haP : a_F ∈ Fintype.piFinset (fun i : F_set => P i.1) :=
        Fintype.mem_piFinset.mpr fun i =>
          (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha_F).1 i)).1
      have hpr := primeWeight_prod_le_w_Tf hP_prime (fun i => hVi_eq i ▸ hV_pos i) I a_F haP
      have hVi_fun : (fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) = V_i := (funext hVi_eq).symm
      dsimp only at hpr
      rw [hVi_fun] at hpr
      simp_rw [← hVi_eq] at hpr
      exact hpr
    calc ∑ a_F ∈ A_bad, ∏ i : F_set, primeWeight (V_i i.1) (a_F i)
        ≤ ∑ a_F ∈ A_bad, w_Tf P V_i I (∏ i : F_set, a_F i) := Finset.sum_le_sum hpt
      _ = ∑ T_f ∈ A_bad.image (fun a_F : (i : F_set) → ℕ => ∏ i : F_set, a_F i), w_Tf P V_i I T_f :=
            (Finset.sum_image hinj_prod).symm
      _ ≤ ∑ T_f ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam i_star) r₀, w_Tf P V_i I T_f :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun T_f _ _ => w_Tf_nonneg hV_pos I T_f
      _ ≤ Real.exp (-lam i_star / 4) := hgx.2 I hI
      _ ≤ Real.exp (-lam₁ / 4) := Real.exp_le_exp.mpr (by linarith [hlam_ge i_star])
  -- Handle `M₀_mem = 0` vs `1 ≤ M₀_mem` cleanly for `∏_{i ∈ I} (m i).card ≤ M₀_mem ^ k`.
  by_cases hM0 : M₀_mem = 0
  · subst hM0
    have hzero : ∀ b_vec ∈ Fintype.piFinset c, ∀ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
        ∀ a_F ∈ A_bad,
          ((W_set.filter fun w' =>
            det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
              (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
            ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                         else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) = 0 := by
      intro b_vec _ a_I _ a_F _
      have hm0 : m i_star = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hx_p.2.2.1 i_star).2.1)
      have hemp : (W_set.filter fun w' =>
            det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
              (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
            ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                         else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w' _ hc
        have hmem := hc.2 i_star
        rw [ite_eq_left (Finset.max'_mem I hI), hm0] at hmem
        exact Finset.notMem_empty _ hmem
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    refine (le_of_eq ?_).trans (by positivity)
    rw [Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun aI haI =>
      Finset.sum_eq_zero fun aF haF => by rw [hzero b hb aI haI aF haF, mul_zero], mul_zero]
  · have hM1 : 1 ≤ M₀_mem := Nat.pos_of_ne_zero hM0
    let M_I := Fintype.piFinset fun i : I => (m i.1).image Prod.fst
    have hMI_card : (M_I.card : ℝ) ≤ (M₀_mem : ℝ) ^ k := by
      have hnat : M_I.card ≤ M₀_mem ^ k := by
        calc M_I.card = ∏ i : I, ((m i.1).image Prod.fst).card := Fintype.card_piFinset _
          _ ≤ ∏ _i : I, M₀_mem := Finset.prod_le_prod fun i _ =>
              Finset.card_image_le.trans (hx_p.2.2.1 i.1).2.1
          _ = M₀_mem ^ I.card := by simp [Finset.prod_const]
          _ ≤ M₀_mem ^ k := Nat.pow_le_pow_right hM1 (by simpa [Fintype.card_fin] using Finset.card_le_univ I)
      exact_mod_cast hnat
    have hper_b : ∀ b_vec ∈ Fintype.piFinset c,
        ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
          ∑ a_F ∈ A_bad,
            ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
            ((W_set.filter fun w' =>
              det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                           else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) ≤
          17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) := by
      intro b_vec _
      have hterm_aI : ∀ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
          ∑ a_F ∈ A_bad,
            ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
            ((W_set.filter fun w' =>
              det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                           else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) ≤
          if a_I ∈ M_I then 17 * (max V_min⁻¹ 1) ^ k * Real.exp (-lam₁ / 4) else 0 := by
        intro a_I _
        by_cases haM : a_I ∈ M_I
        · rw [ite_eq_left haM]
          calc ∑ a_F ∈ A_bad, _
              ≤ ∑ a_F ∈ A_bad, ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) * 17 := by
                refine Finset.sum_le_sum fun a_F _ => mul_le_mul_of_nonneg_left ?_
                  (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i.1).le _))
                set j₁ := (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                  (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ))
                have hsub :
                    (W_set.filter fun w' => det2 w w' = j₁ ∧
                      ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                                   else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst) ⊆
                    (W_set.filter fun w' => det2 w w' = j₁ ∧
                      (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde w ∧
                      tauPlusR rTilde w' / tauPlusR rTilde w ≤ 16) := by
                  intro w' hw'
                  have h1 := Finset.mem_filter.mp hw'
                  have hr := tau_ratio_of_W_s hs_pos hW_s hx_p.1 h1.1
                  exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, hr.2.1, hr.2.2⟩
                have hcard_le :
                    (W_set.filter fun w' => det2 w w' = j₁ ∧
                      ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                                   else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card ≤ 17 :=
                  (Finset.card_le_card hsub).trans (card_targets_fixed_det2_le_17 hw_prim htw_pos)
                exact_mod_cast hcard_le
            _ = 17 * (max V_min⁻¹ 1) ^ k * ∑ a_F ∈ A_bad, ∏ i : F_set, primeWeight (V_i i.1) (a_F i) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a_F _ => by ring
            _ ≤ 17 * (max V_min⁻¹ 1) ^ k * Real.exp (-lam₁ / 4) :=
                mul_le_mul_of_nonneg_left hAbad_sum (by positivity)
        · rw [ite_eq_right haM]
          refine le_of_eq (Finset.sum_eq_zero fun a_F _ => ?_)
          have hemp : W_set.filter (fun w' =>
              det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                           else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro w' _ hc
            apply haM
            refine Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ => ?_
            have hmem := hc.2 i
            rw [ite_eq_left hi, joinFinVec_mem I a_I a_F hi] at hmem
            exact Finset.mem_image.mpr ⟨(_, _), hmem, rfl⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      calc ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1), _
          ≤ ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
              if a_I ∈ M_I then 17 * (max V_min⁻¹ 1) ^ k * Real.exp (-lam₁ / 4) else 0 :=
            Finset.sum_le_sum hterm_aI
        _ ≤ ∑ _a_I ∈ M_I, (17 * (max V_min⁻¹ 1) ^ k * Real.exp (-lam₁ / 4)) := by
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp ha).2)
              fun _ _ _ => by positivity
        _ = (M_I.card : ℝ) * (17 * (max V_min⁻¹ 1) ^ k * Real.exp (-lam₁ / 4)) := by
            simp [Finset.sum_const]
        _ ≤ (M₀_mem : ℝ) ^ k * (17 * (max V_min⁻¹ 1) ^ k * Real.exp (-lam₁ / 4)) :=
            mul_le_mul_of_nonneg_right hMI_card (by positivity)
        _ = 17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) := by ring
    calc (1 / (shimProd J : ℝ)) * ∑ b_vec ∈ Fintype.piFinset c, _
        ≤ (1 / (shimProd J : ℝ)) * ∑ _b_vec ∈ Fintype.piFinset c,
            (17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_b) (by positivity)
      _ = 17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_b]
          field_simp [hshim_pos.ne']

/-- **Nonempty-Return `link-raw` Row Bound (`I.Nonempty`)**: combines `link_raw_good_part_le` and
`link_raw_bad_part_le`. -/
private lemma link_raw_row_I_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min Y D s rTilde lam₁ : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hD : 0 < D) (hs_pos : 0 < s) (hlam_ge : ∀ i, lam₁ ≤ lam i)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_exp : ∀ i, ∀ p ∈ P i, 16 < p ∧ Real.exp (lam i) < (p : ℝ))
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (S I : Finset (Fin k)) (hI : I.Nonempty) (x : ModelState P J M₀_mem W_set) :
    ∑ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw S I x y‖ ≤
      (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) / (shimProd J : ℝ)) +
        17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) := by
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  refine (modelKernelBlock_row_sum_le hV_pos hD hη_bdd htw_one S I x).trans ?_
  split_ifs with hgx
  · set w := x.val.1
    set c := x.val.2.1
    set m := x.val.2.2
    set i_star := I.max' hI
    set r₀ := rhoRatio w (bezoutComp w) rTilde
    set F_set : Finset (Fin k) := Finset.univ \ I
    have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    have hstep1 :
        (1 / (shimProd J : ℝ)) *
          ∑ b_vec ∈ Fintype.piFinset c,
            (if D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
                (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D then
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
                (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                ∑ w' ∈ W_set.filter (fun w' =>
                    (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) ∣ det2 w w' ∧
                    ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                                 else a_vec i ∉ (m i).image Prod.fst),
                  ‖H_raw Y ψ₁ (det2 w w' / (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ))
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
            else 0) ≤
        (1 / (shimProd J : ℝ)) *
          ∑ b_vec ∈ Fintype.piFinset c,
            ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
              ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1),
                ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
                ((W_set.filter fun w' =>
                  det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                    (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                  ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                               else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b_vec _ => ?_) (by positivity)
      split_ifs with hdr
      · set d := tupleProd (fun i => (c i).erase (b_vec i))
        have hd_pos : 0 < d := by
          have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hdr.1
          exact_mod_cast this
        have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        rw [sum_piFinset_split_I (fun i => P i \ c i) I]
        refine Finset.sum_le_sum fun a_I _ => Finset.sum_le_sum fun a_F _ => ?_
        set a_vec := joinFinVec I a_I a_F
        have hws_le : (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) ≤
            (max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i) := by
          have h1 := prod_windowStepWeight_le_split hV_min hV_lo S I a_vec
          refine h1.trans_eq ?_
          congr 1; refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [a_vec]; rw [joinFinVec_notMem I a_I a_F (Finset.mem_sdiff.mp i.2).2]
        have hW_le :
            ∑ w' ∈ W_set.filter (fun w' => (d : ℤ) ∣ det2 w w' ∧
                ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                             else a_vec i ∉ (m i).image Prod.fst),
              ‖H_raw Y ψ₁ (det2 w w' / (d : ℤ)) ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
            ((W_set.filter fun w' =>
              det2 w w' = (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ)) ∧
              ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                           else a_vec i ∉ (m i).image Prod.fst).card : ℝ) := by
          have hpt : ∀ w' ∈ W_set.filter (fun w' => (d : ℤ) ∣ det2 w w' ∧
                ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                             else a_vec i ∉ (m i).image Prod.fst),
              ‖H_raw Y ψ₁ (det2 w w' / (d : ℤ)) ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
                if det2 w w' = (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ))
                then (1 : ℝ) else 0 := by
            intro w' hw'
            have hdvd := (Finset.mem_filter.mp hw').2.1
            have hmul : (d : ℤ) * (det2 w w' / (d : ℤ)) = det2 w w' := Int.mul_ediv_cancel' hdvd
            have hiff : det2 w w' / (d : ℤ) = ((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ) ↔
                det2 w w' = (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ)) :=
              ⟨fun h => by rw [← hmul, h], fun h => mul_left_cancel₀ hdZ_ne (by rwa [hmul])⟩
            have hle := H_raw_norm_le (Y := Y) hψ_bdd (det2 w w' / (d : ℤ))
              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
            by_cases heq : det2 w w' = (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ))
            · rw [ite_eq_left heq]; exact hle.trans (by split_ifs <;> norm_num)
            · rw [ite_eq_right heq]; rwa [ite_eq_right (mt hiff.mp heq)] at hle
          calc ∑ w' ∈ _, ‖H_raw _ _ _ _ _‖
              ≤ ∑ w' ∈ _, if det2 w w' = (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ))
                  then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
            _ = (((W_set.filter _).filter (fun w' =>
                  det2 w w' = (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, a_vec i : ℕ) : ℤ)))).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ _ := by
                exact_mod_cast Finset.card_le_card fun w' hw' => by
                  have h1 := Finset.mem_filter.mp hw'
                  have h2 := Finset.mem_filter.mp h1.1
                  exact Finset.mem_filter.mpr ⟨h2.1, h1.2, h2.2.2⟩
        exact mul_le_mul hws_le hW_le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i.1).le _))
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i.1).le _))
            (Nat.cast_nonneg _)
    refine hstep1.trans ?_
    -- Split `Fintype.piFinset (fun i : F_set => P i.1 \ c i.1)` into `A_good` and `A_bad`.
    have hsplit_good_bad :
        (1 / (shimProd J : ℝ)) *
          ∑ b_vec ∈ Fintype.piFinset c,
            ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
              ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1),
                ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
                ((W_set.filter fun w' =>
                  det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                    (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                  ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                               else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ) =
        ((1 / (shimProd J : ℝ)) *
          ∑ b_vec ∈ Fintype.piFinset c,
            ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
              ∑ a_F ∈ (Fintype.piFinset (fun i : F_set => P i.1 \ c i.1)).filter (fun a_F =>
                  (∏ i : F_set, a_F i) ∉ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam i_star) r₀),
                ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
                ((W_set.filter fun w' =>
                  det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                    (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                  ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                               else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ)) +
        ((1 / (shimProd J : ℝ)) *
          ∑ b_vec ∈ Fintype.piFinset c,
            ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
              ∑ a_F ∈ (Fintype.piFinset (fun i : F_set => P i.1 \ c i.1)).filter (fun a_F =>
                  (∏ i : F_set, a_F i) ∈ badTfSet (Tf_set_of P I) (DZ_of P c I) (lam i_star) r₀),
                ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
                ((W_set.filter fun w' =>
                  det2 w w' = (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) *
                    (((∏ i, b_vec i : ℕ) : ℤ) - ((∏ i, joinFinVec I a_I a_F i : ℕ) : ℤ)) ∧
                  ∀ i : Fin k, if i ∈ I then (joinFinVec I a_I a_F i, lineCode (joinFinVec I a_I a_F i) w') ∈ m i
                               else joinFinVec I a_I a_F i ∉ (m i).image Prod.fst).card : ℝ)) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun b_vec _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a_I _ => ?_
      rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit_good_bad]
    exact add_le_add
      (link_raw_good_part_le hV_min hV_lo hVi_eq hs_pos hP_prime hP_disj hP_exp hW_s I hI x)
      (link_raw_bad_part_le hV_min hV_lo hVi_eq hs_pos hlam_ge hP_prime hP_disj hW_s I hI x hgx)
  · positivity

/-- **Complete Single-Step `link-raw` Operator Norm Bound (`S ∪ I ≠ ∅`)**:
combines `link_raw_row_empty_le`, `link_raw_row_I_le`, `modelKernelBlock_adjoint_col_le`, and
`PrimeLifetimeModel.link_raw_step_norm_le` for ANY unit-modulus birth-phase twist `tw`. -/
theorem link_raw_model_norm_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min V_max Y D s rTilde lam₁ : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i) (hV_hi : ∀ i, V_i i ≤ V_max)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hD : 0 < D) (hs_pos : 0 < s) (hlam_ge : ∀ i, lam₁ ≤ lam i)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_exp : ∀ i, ∀ p ∈ P i, 16 < p ∧ Real.exp (lam i) < (p : ℝ))
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (hsmall : (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) / (shimProd J : ℝ)) +
        17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤ 17) :
    let Blocks : Finset (Finset (Fin k) × Finset (Fin k)) :=
      Finset.univ.filter fun p => (p.1 ∪ p.2).Nonempty
    let E_link_raw : (ModelState P J M₀_mem W_set → ℂ) → (ModelState P J M₀_mem W_set → ℂ) :=
      fun f x => ∑ p ∈ Blocks,
        kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw p.1 p.2) f x
    let C_V : ℝ := (max V_max V_min⁻¹) ^ k
    let C_raw : ℝ := (4 ^ k : ℝ) * Real.sqrt (C_V * 17 * (17 * (max V_min⁻¹ 1) ^ k))
    WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
      E_link_raw
      (C_raw * Real.sqrt ((M₀_mem : ℝ) / (shimProd J : ℝ) +
        (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4))) := by
  intro Blocks E_link_raw C_V C_raw
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hCV_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
  have hmax_eq : max ((max V_min⁻¹ 1) ^ k) (17 * (max V_min⁻¹ 1) ^ k) =
      17 * (max V_min⁻¹ 1) ^ k := by
    have hnn : (0 : ℝ) ≤ (max V_min⁻¹ 1) ^ k := by positivity
    exact max_eq_right (by linarith)
  have hstep := link_raw_step_norm_le (modelMeasure_pos hV_pos)
    (M₀_mem := M₀_mem) (P_shim := shimProd J)
    (K := fun S I => modelKernelBlock (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set)
      V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw S I)
    (C_V := C_V) (C_0 := 17) (C_1 := (max V_min⁻¹ 1) ^ k) (C_2 := 17 * (max V_min⁻¹ 1) ^ k)
    (lam₁ := lam₁) hCV_nn (by norm_num) (by positivity) (by positivity)
    (fun S I hI x => link_raw_row_I_le hV_min hV_lo hVi_eq hD hs_pos hlam_ge hψ_bdd hη_bdd htw_one
      hP_prime hP_disj hP_exp hW_s S I hI x)
    (fun S x => link_raw_row_empty_le hV_pos hVi_eq hD hs_pos hψ_bdd hη_bdd htw_one hP_prime hW_s S x)
    (fun S I y => modelKernelBlock_adjoint_col_le hV_min hV_lo hV_hi η_Y (H_raw Y ψ₁)
      (fun t a b => by rw [H_raw_symm hψ_even]) tw htw_one S I y)
    hsmall
  simpa only [hmax_eq] using hstep

/-! #### `link-maj` Modular Projective-Line Pullback & Operator Norm Bound -/

/-- Pullback of a projective line `ℓ : ProjLine p` under an invertible mod-`p` `2 × 2` integer matrix
(`GL₂(ℤ/pℤ)`): nondegeneracy is preserved whenever `p` is prime and `(det : ZMod p) ≠ 0`. -/
private def ProjLine.pullbackGL2 {p : ℕ} (hp : p.Prime) (ℓ : ProjLine p)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ)
    (hdet : ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ZMod p) ≠ 0) : ProjLine p where
  a := ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)
  b := ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)
  nondeg := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hdetZ : (a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p) ≠ 0 := by
      simpa using hdet
    have ha0 : ℓ.a = 0 := by
      have hmul : ℓ.a * ((a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p)) = 0 := by
        calc ℓ.a * ((a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p))
            = (a₂₂ : ZMod p) * (ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)) -
              (a₂₁ : ZMod p) * (ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact (zmod_mul_eq_zero_of_prime hp hmul).resolve_right hdetZ
    have hb0 : ℓ.b = 0 := by
      have hmul : ℓ.b * ((a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p)) = 0 := by
        calc ℓ.b * ((a₁₁ : ZMod p) * (a₂₂ : ZMod p) - (a₁₂ : ZMod p) * (a₂₁ : ZMod p))
            = -(a₁₂ : ZMod p) * (ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)) +
              (a₁₁ : ZMod p) * (ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact (zmod_mul_eq_zero_of_prime hp hmul).resolve_right hdetZ
    exact ℓ.nondeg.elim (fun h => h ha0) (fun h => h hb0)

private lemma ProjLine.pullbackGL2_mem_iff {p : ℕ} (hp : p.Prime) (ℓ : ProjLine p)
    (a₁₁ a₁₂ a₂₁ a₂₂ : ℤ)
    (hdet : ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ZMod p) ≠ 0) (v : Vec2) :
    (ℓ.pullbackGL2 hp a₁₁ a₁₂ a₂₁ a₂₂ hdet).mem v ↔
      ℓ.mem (a₁₁ * v.1 + a₁₂ * v.2, a₂₁ * v.1 + a₂₂ * v.2) := by
  unfold ProjLine.mem ProjLine.pullbackGL2
  dsimp only
  push_cast
  have heq : (ℓ.a * (a₁₁ : ZMod p) + ℓ.b * (a₂₁ : ZMod p)) * (v.1 : ZMod p) +
      (ℓ.a * (a₁₂ : ZMod p) + ℓ.b * (a₂₂ : ZMod p)) * (v.2 : ZMod p) =
      ℓ.a * ((a₁₁ : ZMod p) * (v.1 : ZMod p) + (a₁₂ : ZMod p) * (v.2 : ZMod p)) +
      ℓ.b * ((a₂₁ : ZMod p) * (v.1 : ZMod p) + (a₂₂ : ZMod p) * (v.2 : ZMod p)) := by ring
  rw [heq]

/-- **Empty-Return `link-maj` Row Bound (`I = ∅`)**: `≤ 68 * (2 * C_psi + 1) * L_val ^ (3 * A₀)`. -/
private lemma link_maj_row_empty_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D s rTilde C_psi : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hs_pos : 0 < s) (hC_psi : 0 ≤ C_psi)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (S : Finset (Fin k)) (x : ModelState P J M₀_mem W_set) :
    ∑ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw S ∅ x y‖ ≤
      68 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
  have hY_pos : 0 < Y := by linarith
  refine (modelKernelBlock_row_sum_le hV_pos hD hη_bdd htw_one S ∅ x).trans ?_
  split_ifs with hgx
  · have hx_p := modelState_props x
    have hw_prim : IsPrimitive x.val.1 := (hW_s x.val.1 hx_p.1).1
    have htw_pos : 0 < tauPlusR rTilde x.val.1 := (tau_ratio_of_W_s hs_pos hW_s hx_p.1 hx_p.1).1
    have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    have hcard_b : (Fintype.piFinset x.val.2.1).card = shimProd J := by
      rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun i _ => (hx_p.2.1 i).2
    have hper_b : ∀ b_vec ∈ Fintype.piFinset x.val.2.1,
        (if D ≤ (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℝ) ∧
            (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℝ) < 2 * D then
          ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
            (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ (∅ : Finset (Fin k))) (a_vec i)) *
            ∑ w' ∈ W_set.filter (fun w' =>
                (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℤ) ∣ det2 x.val.1 w' ∧
                ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                             else a_vec i ∉ (x.val.2.2 i).image Prod.fst),
              ‖H_maj L_val A₀ Y ψ₁ (det2 x.val.1 w' / (tupleProd (fun i => (x.val.2.1 i).erase (b_vec i)) : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
        else 0) ≤ 68 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
      intro b_vec _
      split_ifs with hdr
      · set d := tupleProd (fun i => (x.val.2.1 i).erase (b_vec i))
        have hW_sum : ∀ (a_vec : Fin k → ℕ),
            ∑ w' ∈ W_set.filter (fun w' => (d : ℤ) ∣ det2 x.val.1 w' ∧
                ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                             else a_vec i ∉ (x.val.2.2 i).image Prod.fst),
              ‖H_maj L_val A₀ Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
              68 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
          intro a_vec
          set W_f := W_set.filter (fun w' => (d : ℤ) ∣ det2 x.val.1 w' ∧
            ∀ i : Fin k, if i ∈ (∅ : Finset (Fin k)) then (a_vec i, lineCode (a_vec i) w') ∈ x.val.2.2 i
                         else a_vec i ∉ (x.val.2.2 i).image Prod.fst)
          let S_supp := W_f.filter fun w' => |((det2 x.val.1 w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y
          have hpt : ∀ w' ∈ W_f,
              ‖H_maj L_val A₀ Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
                if |((det2 x.val.1 w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y
                then 4 * L_val ^ (3 * A₀) / Y else 0 := by
            intro w' _
            split_ifs with hle
            · exact H_maj_norm_le _ _ _ hL hA₀ hY_pos hsep hψ_bdd
            · have hgt : C_psi < |((det2 x.val.1 w' / (d : ℤ) : ℤ) : ℝ) / Y| := by
                rw [abs_div, abs_of_pos hY_pos, lt_div_iff₀ hY_pos]; linarith [not_le.mp hle]
              unfold H_maj; rw [hψ_supp _ hgt, Complex.ofReal_zero, zero_mul, norm_zero]
          let T_rng : Finset ℤ := Finset.Icc (-⌊C_psi * Y⌋) ⌊C_psi * Y⌋
          have hmaps : ∀ w' ∈ S_supp, det2 x.val.1 w' / (d : ℤ) ∈ T_rng := by
            intro w' hw'
            have hle := (Finset.mem_filter.mp hw').2
            rw [abs_le] at hle
            have hhi : det2 x.val.1 w' / (d : ℤ) ≤ ⌊C_psi * Y⌋ := Int.le_floor.mpr hle.2
            have hlo : -⌊C_psi * Y⌋ ≤ det2 x.val.1 w' / (d : ℤ) := by
              have : -(det2 x.val.1 w' / (d : ℤ)) ≤ ⌊C_psi * Y⌋ := Int.le_floor.mpr (by push_cast; linarith)
              omega
            exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
          have hcard_S : (S_supp.card : ℝ) ≤ 17 * ((2 * C_psi + 1) * Y) := by
            have hfib : S_supp.card = ∑ t ∈ T_rng, (S_supp.filter fun w' => det2 x.val.1 w' / (d : ℤ) = t).card := by
              rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
              refine Finset.sum_congr rfl fun t _ => by rw [Finset.card_eq_sum_ones]
            have hper_t : ∀ t ∈ T_rng, (S_supp.filter fun w' => det2 x.val.1 w' / (d : ℤ) = t).card ≤ 17 := by
              intro t _
              have hsub : S_supp.filter (fun w' => det2 x.val.1 w' / (d : ℤ) = t) ⊆
                  W_set.filter (fun w' => det2 x.val.1 w' = (d : ℤ) * t ∧
                    (1 : ℝ) / 16 ≤ tauPlusR rTilde w' / tauPlusR rTilde x.val.1 ∧
                    tauPlusR rTilde w' / tauPlusR rTilde x.val.1 ≤ 16) := by
                intro w' hw'
                have h1 := Finset.mem_filter.mp hw'
                have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1
                have hr := tau_ratio_of_W_s hs_pos hW_s hx_p.1 h2.1
                exact Finset.mem_filter.mpr ⟨h2.1, by rw [← h1.2, Int.mul_ediv_cancel' h2.2.1], hr.2.1, hr.2.2⟩
              exact (Finset.card_le_card hsub).trans (card_targets_fixed_det2_le_17 hw_prim htw_pos)
            have hT_card : (T_rng.card : ℝ) ≤ (2 * C_psi + 1) * Y := by
              dsimp only [T_rng]
              have hfl_nn : 0 ≤ ⌊C_psi * Y⌋ := Int.floor_nonneg.mpr (by positivity)
              have hfl_le : (⌊C_psi * Y⌋ : ℝ) ≤ C_psi * Y := Int.floor_le _
              rw [Int.card_Icc]
              have hcast2 : (((⌊C_psi * Y⌋ + 1 - -⌊C_psi * Y⌋).toNat : ℕ) : ℝ) = 2 * (⌊C_psi * Y⌋ : ℝ) + 1 := by
                have : ((⌊C_psi * Y⌋ + 1 - -⌊C_psi * Y⌋).toNat : ℤ) = 2 * ⌊C_psi * Y⌋ + 1 := by omega
                exact_mod_cast this
              rw [hcast2]; nlinarith
            have hnat : S_supp.card ≤ T_rng.card * 17 := by
              rw [hfib]
              calc ∑ t ∈ T_rng, (S_supp.filter fun w' => det2 x.val.1 w' / (d : ℤ) = t).card
                  ≤ ∑ _t ∈ T_rng, 17 := Finset.sum_le_sum hper_t
                _ = T_rng.card * 17 := by simp [Finset.sum_const]
            calc (S_supp.card : ℝ) ≤ (T_rng.card : ℝ) * 17 := by exact_mod_cast hnat
              _ ≤ ((2 * C_psi + 1) * Y) * 17 := mul_le_mul_of_nonneg_right hT_card (by norm_num)
              _ = 17 * ((2 * C_psi + 1) * Y) := by ring
          calc ∑ w' ∈ W_f, ‖H_maj _ _ _ _ _ _ _‖
              ≤ ∑ w' ∈ W_f, if |((det2 x.val.1 w' / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y
                  then 4 * L_val ^ (3 * A₀) / Y else 0 := Finset.sum_le_sum hpt
            _ = (S_supp.card : ℝ) * (4 * L_val ^ (3 * A₀) / Y) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (17 * ((2 * C_psi + 1) * Y)) * (4 * L_val ^ (3 * A₀) / Y) :=
                  mul_le_mul_of_nonneg_right hcard_S (by positivity)
            _ = 68 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by field_simp [hY_pos.ne']; ring
        have hws_eq : ∀ a_vec : Fin k → ℕ,
            (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ (∅ : Finset (Fin k))) (a_vec i)) =
              ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := fun a_vec =>
          Finset.prod_congr rfl fun i _ => by simp [windowStepWeight]
        have hsum_pw : ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
            ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤ 1 := by
          rw [← Finset.prod_univ_sum]
          calc ∏ i : Fin k, ∑ p ∈ P i \ x.val.2.1 i, primeWeight (V_i i) p
              ≤ ∏ _i : Fin k, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => primeWeight_nonneg' (hV_pos i).le _)
                  fun i _ => (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
                    primeWeight_nonneg' (hV_pos i).le _).trans (by
                      rw [hVi_eq i]; exact sum_primeWeight_le_one (fun p hp => (hP_prime i p hp).one_le)
                        (hVi_eq i ▸ hV_pos i))
            _ = 1 := by simp
        calc ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i), _
            ≤ ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * (68 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) := by
              refine Finset.sum_le_sum fun a_vec _ => ?_
              rw [hws_eq a_vec]
              exact mul_le_mul_of_nonneg_left (hW_sum a_vec)
                (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
          _ = (∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                ∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * (68 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (68 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) :=
              mul_le_mul_of_nonneg_right hsum_pw (by positivity)
          _ = 68 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := one_mul _
      · positivity
    calc (1 / (shimProd J : ℝ)) * ∑ b_vec ∈ Fintype.piFinset x.val.2.1, _
        ≤ (1 / (shimProd J : ℝ)) * ∑ _b_vec ∈ Fintype.piFinset x.val.2.1,
            (68 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_b) (by positivity)
      _ = 68 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_b]
          field_simp [hshim_pos.ne']
  · positivity

/-- **Nonempty-Return `link-maj` Row Bound (`I.Nonempty`)**:
uses Test 1 (`unlink_lattice_box_bounds` with `C₁ = C_psi`, `C₂ = 16`), `ProjLine.pullbackGL2`
(with `det = -d ≢ 0 mod p₀`), and `PrimeLifetimeModel.link_maj_box_mul_H_maj_le`! -/
private lemma link_maj_row_I_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min L_val A₀ Y D s rTilde C_psi p_min : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 16 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hs_pos : 0 < s) (hC_psi : 0 ≤ C_psi)
    (hp_min_pos : 0 < p_min) (hP_min : ∀ i, ∀ p ∈ P i, p_min ≤ (p : ℝ))
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16)
    (S I : Finset (Fin k)) (hI : I.Nonempty) (x : ModelState P J M₀_mem W_set) :
    let C'_maj : ℝ := max 2 (2 * (C_psi + 16))
    let C_box_maj : ℝ := 4 * C'_maj ^ 2
    ∑ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw S I x y‖ ≤
      (128 * C_box_maj * (max V_min⁻¹ 1) ^ k) * (M₀_mem : ℝ) ^ k * L_val ^ (3 * A₀) *
        (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by
  intro C'_maj C_box_maj
  have hY_pos : 0 < Y := by linarith
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hC'_ge2 : 2 ≤ C'_maj := le_max_left _ _
  have hCbox_ge1 : 1 ≤ C_box_maj := by dsimp only [C_box_maj]; nlinarith
  refine (modelKernelBlock_row_sum_le hV_pos hD hη_bdd htw_one S I x).trans ?_
  split_ifs with hgx
  · set w := x.val.1
    set c := x.val.2.1
    set m := x.val.2.2
    have hx_p := modelState_props x
    have hw_prim : IsPrimitive w := (hW_s w hx_p.1).1
    set w_hat := bezoutComp w
    have hbez : det2 w w_hat = 1 := det2_bezoutComp hw_prim
    have htw_pos : 0 < tauPlusR rTilde w := (tau_ratio_of_W_s hs_pos hW_s hx_p.1 hx_p.1).1
    set r₀ := rhoRatio w w_hat rTilde
    set i₀ := I.max' hI
    have hi₀_mem : i₀ ∈ I := Finset.max'_mem I hI
    by_cases hM0 : M₀_mem = 0
    · subst hM0
      have hm0 : m i₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hx_p.2.2.1 i₀).2.1)
      refine (le_of_eq ?_).trans (by positivity)
      rw [Finset.sum_eq_zero fun b_vec _ => by
        dsimp only
        split_ifs
        · refine Finset.sum_eq_zero fun a_vec _ => ?_
          have hemp : W_set.filter (fun w' =>
              (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) ∣ det2 w w' ∧
              ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                           else a_vec i ∉ (m i).image Prod.fst) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro w' _ hc
            have hmem := hc.2 i₀
            rw [ite_eq_left hi₀_mem, hm0] at hmem
            exact Finset.notMem_empty _ hmem
          rw [hemp, Finset.sum_empty, mul_zero]
        · rfl, mul_zero]
    · have hM1 : 1 ≤ M₀_mem := Nat.pos_of_ne_zero hM0
      have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
      have hcard_b : (Fintype.piFinset c).card = shimProd J := by
        rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun i _ => (hx_p.2.1 i).2
      let M_I := Fintype.piFinset fun i : I => (m i.1).image Prod.fst
      have hMI_card : (M_I.card : ℝ) ≤ (M₀_mem : ℝ) ^ k := by
        have hnat : M_I.card ≤ M₀_mem ^ k := by
          calc M_I.card = ∏ i : I, ((m i.1).image Prod.fst).card := Fintype.card_piFinset _
            _ ≤ ∏ _i : I, M₀_mem := Finset.prod_le_prod fun i _ =>
                Finset.card_image_le.trans (hx_p.2.2.1 i.1).2.1
            _ = M₀_mem ^ I.card := by simp [Finset.prod_const]
            _ ≤ M₀_mem ^ k := Nat.pow_le_pow_right hM1 (by simpa [Fintype.card_fin] using Finset.card_le_univ I)
        exact_mod_cast hnat
      -- For each `b_vec ∈ Fintype.piFinset c` and `a_vec` with `a_vec i₀ ∈ (m i₀).image Prod.fst`,
      -- bound the inner `w'` sum by `128 * C_box_maj * L^(3 A₀) * (p_min⁻¹ + Y^(-1/10))`!
      have hper_b : ∀ b_vec ∈ Fintype.piFinset c,
          (if D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
              (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D then
            ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
              (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
              ∑ w' ∈ W_set.filter (fun w' =>
                  (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) ∣ det2 w w' ∧
                  ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                               else a_vec i ∉ (m i).image Prod.fst),
                ‖H_maj L_val A₀ Y ψ₁ (det2 w w' / (tupleProd (fun i => (c i).erase (b_vec i)) : ℤ))
                  ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
          else 0) ≤
            (128 * C_box_maj * (max V_min⁻¹ 1) ^ k) * (M₀_mem : ℝ) ^ k * L_val ^ (3 * A₀) *
              (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by
        intro b_vec hb_pi
        split_ifs with hdr
        · set d_tuple := fun i => (c i).erase (b_vec i)
          set d := tupleProd d_tuple
          have hb_mem : ∀ i, b_vec i ∈ c i := Fintype.mem_piFinset.mp hb_pi
          have hd_ge1 : 1 ≤ d := by
            dsimp only [d]; unfold tupleProd
            exact Finset.prod_pos fun i _ => Finset.prod_pos fun p hp =>
              (hP_prime i p ((hx_p.2.1 i).1 (Finset.mem_of_mem_erase hp))).pos
          have hdR_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
          have hd_in_D : d ∈ D_set_of c := Finset.mem_image.mpr ⟨b_vec, hb_pi, rfl⟩
          have htest1 : GoodStateTest1 Y (d : ℝ) r₀ := hgx.1 d hd_in_D
          obtain ⟨u₁₁, u₁₂, u₂₁, u₂₂, A', B', hdetU, _, _, _, _, _, _, _, _, hAB, hA_le, hB_le, hmap⟩ :=
            unlink_lattice_box_bounds hY hdR_ge1 hC_psi (by norm_num : (0 : ℝ) ≤ 16) htest1
          let R_box : Finset Vec2 := Finset.Icc (-(A' : ℤ)) (A' : ℤ) ×ˢ Finset.Icc (-(B' : ℤ)) (B' : ℤ)
          let lCoord : Vec2 → ℤ := fun w' => det2 w w' / (d : ℤ)
          let h0Coord : Vec2 → ℤ := fun w' => det2 w' w_hat
          let phi : Vec2 → Vec2 := fun w' =>
            (u₂₂ * lCoord w' - u₂₁ * h0Coord w', -u₁₂ * lCoord w' + u₁₁ * h0Coord w')
          -- Linear map `ψ_mat` from `R_box` back to `Vec2` (`ψ_mat (phi w') = w'`).
          let m₁₁ : ℤ := (d : ℤ) * w_hat.1 * u₁₁ + w.1 * u₁₂
          let m₁₂ : ℤ := (d : ℤ) * w_hat.1 * u₂₁ + w.1 * u₂₂
          let m₂₁ : ℤ := (d : ℤ) * w_hat.2 * u₁₁ + w.2 * u₁₂
          let m₂₂ : ℤ := (d : ℤ) * w_hat.2 * u₂₁ + w.2 * u₂₂
          have hdetM : m₁₁ * m₂₂ - m₁₂ * m₂₁ = -(d : ℤ) := by
            dsimp only [m₁₁, m₁₂, m₂₁, m₂₂]
            unfold det2 at hbez
            linear_combination -(d : ℤ) * (u₁₁ * u₂₂ - u₁₂ * u₂₁) * hbez - (d : ℤ) * hdetU
          have hψ_phi : ∀ w' : Vec2, (d : ℤ) ∣ det2 w w' →
              (m₁₁ * (phi w').1 + m₁₂ * (phi w').2, m₂₁ * (phi w').1 + m₂₂ * (phi w').2) = w' := by
            intro w' hdvd
            have hdl : (d : ℤ) * lCoord w' = det2 w w' := Int.mul_ediv_cancel' hdvd
            have hl_rec : u₁₁ * (phi w').1 + u₂₁ * (phi w').2 = lCoord w' := by
              dsimp only [phi]; linear_combination lCoord w' * hdetU
            have hh_rec : u₁₂ * (phi w').1 + u₂₂ * (phi w').2 = h0Coord w' := by
              dsimp only [phi]; linear_combination h0Coord w' * hdetU
            have hdecomp : w' = ((d : ℤ) * lCoord w' * w_hat.1 + h0Coord w' * w.1,
                (d : ℤ) * lCoord w' * w_hat.2 + h0Coord w' * w.2) := by
              rw [hdl]; unfold h0Coord det2 at hbez ⊢
              ext <;> [linear_combination -w'.1 * hbez; linear_combination -w'.2 * hbez]
            ext
            · dsimp only [m₁₁, m₁₂]
              calc ((d : ℤ) * w_hat.1 * u₁₁ + w.1 * u₁₂) * (phi w').1 +
                    ((d : ℤ) * w_hat.1 * u₂₁ + w.1 * u₂₂) * (phi w').2
                  = (d : ℤ) * w_hat.1 * (u₁₁ * (phi w').1 + u₂₁ * (phi w').2) +
                    w.1 * (u₁₂ * (phi w').1 + u₂₂ * (phi w').2) := by ring
                _ = (d : ℤ) * lCoord w' * w_hat.1 + h0Coord w' * w.1 := by rw [hl_rec, hh_rec]; ring
                _ = w'.1 := (congrArg Prod.fst hdecomp).symm
            · dsimp only [m₂₁, m₂₂]
              calc ((d : ℤ) * w_hat.2 * u₁₁ + w.2 * u₁₂) * (phi w').1 +
                    ((d : ℤ) * w_hat.2 * u₂₁ + w.2 * u₂₂) * (phi w').2
                  = (d : ℤ) * w_hat.2 * (u₁₁ * (phi w').1 + u₂₁ * (phi w').2) +
                    w.2 * (u₁₂ * (phi w').1 + u₂₂ * (phi w').2) := by ring
                _ = (d : ℤ) * lCoord w' * w_hat.2 + h0Coord w' * w.2 := by rw [hl_rec, hh_rec]; ring
                _ = w'.2 := (congrArg Prod.snd hdecomp).symm
          have hW_bound : ∀ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
              ∑ w' ∈ W_set.filter (fun w' => (d : ℤ) ∣ det2 w w' ∧
                  ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                               else a_vec i ∉ (m i).image Prod.fst),
                ‖H_maj L_val A₀ Y ψ₁ (det2 w w' / (d : ℤ))
                  ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ ≤
                if (∀ i : I, a_vec i.1 ∈ (m i.1).image Prod.fst) then
                  128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))
                else 0 := by
            intro a_vec ha_pi
            by_cases ha_mem_m : ∀ i : I, a_vec i.1 ∈ (m i.1).image Prod.fst
            · rw [ite_eq_left ha_mem_m]
              set p₀ := a_vec i₀
              have hp₀_sdiff := Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha_pi i₀)
              have hp₀_P : p₀ ∈ P i₀ := hp₀_sdiff.1
              have hp₀_not_c : p₀ ∉ c i₀ := hp₀_sdiff.2
              have hp₀_prime : p₀.Prime := hP_prime i₀ p₀ hp₀_P
              obtain ⟨⟨q₀, ℓ₀⟩, hq₀_mem, hq₀_eq⟩ := Finset.mem_image.mp (ha_mem_m ⟨i₀, hi₀_mem⟩)
              dsimp only at hq₀_eq; subst hq₀_eq
              -- `p₀ ∤ d`, so `(det M : ZMod p₀) = -(d : ZMod p₀) ≠ 0`!
              have hdet_ne : ((m₁₁ * m₂₂ - m₁₂ * m₂₁ : ℤ) : ZMod p₀) ≠ 0 := by
                rw [hdetM]
                intro h0
                have hp₀_dvd_d : (p₀ : ℤ) ∣ (d : ℤ) :=
                  dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-(d : ℤ)) p₀).mp h0)
                have hp₀_dvd_N : p₀ ∣ d := Int.ofNat_dvd.mp hp₀_dvd_d
                dsimp only [d] at hp₀_dvd_N; unfold tupleProd at hp₀_dvd_N
                obtain ⟨j, _, hjd⟩ := (hp₀_prime.prime.dvd_finsetProd_iff _).mp hp₀_dvd_N
                obtain ⟨q, hq, hqd⟩ := (hp₀_prime.prime.dvd_finsetProd_iff _).mp hjd
                have hq_c : q ∈ c j := Finset.mem_of_mem_erase hq
                have hq_P : q ∈ P j := (hx_p.2.1 j).1 hq_c
                have hpq : p₀ = q := (Nat.prime_dvd_prime_iff_eq hp₀_prime (hP_prime j q hq_P)).mp hqd
                have hij : i₀ = j := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hP_disj i₀ j hne) hp₀_P (hpq ▸ hq_P)
                subst hij; exact hp₀_not_c (hpq ▸ hq_c)
              let ℓ_pull : ProjLine p₀ := (lineCodeToProjLine hp₀_prime ℓ₀).pullbackGL2 hp₀_prime m₁₁ m₁₂ m₂₁ m₂₂ hdet_ne
              -- Restrict `W_f` to `|lCoord w'| ≤ C_psi * Y` (outside which `H_maj = 0`).
              set W_f := W_set.filter (fun w' => (d : ℤ) ∣ det2 w w' ∧
                ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                             else a_vec i ∉ (m i).image Prod.fst)
              let W_supp := W_f.filter fun w' => |(lCoord w' : ℝ)| ≤ C_psi * Y
              have hdrop_zero : ∑ w' ∈ W_f, ‖H_maj L_val A₀ Y ψ₁ (det2 w w' / (d : ℤ))
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ =
                  ∑ w' ∈ W_supp, ‖H_maj L_val A₀ Y ψ₁ (lCoord w')
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun w' hw' hnot => ?_
                have hgt : C_psi < |(lCoord w' : ℝ) / Y| := by
                  have : C_psi * Y < |(lCoord w' : ℝ)| := not_le.mp fun hle => hnot (Finset.mem_filter.mpr ⟨hw', hle⟩)
                  rw [abs_div, abs_of_pos hY_pos, lt_div_iff₀ hY_pos]; exact this
                unfold H_maj; rw [hψ_supp _ hgt, Complex.ofReal_zero, zero_mul, norm_zero]
              rw [hdrop_zero]
              -- `phi` maps `W_supp` injectively into `R_box.filter (fun v => ℓ_pull.mem v)`!
              have hphi_inj : Set.InjOn phi (W_supp : Set Vec2) := by
                intro w₁ hw₁ w₂ hw₂ heq
                have hd1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).1).2.1
                have hd2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).1).2.1
                rw [← hψ_phi w₁ hd1, ← hψ_phi w₂ hd2, heq]
              have hphi_sub : W_supp.image phi ⊆ R_box.filter (fun v => ℓ_pull.mem v) := by
                intro v hv
                obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
                have hw'1 := Finset.mem_filter.mp hw'
                have hw'2 := Finset.mem_filter.mp hw'1.1
                have hl_bd : |(lCoord w' : ℝ) / Y| ≤ C_psi := by
                  rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]; exact hw'1.2
                have hh0_bd : |(h0Coord w' : ℝ) + (lCoord w' : ℝ) * (d : ℝ) * r₀| ≤ 16 := by
                  have hrat := tau_ratio_of_W_s hs_pos hW_s hx_p.1 hw'2.1
                  have htau_eq : (h0Coord w' : ℝ) + (lCoord w' : ℝ) * (d : ℝ) * r₀ =
                      tauPlusR rTilde w' / tauPlusR rTilde w := by
                    have hdl : (d : ℤ) * lCoord w' = det2 w w' := Int.mul_ediv_cancel' hw'2.2.1
                    have hdec : w' = ((d : ℤ) * lCoord w' * w_hat.1 + h0Coord w' * w.1,
                        (d : ℤ) * lCoord w' * w_hat.2 + h0Coord w' * w.2) := by
                      rw [hdl]; unfold h0Coord det2 at hbez ⊢
                      ext <;> [linear_combination -w'.1 * hbez; linear_combination -w'.2 * hbez]
                    dsimp only [r₀]; unfold rhoRatio
                    rw [eq_div_iff htw_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ htw_pos.ne']
                    conv_rhs => rw [hdec]
                    unfold tauPlusR; dsimp only; push_cast; ring
                  rw [htau_eq, abs_of_nonneg (by linarith [hrat.2.1])]
                  exact hrat.2.2
                have hmem_box := hmap (lCoord w') (h0Coord w') hl_bd hh0_bd
                have hmem_line : ℓ_pull.mem (phi w') := by
                  have hm_i₀ := hw'2.2.2 i₀
                  rw [ite_eq_left hi₀_mem] at hm_i₀
                  have hℓ_eq : ℓ₀ = lineCode p₀ w' :=
                    (hx_p.2.2.1 i₀).2.2 (p₀, ℓ₀) hq₀_mem (p₀, lineCode p₀ w') hm_i₀ rfl
                  dsimp only [ℓ_pull]
                  rw [ProjLine.pullbackGL2_mem_iff, hψ_phi w' hw'2.2.1, hℓ_eq,
                    lineCodeToProjLine_mem_iff hp₀_prime (hW_s w' hw'2.1).1]
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem_box.2.1, hmem_box.2.2⟩, hmem_line⟩
              -- Rewrite `lCoord w' = u₁₁ * (phi w').1 + u₂₁ * (phi w').2` and apply `link_maj_box_mul_H_maj_le`!
              let t_fn : Vec2 → ℤ := fun v => u₁₁ * v.1 + u₂₁ * v.2
              have ht_eq : ∀ w' ∈ W_supp, lCoord w' = t_fn (phi w') := fun w' _ => by
                dsimp only [t_fn, phi]; linear_combination -lCoord w' * hdetU
              have hrew_img : ∑ w' ∈ W_supp, ‖H_maj L_val A₀ Y ψ₁ (lCoord w')
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ =
                  ∑ v ∈ W_supp.image phi, ‖H_maj L_val A₀ Y ψ₁ (t_fn v)
                    ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
                rw [Finset.sum_congr rfl fun w' hw' => by rw [ht_eq w' hw']]
                exact (Finset.sum_image (f := fun v : Vec2 => ‖H_maj L_val A₀ Y ψ₁ (t_fn v)
                  ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) hphi_inj).symm
              rw [hrew_img]
              exact (Finset.sum_le_sum_of_subset_of_nonneg hphi_sub fun _ _ _ => norm_nonneg _).trans
                (link_maj_box_mul_H_maj_le hp₀_prime ℓ_pull hL hA₀ hY hsep hCbox_ge1 hAB hA_le hB_le
                  hp_min_pos (hP_min i₀ p₀ hp₀_P) hψ_bdd t_fn _ _)
            · rw [ite_eq_right ha_mem_m]
              have hemp : W_set.filter (fun w' => (d : ℤ) ∣ det2 w w' ∧
                  ∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                               else a_vec i ∉ (m i).image Prod.fst) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro w' _ hc
                apply ha_mem_m
                intro ⟨i, hi⟩
                have hm_i := hc.2 i
                rw [ite_eq_left hi] at hm_i
                exact Finset.mem_image.mpr ⟨(_, _), hm_i, rfl⟩
              rw [hemp, Finset.sum_empty]
          -- Sum over `a_vec` by splitting into `a_I` and `a_F`!
          set F_set : Finset (Fin k) := Finset.univ \ I
          rw [sum_piFinset_split_I (fun i => P i \ c i) I]
          calc ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
                ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1), _
              ≤ ∑ a_I ∈ Fintype.piFinset (fun i : I => P i.1 \ c i.1),
                  if a_I ∈ M_I then
                    ((max V_min⁻¹ 1) ^ k * (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))))
                  else 0 := by
                refine Finset.sum_le_sum fun a_I ha_I => ?_
                by_cases haM : a_I ∈ M_I
                · rw [ite_eq_left haM]
                  have hsum_F := sum_primeWeight_pi_le_one (Q := fun i => P i \ c i) hV_pos hVi_eq hP_prime
                    (fun i => Finset.sdiff_subset) F_set
                  calc ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1), _
                      ≤ ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1),
                          ((max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i)) *
                          (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) := by
                        refine Finset.sum_le_sum fun a_F ha_F => ?_
                        have hws := prod_windowStepWeight_le_split hV_min hV_lo S I (joinFinVec I a_I a_F)
                        have hws' : (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (joinFinVec I a_I a_F i)) ≤
                            (max V_min⁻¹ 1) ^ k * ∏ i : F_set, primeWeight (V_i i.1) (a_F i) :=
                          hws.trans_eq (congrArg _ (Finset.prod_congr rfl fun i _ => by
                            rw [joinFinVec_notMem I a_I a_F (Finset.mem_sdiff.mp i.2).2]))
                        have hjoin_pi : joinFinVec I a_I a_F ∈ Fintype.piFinset (fun i : Fin k => P i \ c i) := by
                          refine Fintype.mem_piFinset.mpr fun i => ?_
                          by_cases hi : i ∈ I
                          · rw [joinFinVec_mem I a_I a_F hi]; exact Fintype.mem_piFinset.mp ha_I ⟨i, hi⟩
                          · rw [joinFinVec_notMem I a_I a_F hi]; exact Fintype.mem_piFinset.mp ha_F _
                        have hWb := hW_bound (joinFinVec I a_I a_F) hjoin_pi
                        have hall_m : ∀ i : I, joinFinVec I a_I a_F i.1 ∈ (m i.1).image Prod.fst := fun i => by
                          rw [joinFinVec_mem I a_I a_F i.2]; exact Fintype.mem_piFinset.mp haM i
                        rw [ite_eq_left hall_m] at hWb
                        exact mul_le_mul hws' hWb (Finset.sum_nonneg fun _ _ => norm_nonneg _)
                          (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i.1).le _))
                    _ = ((max V_min⁻¹ 1) ^ k * (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))))) *
                          ∑ a_F ∈ Fintype.piFinset (fun i : F_set => P i.1 \ c i.1),
                            ∏ i : F_set, primeWeight (V_i i.1) (a_F i) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                    _ ≤ ((max V_min⁻¹ 1) ^ k * (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))))) * 1 :=
                        mul_le_mul_of_nonneg_left hsum_F (by positivity)
                    _ = _ := mul_one _
                · rw [ite_eq_right haM]
                  refine (Finset.sum_le_sum fun a_F ha_F => ?_).trans_eq Finset.sum_const_zero
                  have hjoin_pi : joinFinVec I a_I a_F ∈ Fintype.piFinset (fun i : Fin k => P i \ c i) := by
                    refine Fintype.mem_piFinset.mpr fun i => ?_
                    by_cases hi : i ∈ I
                    · rw [joinFinVec_mem I a_I a_F hi]; exact Fintype.mem_piFinset.mp ha_I ⟨i, hi⟩
                    · rw [joinFinVec_notMem I a_I a_F hi]; exact Fintype.mem_piFinset.mp ha_F _
                  have hWb := hW_bound (joinFinVec I a_I a_F) hjoin_pi
                  have hnot_m : ¬ ∀ i : I, joinFinVec I a_I a_F i.1 ∈ (m i.1).image Prod.fst := fun h =>
                    haM (Fintype.mem_piFinset.mpr fun i => by simpa [joinFinVec_mem I a_I a_F i.2] using h i)
                  rw [ite_eq_right hnot_m] at hWb
                  have hws_nn : 0 ≤ ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (joinFinVec I a_I a_F i) :=
                    Finset.prod_nonneg fun i _ => by unfold windowStepWeight primeWeight; split_ifs <;> positivity [hV_pos i]
                  exact (mul_le_mul_of_nonneg_left hWb hws_nn).trans_eq (mul_zero _)
            _ ≤ ∑ _a_I ∈ M_I,
                  ((max V_min⁻¹ 1) ^ k * (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))))) := by
                rw [← Finset.sum_filter]
                exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp ha).2)
                  fun _ _ _ => by positivity
            _ = (M_I.card : ℝ) *
                  ((max V_min⁻¹ 1) ^ k * (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))))) := by
                simp [Finset.sum_const]
            _ ≤ (M₀_mem : ℝ) ^ k *
                  ((max V_min⁻¹ 1) ^ k * (128 * C_box_maj * L_val ^ (3 * A₀) * (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))))) :=
                mul_le_mul_of_nonneg_right hMI_card (by positivity)
            _ = _ := by ring
        · positivity
      calc (1 / (shimProd J : ℝ)) * ∑ b_vec ∈ Fintype.piFinset c, _
          ≤ (1 / (shimProd J : ℝ)) * ∑ _b_vec ∈ Fintype.piFinset c,
              ((128 * C_box_maj * (max V_min⁻¹ 1) ^ k) * (M₀_mem : ℝ) ^ k * L_val ^ (3 * A₀) *
                (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_b) (by positivity)
        _ = (128 * C_box_maj * (max V_min⁻¹ 1) ^ k) * (M₀_mem : ℝ) ^ k * L_val ^ (3 * A₀) *
              (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_b]
            field_simp [hshim_pos.ne']
  · positivity

/-- **Complete Single-Step `link-maj` Operator Norm Bound (`S ∪ I ≠ ∅`)**:
combines `link_maj_row_empty_le`, `link_maj_row_I_le`, `modelKernelBlock_adjoint_col_le`, and
`PrimeLifetimeModel.link_maj_step_norm_le` for ANY unit-modulus birth-phase twist `tw`. -/
theorem link_maj_model_norm_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min V_max L_val A₀ ρ Y D s rTilde C_psi C_m p_min : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i) (hV_hi : ∀ i, V_i i ≤ V_max)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hρ : 0 ≤ ρ) (hY : 16 ≤ Y)
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hs_pos : 0 < s) (hC_psi : 0 ≤ C_psi) (hC_m : 1 ≤ C_m)
    (hp_min : 1 ≤ p_min) (hP_min : ∀ i, ∀ p ∈ P i, p_min ≤ (p : ℝ))
    (hM_pos : 1 ≤ M₀_mem) (hM_le : (M₀_mem : ℝ) ≤ C_m * L_val ^ ρ)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_s : ∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16) :
    let Blocks : Finset (Finset (Fin k) × Finset (Fin k)) :=
      Finset.univ.filter fun p => (p.1 ∪ p.2).Nonempty
    let E_link_maj : (ModelState P J M₀_mem W_set → ℂ) → (ModelState P J M₀_mem W_set → ℂ) :=
      fun f x => ∑ p ∈ Blocks,
        kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw p.1 p.2) f x
    let C_V : ℝ := (max V_max V_min⁻¹) ^ k
    let C'_maj : ℝ := max 2 (2 * (C_psi + 16))
    let C_box_maj : ℝ := 4 * C'_maj ^ 2
    let C_0_maj : ℝ := 68 * (2 * C_psi + 1)
    let C_row_maj : ℝ := 128 * C_box_maj * (max V_min⁻¹ 1) ^ k
    let c_maj : ℝ := (k : ℝ) * ρ + 3 * A₀
    let C_maj : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max C_0_maj (2 * C_row_maj) * C_m ^ k)
    WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
      E_link_maj (C_maj * L_val ^ c_maj * Real.sqrt (p_min⁻¹ + Y ^ (-(1 / 10 : ℝ)))) := by
  intro Blocks E_link_maj C_V C'_maj C_box_maj C_0_maj C_row_maj c_maj C_maj
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hCV_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
  exact link_maj_step_norm_le (modelMeasure_pos hV_pos)
    (M₀_mem := M₀_mem)
    (K := fun S I => modelKernelBlock (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set)
      V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw S I)
    (L := L_val) (Y := Y) (p_min := p_min) (A₀ := A₀) (ρ := ρ)
    (C_V := C_V) (C_0 := C_0_maj) (C_row := C_row_maj) (C_m := C_m)
    hL (by linarith) hp_min hM_pos hCV_nn (by dsimp only [C_0_maj]; positivity)
    (by dsimp only [C_row_maj, C_box_maj, C'_maj]; positivity) hC_m hρ hM_le
    (fun S I hI x => link_maj_row_I_le hV_min hV_lo hVi_eq hL hA₀ hY hsep hD hs_pos hC_psi
      (by linarith) hP_min hψ_bdd hψ_supp hη_bdd htw_one hP_prime hP_disj hW_s S I hI x)
    (fun S x => link_maj_row_empty_le hV_pos hVi_eq hL hA₀ (by linarith) hsep hD hs_pos hC_psi
      hψ_bdd hψ_supp hη_bdd htw_one hP_prime hW_s S x)
    (fun S I y => modelKernelBlock_adjoint_col_le hV_min hV_lo hV_hi η_Y (H_maj L_val A₀ Y ψ₁)
      (fun t a b => by rw [H_maj_symm hψ_even]) tw htw_one S I y)

end LinkRawAndMajNorm

/-! ### 3A.6 Full Single-Step Model Operator, Combined `≤ L ^ (-E₁)`, Crude & Pinned Bounds -/

section FullModelStepOperator

/-- Full single-step model operator kernel (summing `modelKernelBlock` over all `4^k` pairs `(S, I)`),
with optional unit-modulus block phase `c_SI : Finset (Fin k) → Finset (Fin k) → ℂ` and fresh-birth
twist `tw : Fin k → ℕ → ℂ`. -/
noncomputable def modelKernelFullTwisted {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (c_SI : Finset (Fin k) → Finset (Fin k) → ℂ) (tw : Fin k → ℕ → ℂ)
    (x y : ModelState P J M₀_mem W_set) : ℂ :=
  ∑ S : Finset (Fin k), ∑ I : Finset (Fin k),
    c_SI S I * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y

/-- Untwisted (or fresh-birth-only twisted) full single-step model operator kernel (`c_SI = 1`). -/
noncomputable def modelKernelFull {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (tw : Fin k → ℕ → ℂ)
    (x y : ModelState P J M₀_mem W_set) : ℂ :=
  modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (fun _ _ => 1) tw x y

/-- Linearity of `modelKernelBlock` in `K_edge`: `H_min = H_raw - H_maj` splits each block exactly. -/
private lemma modelKernelBlock_H_min_eq_sub {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (tw : Fin k → ℕ → ℂ)
    (S I : Finset (Fin k)) (x y : ModelState P J M₀_mem W_set) :
    modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y =
      modelKernelBlock V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw S I x y -
        modelKernelBlock V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw S I x y := by
  unfold modelKernelBlock
  dsimp only
  split_ifs
  · rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun b_vec _ => ?_
    split_ifs
    · rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun a_vec _ => ?_
      split_ifs
      · rw [H_min_eq_H_raw_sub_H_maj]; ring
      · ring
    · ring
  · ring

/-- Exact operator decomposition `kernelOp (modelKernelFull ...) = E_unlink + E_link_raw - E_link_maj`. -/
lemma kernelOp_modelKernelFull_eq_split {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (tw : Fin k → ℕ → ℂ)
    (f : ModelState P J M₀_mem W_set → ℂ) (x : ModelState P J M₀_mem W_set) :
    let Blocks : Finset (Finset (Fin k) × Finset (Fin k)) :=
      Finset.univ.filter fun p => (p.1 ∪ p.2).Nonempty
    kernelOp (modelKernelFull V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw) f x =
      kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅) f x +
        (∑ p ∈ Blocks, kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw p.1 p.2) f x) -
        (∑ p ∈ Blocks, kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw p.1 p.2) f x) := by
  intro Blocks
  unfold kernelOp modelKernelFull modelKernelFullTwisted
  have hswap :
      (∑ y : ModelState P J M₀_mem W_set,
        (∑ S : Finset (Fin k), ∑ I : Finset (Fin k),
          1 * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y) * f y) =
      ∑ p : Finset (Fin k) × Finset (Fin k),
        ∑ y : ModelState P J M₀_mem W_set,
          modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw p.1 p.2 x y * f y := by
    simp_rw [one_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ S : Finset (Fin k),
        ∑ y : ModelState P J M₀_mem W_set, ∑ I : Finset (Fin k),
          modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y * f y =
        ∑ I : Finset (Fin k), ∑ y : ModelState P J M₀_mem W_set,
          modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y * f y :=
      fun _ => Finset.sum_comm
    simp_rw [h2]
    exact (Fintype.sum_prod_type (fun p : Finset (Fin k) × Finset (Fin k) =>
      ∑ y : ModelState P J M₀_mem W_set,
        modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw p.1 p.2 x y * f y)).symm
  rw [hswap]
  have hsplit : (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))) =
      insert (∅, ∅) Blocks := by
    ext ⟨S, I⟩
    simp only [Blocks, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq,
      true_and, true_iff]
    by_cases hSI : (S ∪ I).Nonempty
    · exact Or.inr hSI
    · left
      rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hSI
      exact hSI
  have hnot_mem : ((∅ : Finset (Fin k)), (∅ : Finset (Fin k))) ∉ Blocks := by
    simp [Blocks]
  rw [hsplit, Finset.sum_insert hnot_mem, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [modelKernelBlock_H_min_eq_sub]; ring

/-- Crude single-block row-sum bound for `H_min` (with optional fresh-birth pinning `Pin` with
`Disjoint Pin I`), giving a `Δ ^ Pin.card` factor for every pinned fresh birth! -/
lemma modelKernelBlock_pinned_row_sum_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min L_val A₀ Y D rTilde C_psi Δ : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hC_psi : 0 ≤ C_psi) (hM_pos : 1 ≤ M₀_mem)
    (hΔ_nn : 0 ≤ Δ) (hΔ : ∀ i, ∀ p ∈ P i, primeWeight (V_i i) p ≤ Δ)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16)
    (S I Pin : Finset (Fin k)) (hdisj_Pin : Disjoint Pin I) (p_pin : Fin k → ℕ)
    (x : ModelState P J M₀_mem W_set) :
    ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
          ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖ ≤
      Δ ^ Pin.card * ((max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
        (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))) := by
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hx_p := modelState_props x
  by_cases hgx : isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde)
  · have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
    have hcard_b : (Fintype.piFinset x.val.2.1).card = shimProd J := by
      rw [Fintype.card_piFinset]; exact Finset.prod_congr rfl fun i _ => (hx_p.2.1 i).2
    have hws_nn : ∀ (a_vec : Fin k → ℕ),
        0 ≤ ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) := fun a_vec =>
      Finset.prod_nonneg fun i _ => by unfold windowStepWeight primeWeight; split_ifs <;> positivity [hV_pos i]
    -- Restrict `a_vec` to satisfy `∀ i ∈ Pin, a_vec i = p_pin i` (forced by `p_pin i ∈ y.val.2.1 i \ x.val.2.1 i`!).
    have hper_y : ∀ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
          ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖ ≤
          (1 / (shimProd J : ℝ)) *
            ∑ b_vec ∈ Fintype.piFinset x.val.2.1,
              let d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
              let d := tupleProd d_tuple
              if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
                ∑ a_vec ∈ (Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i)).filter
                    (fun a_vec => ∀ i ∈ Pin, a_vec i = p_pin i),
                  if (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                     (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                     (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                   else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                     (y.val.2.2 = fun i =>
                       (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                       (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                        else x.val.2.2 i)) then
                    (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                      ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                  else 0
              else 0 := by
      intro y hy
      have hy_pin := (Finset.mem_filter.mp hy).2
      unfold modelKernelBlock
      by_cases hgy : isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)
      · rw [ite_eq_left ⟨hgx, hgy⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (shimProd J : ℝ))]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b_vec _ => ?_))
          (by positivity)
        set d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
        set d := tupleProd d_tuple
        by_cases hdr : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D
        · rw [ite_eq_left hdr]
          by_cases hdvd : (d : ℤ) ∣ det2 x.val.1 y.val.1
          · rw [ite_eq_left ⟨hdr.1, hdr.2, hdvd⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hdr.1
            have hDd1 : |D / (d : ℝ)| ≤ 1 := by
              rw [abs_of_pos (div_pos hD hd_pos), div_le_one hd_pos]; exact hdr.1
            have hdrop : ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i),
                (if (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                    (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                  else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                    (y.val.2.2 = fun i =>
                      (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                      (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                       else x.val.2.2 i)) then
                  (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
                    ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
                    ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                    H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                      ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                else 0) =
                ∑ a_vec ∈ (Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i)).filter
                    (fun a_vec => ∀ i ∈ Pin, a_vec i = p_pin i),
                  (if (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                      (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                    else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                      (y.val.2.2 = fun i =>
                        (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                        (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                         else x.val.2.2 i)) then
                    (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
                      ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
                      ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                      H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                  else 0) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun a_vec ha hnot => ?_
              split_ifs with hc
              · exfalso; apply hnot
                refine Finset.mem_filter.mpr ⟨ha, fun i hi => ?_⟩
                have hmem_y := (hy_pin i hi).1
                rw [congrFun hc.1 i, Finset.mem_insert] at hmem_y
                rcases hmem_y with h_eq | h_er
                · exact h_eq.symm
                · exact absurd (Finset.mem_of_mem_erase h_er) (hy_pin i hi).2
              · rfl
            rw [hdrop]
            calc |D / (d : ℝ)| * ‖∑ a_vec ∈ _, _‖
                ≤ 1 * ∑ a_vec ∈ _, ‖_‖ := mul_le_mul hDd1 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
              _ = ∑ a_vec ∈ _, ‖_‖ := one_mul _
              _ ≤ _ := by
                  refine Finset.sum_le_sum fun a_vec _ => ?_
                  split_ifs with hc1 hc2
                  · have htw1 : ‖∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)‖ = 1 := by
                      rw [norm_prod]
                      exact Finset.prod_eq_one fun i _ => by split_ifs <;> [exact norm_one; exact htw_one i _]
                    have hη1 : |η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)| ≤ 1 :=
                      (mul_le_mul (hη_bdd _) (hη_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
                    simp only [norm_mul, htw1, one_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg (hws_nn a_vec)]
                    calc (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                          (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
                          ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                            ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                        ≤ (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) * 1 *
                            ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul_of_nonneg_left hη1 (hws_nn a_vec)) (norm_nonneg _)
                      _ = (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                            ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by ring
                  · exfalso; exact hc2 ⟨hdvd, hc1.1, hc1.2.1, hc1.2.2⟩
                  · rw [norm_zero]; exact mul_nonneg (hws_nn a_vec) (norm_nonneg _)
                  · rw [norm_zero]
          · have hfalse : ¬ (D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 x.val.1 y.val.1) :=
              fun h => hdvd h.2.2
            rw [ite_eq_right hfalse, norm_zero]
            exact Finset.sum_nonneg fun a_vec _ => by
              split_ifs <;> [exact mul_nonneg (hws_nn a_vec) (norm_nonneg _); exact le_rfl]
        · have hfalse : ¬ (D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 x.val.1 y.val.1) :=
            fun h => hdr ⟨h.1, h.2.1⟩
          rw [ite_eq_right hdr, ite_eq_right hfalse, norm_zero]
      · have hnot : ¬ (isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
            isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)) :=
          fun h => hgy h.2
        rw [ite_eq_right hnot, norm_zero]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
        dsimp only
        split_ifs
        · exact Finset.sum_nonneg fun a_vec _ => by
            split_ifs <;> [exact mul_nonneg (hws_nn a_vec) (norm_nonneg _); exact le_rfl]
        · exact le_rfl
    -- Swap `∑ y` inside and bound the `w'` sum by `sum_H_min_over_W_le`!
    let A_pin := (Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i)).filter
      (fun a_vec => (∀ i ∈ Pin, a_vec i = p_pin i) ∧
        (∀ i ∈ I, a_vec i ∈ (x.val.2.2 i).image Prod.fst))
    have hA_pin_sum : ∑ a_vec ∈ A_pin, ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) ≤
        Δ ^ Pin.card * ((max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k) := by
      let Q_pin : Fin k → Finset ℕ := fun i =>
        if i ∈ I then (x.val.2.2 i).image Prod.fst
        else if i ∈ Pin then ({p_pin i} : Finset ℕ).filter (· ∈ P i)
        else P i
      have hsub_A : A_pin ⊆ Fintype.piFinset Q_pin := by
        intro a_vec ha
        have ha' := Finset.mem_filter.mp ha
        refine Fintype.mem_piFinset.mpr fun i => ?_
        dsimp only [Q_pin]
        have haP : a_vec i ∈ P i := (Finset.mem_sdiff.mp (Fintype.mem_piFinset.mp ha'.1 i)).1
        split_ifs with hiI hiP
        · exact ha'.2.2 i hiI
        · exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr (ha'.2.1 i hiP), haP⟩
        · exact haP
      calc ∑ a_vec ∈ A_pin, ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)
          ≤ ∑ a_vec ∈ Fintype.piFinset Q_pin, ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_A fun a _ _ => hws_nn a
        _ = ∏ i : Fin k, ∑ p ∈ Q_pin i, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) p :=
            (Finset.prod_univ_sum _ _).symm
        _ ≤ ∏ i : Fin k, (if i ∈ I then (max V_min⁻¹ 1) * (M₀_mem : ℝ)
              else if i ∈ Pin then Δ else 1) := by
            refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun p _ => by
              unfold windowStepWeight primeWeight; split_ifs <;> positivity [hV_pos i]) fun i _ => ?_
            dsimp only [Q_pin]
            split_ifs with hiI hiP
            · simp only [windowStepWeight, hiI, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
              have hcm : (((x.val.2.2 i).image Prod.fst).card : ℝ) ≤ (M₀_mem : ℝ) := by
                exact_mod_cast Finset.card_image_le.trans (hx_p.2.2.1 i).2.1
              have hvi : (V_i i)⁻¹ ≤ max V_min⁻¹ 1 := (inv_anti₀ hV_min (hV_lo i)).trans (le_max_left _ _)
              calc (((x.val.2.2 i).image Prod.fst).card : ℝ) * (V_i i)⁻¹
                  ≤ (M₀_mem : ℝ) * max V_min⁻¹ 1 := mul_le_mul hcm hvi (inv_nonneg.mpr (hV_pos i).le) (Nat.cast_nonneg _)
                _ = max V_min⁻¹ 1 * (M₀_mem : ℝ) := mul_comm _ _
            · simp only [windowStepWeight, hiI, ↓reduceIte]
              by_cases hpP : p_pin i ∈ P i
              · have hf : ({p_pin i} : Finset ℕ).filter (· ∈ P i) = {p_pin i} := by
                  ext q
                  simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
                  rintro rfl; exact hpP
                rw [hf, Finset.sum_singleton]; exact hΔ i (p_pin i) hpP
              · have hf : ({p_pin i} : Finset ℕ).filter (· ∈ P i) = ∅ := by
                  ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                  rintro ⟨rfl, h⟩; exact hpP h
                rw [hf, Finset.sum_empty]; exact hΔ_nn
            · simp only [windowStepWeight, hiI, ↓reduceIte]
              rw [hVi_eq i]
              exact sum_primeWeight_le_one (fun p hp => (hP_prime i p hp).one_le)
                (hVi_eq i ▸ hV_pos i)
        _ = ((max V_min⁻¹ 1) * (M₀_mem : ℝ)) ^ I.card * Δ ^ Pin.card := by
            have h1 : (∏ i : Fin k, if i ∈ I then max V_min⁻¹ 1 * (M₀_mem : ℝ)
                else if i ∈ Pin then Δ else 1) =
                (∏ _i ∈ I, max V_min⁻¹ 1 * (M₀_mem : ℝ)) *
                (∏ i ∈ Finset.univ \ I, if i ∈ Pin then Δ else 1) := by
              rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
              congr 1
              · refine Finset.prod_congr rfl fun i hi => by simp [hi]
              · refine Finset.prod_congr rfl fun i hi => by
                  have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2; simp [hni]
            rw [h1, Finset.prod_const]
            congr 1
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            have hfilt : (Finset.univ \ I).filter (· ∈ Pin) = Pin := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              exact fun hiP => Finset.disjoint_left.mp hdisj_Pin hiP
            rw [hfilt]
        _ ≤ Δ ^ Pin.card * ((max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k) := by
            rw [mul_comm, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΔ_nn _)
            have hIk : I.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ I
            exact mul_le_mul
              (pow_le_pow_right₀ (le_max_right _ _) hIk)
              (pow_le_pow_right₀ (by exact_mod_cast hM_pos) hIk)
              (by positivity) (by positivity)
    calc ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
            ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
          ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖
        ≤ ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
            ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i), _ := Finset.sum_le_sum hper_y
      _ ≤ (1 / (shimProd J : ℝ)) * ∑ b_vec ∈ Fintype.piFinset x.val.2.1,
            (Δ ^ Pin.card * ((max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
              (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)))) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b_vec _ => ?_) (by positivity)
          set d_tuple := fun i => (x.val.2.1 i).erase (b_vec i)
          set d := tupleProd d_tuple
          by_cases hdr : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D
          · have hrew_y :
                (∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                    ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
                  (let d_tuple' := fun i => (x.val.2.1 i).erase (b_vec i)
                   let d' := tupleProd d_tuple'
                   if D ≤ (d' : ℝ) ∧ (d' : ℝ) < 2 * D then
                     ∑ a_vec ∈ (Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i)).filter
                         (fun a_vec => ∀ i ∈ Pin, a_vec i = p_pin i),
                       if (d' : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                          (y.val.2.1 = fun i => insert (a_vec i) (d_tuple' i)) ∧
                          (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                        else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                          (y.val.2.2 = fun i =>
                            (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                            (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                             else x.val.2.2 i)) then
                         (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                           ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d' : ℤ))
                             ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                       else 0
                   else 0)) =
                ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                    ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
                  ∑ a_vec ∈ (Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i)).filter
                      (fun a_vec => ∀ i ∈ Pin, a_vec i = p_pin i),
                    if (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                       (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                       (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                     else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                       (y.val.2.2 = fun i =>
                         (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                         (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                          else x.val.2.2 i)) then
                      (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                        ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                          ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                    else 0 :=
              Finset.sum_congr rfl fun _ _ => ite_eq_left hdr
            rw [hrew_y]
            have hd_ge1 : 1 ≤ d := by
              have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hdr.1
              exact_mod_cast this
            rw [Finset.sum_comm]
            have hper_a : ∀ a_vec ∈ (Fintype.piFinset (fun i : Fin k => P i \ x.val.2.1 i)).filter
                  (fun a_vec => ∀ i ∈ Pin, a_vec i = p_pin i),
                ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                    ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
                  (if (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                     (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                     (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                   else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                     (y.val.2.2 = fun i =>
                       (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                       (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                        else x.val.2.2 i)) then
                    (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                      ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖
                  else 0) ≤
                if a_vec ∈ A_pin then
                  (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                    (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))
                else 0 := by
              intro a_vec ha_f
              by_cases ha_pin : a_vec ∈ A_pin
              · rw [ite_eq_left ha_pin]
                rw [← Finset.sum_filter, ← Finset.mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ (hws_nn a_vec)
                set Y_f := (Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                    ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i)).filter
                  (fun y => (d : ℤ) ∣ det2 x.val.1 y.val.1 ∧
                    (y.val.2.1 = fun i => insert (a_vec i) (d_tuple i)) ∧
                    (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) y.val.1) ∈ x.val.2.2 i
                                  else a_vec i ∉ (x.val.2.2 i).image Prod.fst) ∧
                    (y.val.2.2 = fun i =>
                      (if i ∈ S then insert (b_vec i, lineCode (b_vec i) x.val.1) else id)
                      (if i ∈ I then (x.val.2.2 i).erase (a_vec i, lineCode (a_vec i) y.val.1)
                       else x.val.2.2 i)))
                have hinj : Set.InjOn (fun y : ModelState P J M₀_mem W_set => y.val.1)
                    (Y_f : Set (ModelState P J M₀_mem W_set)) := by
                  intro y₁ hy₁ y₂ hy₂ hw_eq
                  have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
                  have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
                  dsimp only at hw_eq
                  exact Subtype.ext (Prod.ext hw_eq (Prod.ext (h1.2.1.trans h2.2.1.symm)
                    (by rw [h1.2.2.2, h2.2.2.2, hw_eq])))
                have hsub : Y_f.image (fun y : ModelState P J M₀_mem W_set => y.val.1) ⊆
                    W_set.filter (fun w' => (d : ℤ) ∣ det2 x.val.1 w') := by
                  intro w' hw'
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw'
                  exact Finset.mem_filter.mpr ⟨(modelState_props y).1, (Finset.mem_filter.mp hy).2.1⟩
                have hrew : ∑ y ∈ Y_f, ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 y.val.1 / (d : ℤ))
                      ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ =
                    ∑ w' ∈ Y_f.image (fun y : ModelState P J M₀_mem W_set => y.val.1),
                      ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                  (Finset.sum_image (f := fun w' : Vec2 =>
                    ‖H_min L_val A₀ Y ψ₁ (det2 x.val.1 w' / (d : ℤ))
                      ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) hinj).symm
                rw [hrew]
                exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans
                  (sum_H_min_over_W_le hL hA₀ hY hsep hC_psi hψ_bdd hψ_supp hW_prim hx_p.1 hd_ge1 _ _)
              · rw [ite_eq_right ha_pin]
                refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
                split_ifs with hc
                · exfalso; apply ha_pin
                  have ha_f' := Finset.mem_filter.mp ha_f
                  refine Finset.mem_filter.mpr ⟨ha_f'.1, ha_f'.2, fun i hi => ?_⟩
                  have hmi := hc.2.2.1 i
                  rw [ite_eq_left hi] at hmi
                  exact Finset.mem_image.mpr ⟨(_, _), hmi, rfl⟩
                · rfl
            calc ∑ a_vec ∈ _, _
                ≤ ∑ a_vec ∈ _, if a_vec ∈ A_pin then
                    (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                      (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) else 0 :=
                  Finset.sum_le_sum hper_a
              _ ≤ ∑ a_vec ∈ A_pin,
                    (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                      (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) := by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp ha).2)
                    fun a _ _ => mul_nonneg (hws_nn a) (by positivity)
              _ = (∑ a_vec ∈ A_pin, ∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i)) *
                    (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) := (Finset.sum_mul _ _ _).symm
              _ ≤ (Δ ^ Pin.card * ((max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k)) *
                    (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀)) :=
                  mul_le_mul_of_nonneg_right hA_pin_sum (by positivity)
              _ = _ := by ring
          · rw [Finset.sum_eq_zero fun _ _ => ite_eq_right hdr]; positivity
      _ = Δ ^ Pin.card * ((max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
            (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_b]
          field_simp [hshim_pos.ne']
  · have h0 : ∀ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖ = 0 := fun y => by
      unfold modelKernelBlock
      have hnot : ¬ (isGoodPhase P V_i lam Y x.val.2.1 (rhoRatio x.val.1 (bezoutComp x.val.1) rTilde) ∧
          isGoodPhase P V_i lam Y y.val.2.1 (rhoRatio y.val.1 (bezoutComp y.val.1) rTilde)) := fun h => hgx h.1
      rw [ite_eq_right hnot, norm_zero]
    rw [Finset.sum_eq_zero fun y _ => h0 y]; positivity

/-- **Uniform Crude `L²(μ)` Operator Norm Bound** for `modelKernelFullTwisted` (valid for ANY
unit-modulus block phases `c_SI` and ANY unit-modulus fresh-birth twists `tw`, used on the `≤ 2l`
touched steps of the low-rank Möbius expansion!). -/
theorem model_step_crude_norm_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min V_max L_val A₀ Y D rTilde C_psi : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    {c_SI : Finset (Fin k) → Finset (Fin k) → ℂ} {tw : Fin k → ℕ → ℂ}
    (hV_min : 0 < V_min) (hV_lo : ∀ i, V_min ≤ V_i i) (hV_hi : ∀ i, V_i i ≤ V_max)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hC_psi : 0 ≤ C_psi) (hM_pos : 1 ≤ M₀_mem)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hc_one : ∀ S I, ‖c_SI S I‖ ≤ 1) (htw_one : ∀ i p, ‖tw i p‖ = 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16) :
    let C_V : ℝ := (max V_max V_min⁻¹) ^ k
    let M_crude : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
      (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))
    WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
      (kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁ c_SI tw))
      M_crude := by
  intro C_V M_crude
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hCV_nn : 0 ≤ C_V := by dsimp only [C_V]; positivity
  let R_blk : ℝ := (max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
    (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))
  have hR_nn : 0 ≤ R_blk := by dsimp only [R_blk]; positivity
  have hrow_blk : ∀ S I : Finset (Fin k), ∀ x : ModelState P J M₀_mem W_set,
      ∑ y : ModelState P J M₀_mem W_set,
        ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖ ≤ R_blk := by
    intro S I x
    have h1 := modelKernelBlock_pinned_row_sum_le (lam := lam) hV_min hV_lo hVi_eq hL hA₀ hY hsep hD hC_psi
      hM_pos zero_le_one (fun i p hp => by
        rw [hVi_eq i]
        exact (Finset.single_le_sum (fun q _ => primeWeight_nonneg' (hVi_eq i ▸ hV_pos i).le q) hp).trans
          (sum_primeWeight_le_one (fun q hq => (hP_prime i q hq).one_le) (hVi_eq i ▸ hV_pos i)))
      hψ_bdd hψ_supp hη_bdd htw_one hP_prime hW_prim S I ∅ (Finset.disjoint_empty_left I) (fun _ => 0) x
    simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_empty, pow_zero, one_mul] using h1
  have hblock : ∀ p : Finset (Fin k) × Finset (Fin k),
      WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
        (kernelOp fun x y : ModelState P J M₀_mem W_set => c_SI p.1 p.2 *
          modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw p.1 p.2 x y)
        (Real.sqrt C_V * R_blk) := by
    intro ⟨S, I⟩
    have hschur := WeightedOpNormLe.of_schur (modelMeasure_pos hV_pos)
      (fun x y : ModelState P J M₀_mem W_set =>
        c_SI S I * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y)
      hR_nn (mul_nonneg hCV_nn hR_nn)
      (fun x => (Finset.sum_le_sum fun y _ => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc_one S I)).trans (hrow_blk S I x))
      (fun y => by
        calc ∑ x : ModelState P J M₀_mem W_set,
              (modelMeasure V_i x / modelMeasure V_i y) *
                ‖c_SI S I * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖
            ≤ ∑ x : ModelState P J M₀_mem W_set,
                (modelMeasure V_i x / modelMeasure V_i y) *
                  ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y‖ :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc_one S I))
                (div_nonneg (modelMeasure_pos hV_pos x).le (modelMeasure_pos hV_pos y).le)
          _ ≤ C_V * ∑ x : ModelState P J M₀_mem W_set,
                ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw I S y x‖ :=
              modelKernelBlock_adjoint_col_le hV_min hV_lo hV_hi η_Y (H_min L_val A₀ Y ψ₁)
                (fun t a b => by rw [H_min_symm hψ_even]) tw htw_one S I y
          _ ≤ C_V * R_blk := mul_le_mul_of_nonneg_left (hrow_blk I S y) hCV_nn)
    have hsqrt : Real.sqrt (R_blk * (C_V * R_blk)) = Real.sqrt C_V * R_blk := by
      rw [show R_blk * (C_V * R_blk) = C_V * R_blk ^ 2 by ring,
        Real.sqrt_mul hCV_nn, Real.sqrt_sq hR_nn]
    rwa [hsqrt] at hschur
  have hsum := WeightedOpNormLe.finset_sum (fun x => (modelMeasure_pos hV_pos x).le)
    (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k)))
    (fun p => kernelOp fun x y => c_SI p.1 p.2 *
      modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw p.1 p.2 x y)
    (fun _ => Real.sqrt C_V * R_blk) (fun p _ => hblock p)
  have hsum_val : (∑ _p : Finset (Fin k) × Finset (Fin k), Real.sqrt C_V * R_blk) = M_crude := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul]
    have h4 : ((2 ^ k * 2 ^ k : ℕ) : ℝ) = (4 ^ k : ℝ) := by
      rw [← mul_pow]; norm_num
    rw [h4]; dsimp only [M_crude, R_blk]; ring
  rw [hsum_val] at hsum
  refine ⟨hsum.1, fun f => ?_⟩
  have hfun : kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁ c_SI tw) f =
      fun x => ∑ p : Finset (Fin k) × Finset (Fin k),
        kernelOp (fun x y => c_SI p.1 p.2 *
          modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw p.1 p.2 x y) f x := by
    ext x
    unfold kernelOp modelKernelFullTwisted
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ S : Finset (Fin k),
        ∑ y : ModelState P J M₀_mem W_set, ∑ I : Finset (Fin k),
          c_SI S I * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y * f y =
        ∑ I : Finset (Fin k), ∑ y : ModelState P J M₀_mem W_set,
          c_SI S I * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw S I x y * f y :=
      fun _ => Finset.sum_comm
    simp_rw [h2]
    exact (Fintype.sum_prod_type (fun p : Finset (Fin k) × Finset (Fin k) =>
      ∑ y : ModelState P J M₀_mem W_set,
        c_SI p.1 p.2 * modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw p.1 p.2 x y * f y)).symm
  rw [hfun]
  exact hsum.2 f

/-- **Combined Asymptotic Single-Step Model Operator Norm Bound (`‖E‖_{L²(μ)} ≤ L ^ (-E₁)`)**:
combines `unlink_min_model_norm_le`, `link_raw_model_norm_le`, `link_maj_model_norm_le`,
`kernelOp_modelKernelFull_eq_split`, and `PrimeLifetimeModel.model_step_operator_norm_le_eventually`
for arbitrary `k ≥ 1`, heterogeneous `J : Fin k → ℕ` with `E₁ < (∑ j_i - ρ) / 2`, and ANY
unit-modulus birth-phase twist `tw`! -/
theorem model_step_norm_le_L_neg_E1 (k : ℕ) (_hk : 1 ≤ k) (j_exp : Fin k → ℝ)
    {V_min V_max α β ρ A₀ E₁ C_psi C_log C_F C_Δ C_m : ℝ}
    (hV_min : 0 < V_min) (hV_mm : V_min ≤ V_max)
    (hα : 0 < α) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hE₁ : 0 < E₁)
    (hA₀_pos : 0 < A₀) (hA₀ : E₁ + β < A₀)
    (hlink : E₁ < ((∑ i : Fin k, j_exp i) - ρ) / 2)
    (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log) (hCF_pos : 0 < C_F)
    (hC_Δ : 0 ≤ C_Δ) (hC_m : 1 ≤ C_m) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {M₀_mem : ℕ} {W_set : Finset Vec2}
        {V_i lam : Fin k → ℝ} {L_val Y D s rTilde Δ lam₁ p_min : ℝ}
        {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ} {tw : Fin k → ℕ → ℂ},
        L₀ ≤ L_val →
        Real.exp (L_val ^ α) ≤ Y →
        16 ≤ Y → 4 * L_val ^ (3 * A₀) < Y → L_val ^ A₀ ≤ Y →
        1 + Real.log Y ≤ C_log * L_val ^ β →
        0 < D → 1 ≤ s → s ≤ 16 →
        0 ≤ Δ → Δ ≤ C_Δ * Real.exp (-L_val ^ α) →
        (∀ i, ∀ p ∈ P i, primeWeight (V_i i) p ≤ Δ) →
        L_val ^ α ≤ lam₁ → (∀ i, lam₁ ≤ lam i) →
        Real.exp (L_val ^ α) ≤ p_min → 1 ≤ p_min →
        (∀ i, ∀ p ∈ P i, p_min ≤ (p : ℝ)) →
        1 ≤ M₀_mem → (M₀_mem : ℝ) ≤ C_m * L_val ^ ρ →
        L_val ^ (∑ i : Fin k, j_exp i) ≤ (shimProd J : ℝ) →
        (∀ i, V_min ≤ V_i i) → (∀ i, V_i i ≤ V_max) →
        (∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)) →
        Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))) →
        (∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x)) →
        (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖) ≤ 2 * Real.pi * C_F →
        (∀ U : ℝ, 1 ≤ U → ∫ v in {v : ℝ | U < |v|}, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖ ≤ C_F / U ^ 2) →
        (∀ x, ψ₁ (-x) = ψ₁ x) → (∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) →
        (∀ x : ℝ, C_psi < |x| → ψ₁ x = 0) →
        (∀ a, |η_Y a| ≤ 1) → (∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
        (∀ i p, ‖tw i p‖ = 1) →
        (∀ i, ∀ p ∈ P i, p.Prime ∧ 16 < p ∧ Real.exp (lam i) < (p : ℝ)) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        (∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16) →
        WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
          (kernelOp (modelKernelFull V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw))
          (L_val ^ (-E₁)) := by
  let C' : ℝ := max 2 (2 * (131072 * C_psi + 256))
  let C_box : ℝ := 4 * C' ^ 2
  let C_main_u : ℝ := 3 * (2 * Real.pi * 192 + 9) * C_F * C_box / V_min ^ k
  let C_coll_u : ℝ := (k : ℝ) * (257 + 1028 * (2 * C_psi + 1))
  let C_unlink : ℝ := max (C_main_u * max C_log 1) C_coll_u
  let C_V : ℝ := (max V_max V_min⁻¹) ^ k
  let C_raw : ℝ := (4 ^ k : ℝ) * Real.sqrt (C_V * 17 * (17 * (max V_min⁻¹ 1) ^ k))
  let C'_maj : ℝ := max 2 (2 * (C_psi + 16))
  let C_box_maj : ℝ := 4 * C'_maj ^ 2
  let C_0_maj : ℝ := 68 * (2 * C_psi + 1)
  let C_row_maj : ℝ := 128 * C_box_maj * (max V_min⁻¹ 1) ^ k
  let c_maj : ℝ := (k : ℝ) * ρ + 3 * A₀
  let C_maj : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max C_0_maj (2 * C_row_maj) * C_m ^ k)
  obtain ⟨L₁, hL₁, hcomb⟩ := model_step_operator_norm_le_eventually j_exp
    (α := α) (β := β) (ρ := ρ) (A₀ := A₀) (E₁ := E₁) (c_maj := c_maj)
    (C_unlink := C_unlink) (C_Δ := C_Δ) (C_m := C_m) (C_raw := C_raw) (C_maj := C_maj)
    hα hρ hE₁ hA₀ hlink
    (by dsimp only [C_unlink, C_main_u, C_box, C']; positivity)
    hC_Δ (by linarith) (by dsimp only [C_raw, C_V]; positivity)
    (by dsimp only [C_maj, C_V, C_0_maj]; positivity)
  obtain ⟨L₂, hL₂, hraw_third⟩ := link_raw_step_norm_le_third j_exp
    (α := α) (ρ := ρ) (E₁ := E₁) (C_m := C_m) (C_raw := C_raw)
    hα hρ hE₁ (by linarith) (by dsimp only [C_raw, C_V]; positivity) hlink
  refine ⟨max L₁ L₂, le_trans hL₁ (le_max_left _ _), ?_⟩
  intro P J M₀_mem W_set V_i lam L_val Y D s rTilde Δ lam₁ p_min η_Y ψ₁ tw
    hL hY_exp hY16 hsep hLQY hlogY hD hs_lo hs_hi hΔ_nn hΔ_exp hΔ_wt
    hlam_lo hlam_ge hp_exp hp_min hP_min hM_pos hM_le hP_shim
    hV_lo hV_hi hVi_eq hF_int hF_inv hF_l1 hF_tail hψ_even hψ_bdd hψ_supp
    hη_bdd hη_supp htw_one hP_prime_exp hP_disj hW_s
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hL_ge1 : L₁ ≤ L_val := le_trans (le_max_left _ _) hL
  have hL_ge2 : L₂ ≤ L_val := le_trans (le_max_right _ _) hL
  have hL2 : 2 ≤ L_val := le_trans hL₁ hL_ge1
  have hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16 := by
    intro w hw
    have hws := hW_s w hw
    refine ⟨hws.1, ?_, ?_⟩
    · nlinarith [hws.2.1, hs_hi]
    · nlinarith [hws.2.2, hs_lo]
  -- Discharge `hsmall` for `link_raw_model_norm_le` automatically from `hraw_third`!
  have hsmall : (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) / (shimProd J : ℝ)) +
      17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤ 17 := by
    set ε := (M₀_mem : ℝ) / (shimProd J : ℝ) + (M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)
    have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
    have h3 := hraw_third L_val lam₁ M₀_mem (shimProd J) hL_ge2 hlam_lo hM_le hP_shim
    have hLneg : L_val ^ (-E₁) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hprod_le : C_raw * Real.sqrt ε ≤ 1 := by linarith
    have h1_le_CV_base : max V_min⁻¹ 1 ≤ max V_max V_min⁻¹ := by
      refine max_le (le_max_right _ _) ?_
      rcases le_total 1 V_max with h1 | h1
      · exact h1.trans (le_max_left _ _)
      · exact ((one_le_inv₀ hV_min).mpr (hV_mm.trans h1)).trans (le_max_right _ _)
    have hCV_ge : (max V_min⁻¹ 1) ^ k ≤ C_V :=
      pow_le_pow_left₀ (by positivity) h1_le_CV_base k
    have h4k_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hCraw_ge : 17 * (max V_min⁻¹ 1) ^ k ≤ C_raw := by
      have hsq : (17 * (max V_min⁻¹ 1) ^ k) ^ 2 ≤ C_V * 17 * (17 * (max V_min⁻¹ 1) ^ k) := by
        have hrew : (17 * (max V_min⁻¹ 1) ^ k) ^ 2 =
            (max V_min⁻¹ 1) ^ k * 17 * (17 * (max V_min⁻¹ 1) ^ k) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCV_ge (by norm_num)) (by positivity)
      have hrt : 17 * (max V_min⁻¹ 1) ^ k ≤ Real.sqrt (C_V * 17 * (17 * (max V_min⁻¹ 1) ^ k)) := by
        conv_lhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 17 * (max V_min⁻¹ 1) ^ k)]
        exact Real.sqrt_le_sqrt hsq
      calc 17 * (max V_min⁻¹ 1) ^ k = 1 * (17 * (max V_min⁻¹ 1) ^ k) := (one_mul _).symm
        _ ≤ (4 : ℝ) ^ k * Real.sqrt (C_V * 17 * (17 * (max V_min⁻¹ 1) ^ k)) :=
            mul_le_mul h4k_ge1 hrt (by positivity) (by positivity)
    have hCraw_ge1 : 1 ≤ C_raw := by
      have h1 : (1 : ℝ) ≤ (max V_min⁻¹ 1) ^ k := one_le_pow₀ (le_max_right _ _)
      linarith
    have hsq_le : (C_raw * Real.sqrt ε) ^ 2 ≤ 1 := by
      exact (pow_le_pow_left₀ (by positivity) hprod_le 2).trans_eq (one_pow 2)
    rw [mul_pow, Real.sq_sqrt hε_nn] at hsq_le
    have h17_eps : 17 * (max V_min⁻¹ 1) ^ k * ε ≤ 1 := by
      have hC_le_sq : 17 * (max V_min⁻¹ 1) ^ k ≤ C_raw ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hC_le_sq hε_nn).trans hsq_le
    have hLHS_le : (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) / (shimProd J : ℝ)) +
        17 * (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) ^ k * Real.exp (-lam₁ / 4)) ≤
        17 * (max V_min⁻¹ 1) ^ k * ε := by
      dsimp only [ε]
      have : 0 ≤ (max V_min⁻¹ 1) ^ k * ((M₀_mem : ℝ) / (shimProd J : ℝ)) := by positivity
      linarith
    linarith
  have h1 := unlink_min_model_norm_le (J := J) (M₀_mem := M₀_mem) (lam := lam)
    hV_min hV_lo hVi_eq hY16 hL2 hA₀_pos hβ hsep hD hC_psi hC_log
    hLQY hlogY hCF_pos hF_int hF_inv hF_l1 hF_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp htw_one
    hΔ_nn hΔ_wt (fun i p hp => (hP_prime_exp i p hp).1) hP_disj hW_prim
  have h2 := link_raw_model_norm_le (Y := Y) hV_min hV_lo hV_hi hVi_eq hD (by linarith) hlam_ge hψ_even hψ_bdd
    hη_bdd htw_one (fun i p hp => (hP_prime_exp i p hp).1) hP_disj
    (fun i p hp => (hP_prime_exp i p hp).2) hW_s hsmall
  have h3 := link_maj_model_norm_le (J := J) (lam := lam) hV_min hV_lo hV_hi hVi_eq (by linarith) hA₀_pos.le hρ hY16 hsep
    hD (by linarith) (by linarith) hC_m hp_min hP_min hM_pos hM_le hψ_even hψ_bdd hψ_supp hη_bdd htw_one
    (fun i p hp => (hP_prime_exp i p hp).1) hP_disj hW_s
  have htot := hcomb (fun x => (modelMeasure_pos hV_pos x).le) _ _ _
    L_val Y Δ lam₁ p_min M₀_mem (shimProd J)
    hL_ge1 hY_exp hΔ_nn hΔ_exp hlam_lo hp_exp hM_le hP_shim h1 h2 h3
  refine ⟨htot.1, fun f => ?_⟩
  have hfun : kernelOp (modelKernelFull V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw) f =
      fun x =>
        kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) tw ∅ ∅) f x +
        (∑ p ∈ Finset.univ.filter (fun p : Finset (Fin k) × Finset (Fin k) => (p.1 ∪ p.2).Nonempty),
          kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_raw Y ψ₁) tw p.1 p.2) f x) -
        (∑ p ∈ Finset.univ.filter (fun p : Finset (Fin k) × Finset (Fin k) => (p.1 ∪ p.2).Nonempty),
          kernelOp (modelKernelBlock V_i lam Y D rTilde η_Y (H_maj L_val A₀ Y ψ₁) tw p.1 p.2) f x) :=
    funext (kernelOp_modelKernelFull_eq_split V_i lam L_val A₀ Y D rTilde η_Y ψ₁ tw f)
  rw [hfun]
  exact htot.2 f

end FullModelStepOperator


end GoldbachE9
