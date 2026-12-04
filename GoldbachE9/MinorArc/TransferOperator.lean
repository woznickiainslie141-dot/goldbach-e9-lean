import GoldbachE9.Parameters
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.Reduction.BilinearSplit
import GoldbachE9.MinorArc.Lattice
import GoldbachE9.MinorArc.PathMesh
import GoldbachE9.MinorArc.Interpolation
import GoldbachE9.MinorArc.RootAverage

/-!
# Physical Transfer Operator `T_D`, Bilinear Padding Transfer, Spectral Interpolation, and Basepoint Averaging Bridge

This module formalizes §§2.1–3.1 of the `1 + E_9` manuscript (`rev1` §§4.1–4.3, Lemmas 4.3, 4.6, 4.10,
and Lemma 2.1(3)) with lightweight generality over heterogeneous shims `J : Fin k → ℕ` (specializing to
`fun _ => J₀`), general shifts `h : ℕ` (`h = N`, `h = N / g`, or `h = 1`), and arbitrary real energy
exponents `θ₀ : ℝ` (allowing `E_αβ = 0`):

1. **Section 1 (State Space `𝒮_D`, Weight `κ_J`, and Transfer Operator `T_D`)**:
   - `kappaJHetero`, `shimProd`, and the exact `D/d` pairing identity `padding_weight_identity_hetero`.
   - Finite class-decomposed state space `PhysState h P J A B₀` on `[A, 16 A] × [B₀, 2 B₀]`,
     weighted inner product `physWeightedInner`, weighted norm squared `physWeightedNormSq`.
   - Transfer operator `transferOpD` with explicit `D / d` normalization, `transferOpD_isSymmetric`,
     good-state diagonal projection `goodDiagOp`, and truncated self-adjoint operator `goodTransferOpD`.
2. **Section 2 (Bilinear Padding Transfer Identity — Lemma 4.6)**:
   - Off-diagonal minor-arc bilinear form `Q_Y_min_restricted` and absolute majorant `Q_Y_min_abs`.
   - Exact `z`-roughness unique-state embedding (`unique_active_tuple_of_rough`,
     `endpointVec_eq_sum_basepointIndicator`).
   - Exact padding identity `lemma46_exact_padding_identity`, padding-mass defect bound
     `one_sub_padMass_le`, and the full transfer estimate `lemma46_transfer_identity`.
3. **Section 3 (`L²` Norm Bound `(3.2)` & Endpoint `‖A_D^R F_D‖²` Bound — Lemma 4.3)**:
   - `endpoint_L2_norm_sq_le` (exact Eq. `(3.2)`).
   - Geometric `2R`-step support degree bound `lemma43_support_degree_le` and
     `endpoint_pow_norm_sq_le` (Lemma 4.3).
   - `per_dyadic_scale_spectral_bound` combining weighted spectral Hölder + polarization.
4. **Section 4 (Lemma 2.1(3) Anisotropic Grid Averaging Error Bound)**:
   - Combined Lipschitz + vertical boundary cell budget (`boundary_cells_budget_from_lipschitz`).
   - Subexponential vs. power saving (`subexp_mul_rpow_neg_le_log_rpow_neg`).
   - Full `2R`-step basepoint averaging error `≤ L^(-2 E R)` (`lemma21_root_average_error`)
     and one-sided `R = 1` error `≤ L^(-E)` (`lemma21_root_average_error_one_sided`).
5. **Section 5 (Good-State Truncation & Dyadic Collapse Bridge)**:
   - `transfer_sub_goodTransfer_eq`, `transfer_sub_goodTransfer_norm_le` (Lemma 4.10).
   - `minor_arc_collapse_from_moment`: combining Sections 2–4 with `sum_tildeVarpiHetero_le_six`
     and `dyadic_holder_collapse_of_theta0` to prove `‖Q_Y_min‖ ≤ C_out * X * Y * L^(θ₀ - E₀)`.
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace GoldbachE9

/-! ## Section 1: Heterogeneous-Shim State Space `𝒮_D`, Weight `κ_J`, and Transfer Operator `T_D` -/

section StateSpaceAndOperator

/-- Heterogeneous-shim `L²` weight `κ_J = ∏_i ((J i + 1)! / (V_i i)^(J i + 1))`. -/
noncomputable def kappaJHetero {k : ℕ} (J : Fin k → ℕ) (V_i : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, ((J i + 1).factorial : ℝ) / (V_i i) ^ (J i + 1)

/-- Heterogeneous shim divisor count `∏_i (J i + 1)`. -/
def shimProd {k : ℕ} (J : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, (J i + 1)

lemma shimProd_pos {k : ℕ} (J : Fin k → ℕ) : 0 < shimProd J :=
  Finset.prod_pos fun i _ => Nat.succ_pos (J i)

lemma shimProd_const (k J₀ : ℕ) : shimProd (fun _ : Fin k => J₀) = (J₀ + 1) ^ k := by
  unfold shimProd
  simp

lemma kappaJHetero_const (k J₀ : ℕ) (V_i : Fin k → ℝ) :
    kappaJHetero (fun _ : Fin k => J₀) V_i = kappaJ k J₀ (∏ i : Fin k, V_i i) := by
  unfold kappaJHetero kappaJ
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow, div_eq_mul_inv, inv_pow]

lemma kappaJHetero_pos {k : ℕ} (J : Fin k → ℕ) {V_i : Fin k → ℝ} (hV : ∀ i, 0 < V_i i) :
    0 < kappaJHetero J V_i :=
  Finset.prod_pos fun i _ => div_pos (by positivity) (pow_pos (hV i) _)

lemma kappaJHetero_nonneg {k : ℕ} (J : Fin k → ℕ) {V_i : Fin k → ℝ} (hV : ∀ i, 0 ≤ V_i i) :
    0 ≤ kappaJHetero J V_i :=
  Finset.prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hV i) _)

/-- Exact heterogeneous `D/d` padding normalization identity (§2.1, generalizing `padding_weight_identity`):
`(1/D) * (κ_J / ∏_i (J_i + 1)) * (1/V) * (D/d) = (1/V^2) * (∏_i (J_i)! / V_i^{J_i}) / d`. -/
theorem padding_weight_identity_hetero {k : ℕ} (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {D d : ℝ} (hD : D ≠ 0) (hd : d ≠ 0) (hV : (∏ i : Fin k, V_i i) ≠ 0) :
    (1 / D) * (kappaJHetero J V_i / (shimProd J : ℝ)) * (1 / (∏ i : Fin k, V_i i)) * (D / d) =
      (1 / (∏ i : Fin k, V_i i) ^ 2) *
        (∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / d := by
  have hVi_ne : ∀ i : Fin k, V_i i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp hV i (Finset.mem_univ i)
  have hratio :
      kappaJHetero J V_i / (shimProd J : ℝ) =
        (∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / (∏ i : Fin k, V_i i) := by
    unfold kappaJHetero shimProd
    rw [Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hfac : ((J i + 1).factorial : ℝ) = ((J i + 1 : ℕ) : ℝ) * ((J i).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hJ1 : ((J i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hVi : V_i i ≠ 0 := hVi_ne i
    rw [hfac, pow_succ]
    field_simp [hJ1, hVi]
  rw [hratio]
  field_simp [hD, hd, hV]

/-- Finite integer box `B = [A, 16 A] × [B₀, 2 B₀] ∩ ℤ²`. -/
noncomputable def physBox (A B₀ : ℝ) : Finset Vec2 :=
  (Finset.Icc ⌈A⌉ ⌊16 * A⌋) ×ˢ (Finset.Icc ⌈B₀⌉ ⌊2 * B₀⌋)

lemma mem_physBox_iff {A B₀ : ℝ} {u : Vec2} :
    u ∈ physBox A B₀ ↔
      A ≤ (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ 16 * A ∧ B₀ ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) ≤ 2 * B₀ := by
  unfold physBox
  simp only [Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor, and_assoc]

/-- Active unordered `(J i + 1)`-per-window prime-subset tuples `∏_i P_i^{(J i + 1)}`. -/
def activeTuples {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ) :
    Finset (Fin k → Finset ℕ) :=
  Fintype.piFinset fun i : Fin k => (P i).powersetCard (J i + 1)

/-- Auxiliary padding tuples `∏_i P_i^{(J i)}` (`J i` distinct primes per window). -/
def padTuples {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ) :
    Finset (Fin k → Finset ℕ) :=
  Fintype.piFinset fun i : Fin k => (P i).powersetCard (J i)

/-- Every physical vector `v` is `L_{κ(v)}`-primitive (`rev1` Lemma C(b)). -/
lemma IsPhysical.isLatticePrimitive {h : ℕ} [NeZero h] {v : Vec2} (hv : IsPhysical h v) :
    IsLatticePrimitive h (vecClass h v hv) v := by
  have hx : IsUnit (v.1 : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime v.1 h).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hv.2.1))
  have hmul : (v.1 : ZMod h) * (v.1 : ZMod h)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hx
  refine ⟨?_, ?_, ?_⟩
  · unfold classLattice vecClass
    calc (v.2 : ZMod h) = (v.2 : ZMod h) * ((v.1 : ZMod h) * (v.1 : ZMod h)⁻¹) := by
          rw [hmul, mul_one]
      _ = (v.2 : ZMod h) * (v.1 : ZMod h)⁻¹ * (v.1 : ZMod h) := by ring
  · intro h0
    have h1 := congrArg Prod.fst h0
    dsimp only at h1
    linarith [hv.2.2.2]
  · intro j u' _ heq
    have hdvd1 : j ∣ v.1 := ⟨u'.1, congrArg Prod.fst heq⟩
    have hdvd2 : j ∣ v.2 := ⟨u'.2, congrArg Prod.snd heq⟩
    have hg : j.natAbs ∣ Int.gcd v.1 v.2 :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd1) (Int.natAbs_dvd_natAbs.mpr hdvd2)
    rw [hv.1] at hg
    have habs1 : j.natAbs = 1 := Nat.eq_one_of_dvd_one hg
    rw [← Int.natCast_natAbs, habs1]
    norm_num

/-- Class-decomposed physical state space `𝒮_D` on `B = [A, 16 A] × [B₀, 2 B₀]`:
triples `(κ, u, c)` where `κ ∈ (ZMod h)ˣ`, `u ∈ L_κ ∩ B` is `L_κ`-primitive,
and `c ∈ ∏_i P_i^{(J i + 1)}` satisfies `tupleProd c ∣ u.1`. -/
noncomputable def physStateFinset {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ) :
    Finset ((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) :=
  ((Finset.univ : Finset (ZMod h)ˣ) ×ˢ (physBox A B₀ ×ˢ activeTuples P J)).filter fun s =>
    IsLatticePrimitive h (s.1 : ZMod h) s.2.1 ∧ ((tupleProd s.2.2 : ℕ) : ℤ) ∣ s.2.1.1

/-- Finite state type `𝒮_D` (subtype of `physStateFinset`, automatically `Fintype`). -/
abbrev PhysState {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ) :=
  { s // s ∈ physStateFinset h P J A B₀ }

/-- Scalar-weighted inner product `⟨f, g⟩_κ = κ * ⟨f, g⟩` on `ℋ_D = ℓ²(S, κ)`. -/
noncomputable def physWeightedInner {S : Type*} [Fintype S] (κ : ℝ)
    (f g : EuclideanSpace ℂ S) : ℂ :=
  (κ : ℂ) * inner ℂ f g

/-- Scalar-weighted squared norm `‖f‖_κ² = κ * ‖f‖² = κ * ∑ s, ‖f s‖²`. -/
noncomputable def physWeightedNormSq {S : Type*} [Fintype S] (κ : ℝ)
    (f : EuclideanSpace ℂ S) : ℝ :=
  κ * ‖f‖ ^ 2

lemma physWeightedInner_eq_sum {S : Type*} [Fintype S] (κ : ℝ) (f g : EuclideanSpace ℂ S) :
    physWeightedInner κ f g = (κ : ℂ) * ∑ s : S, starRingEnd ℂ (f s) * g s := by
  unfold physWeightedInner
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [RCLike.inner_apply, mul_comm]

lemma physWeightedNormSq_eq_sum {S : Type*} [Fintype S] (κ : ℝ) (f : EuclideanSpace ℂ S) :
    physWeightedNormSq κ f = κ * ∑ s : S, ‖f s‖ ^ 2 := by
  unfold physWeightedNormSq
  rw [EuclideanSpace.norm_sq_eq]

lemma physWeightedNormSq_nonneg {S : Type*} [Fintype S] {κ : ℝ} (hκ : 0 ≤ κ)
    (f : EuclideanSpace ℂ S) : 0 ≤ physWeightedNormSq κ f :=
  mul_nonneg hκ (sq_nonneg _)

lemma physWeightedInner_self {S : Type*} [Fintype S] (κ : ℝ) (f : EuclideanSpace ℂ S) :
    physWeightedInner κ f f = (physWeightedNormSq κ f : ℂ) := by
  unfold physWeightedInner physWeightedNormSq
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma sqrt_mul_norm_sq_eq_physWeightedNormSq {S : Type*} [Fintype S] {κ : ℝ} (hκ : 0 ≤ κ)
    (f : EuclideanSpace ℂ S) :
    (Real.sqrt κ * ‖f‖) ^ 2 = physWeightedNormSq κ f := by
  unfold physWeightedNormSq
  rw [mul_pow, Real.sq_sqrt hκ]

/-- Finite-dimensional linear operator on `EuclideanSpace ℂ S` defined by a complex kernel `K`. -/
noncomputable def kernelLinearMap {S : Type*} [Fintype S] (K : S → S → ℂ) :
    EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun f := WithLp.toLp 2 fun s => ∑ s' : S, K s s' * f s'
  map_add' f g := by
    ext s
    change ∑ s' : S, K s s' * (f s' + g s') =
      (∑ s' : S, K s s' * f s') + ∑ s' : S, K s s' * g s'
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ => by ring
  map_smul' c f := by
    ext s
    change ∑ s' : S, K s s' * (c * f s') = c * ∑ s' : S, K s s' * f s'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => by ring

lemma kernelLinearMap_apply {S : Type*} [Fintype S] (K : S → S → ℂ)
    (f : EuclideanSpace ℂ S) (s : S) :
    kernelLinearMap K f s = ∑ s' : S, K s s' * f s' := rfl

/-- A kernel operator `K` is self-adjoint (`IsSymmetric`) whenever `star (K s' s) = K s s'`. -/
theorem kernelLinearMap_isSymmetric {S : Type*} [Fintype S] {K : S → S → ℂ}
    (hK : ∀ s s' : S, starRingEnd ℂ (K s' s) = K s s') :
    (kernelLinearMap K).IsSymmetric := by
  intro f g
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hLHS : ∑ s : S, inner ℂ (kernelLinearMap K f s) (g s) =
      ∑ s : S, ∑ s' : S, starRingEnd ℂ (K s s') * starRingEnd ℂ (f s') * g s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.inner_apply, kernelLinearMap_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul]
    ring
  have hRHS : ∑ s' : S, inner ℂ (f s') (kernelLinearMap K g s') =
      ∑ s' : S, ∑ s : S, K s' s * starRingEnd ℂ (f s') * g s := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [RCLike.inner_apply, kernelLinearMap_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hK s' s]

/-- Diagonal real multiplication operator on `EuclideanSpace ℂ S` (e.g., good-state projection `G`). -/
noncomputable def realDiagOp {S : Type*} [Fintype S] (w : S → ℝ) :
    EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun f := WithLp.toLp 2 fun s => (w s : ℂ) * f s
  map_add' f g := by
    ext s
    change (w s : ℂ) * (f s + g s) = (w s : ℂ) * f s + (w s : ℂ) * g s
    ring
  map_smul' c f := by
    ext s
    change (w s : ℂ) * (c * f s) = c * ((w s : ℂ) * f s)
    ring

lemma realDiagOp_apply {S : Type*} [Fintype S] (w : S → ℝ) (f : EuclideanSpace ℂ S) (s : S) :
    realDiagOp w f s = (w s : ℂ) * f s := rfl

lemma realDiagOp_isSymmetric {S : Type*} [Fintype S] (w : S → ℝ) :
    (realDiagOp w).IsSymmetric := by
  intro f g
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, realDiagOp_apply, realDiagOp_apply,
    map_mul, Complex.conj_ofReal]
  ring

/-- Conjugating a self-adjoint operator by a self-adjoint operator (`G ∘ₗ T ∘ₗ G`) stays self-adjoint. -/
lemma comp_isSymmetric_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T G : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hG : G.IsSymmetric) :
    (G ∘ₗ T ∘ₗ G).IsSymmetric := by
  intro f g
  simp only [LinearMap.comp_apply]
  rw [hG (T (G f)) g, hT (G f) (G g), ← hG f (T (G g))]

/-- Good-state indicator projection `G : ℋ_D →ₗ[ℂ] ℋ_D`. -/
noncomputable def goodDiagOp {S : Type*} [Fintype S] (isGood : S → Prop) :
    EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S :=
  realDiagOp fun s => if isGood s then 1 else 0

lemma goodDiagOp_isSymmetric {S : Type*} [Fintype S] (isGood : S → Prop) :
    (goodDiagOp isGood).IsSymmetric :=
  realDiagOp_isSymmetric _

lemma goodDiagOp_apply {S : Type*} [Fintype S] (isGood : S → Prop)
    (f : EuclideanSpace ℂ S) (s : S) :
    goodDiagOp isGood f s = if isGood s then f s else 0 := by
  unfold goodDiagOp
  rw [realDiagOp_apply]
  split_ifs <;> simp

/-- Explicit matrix kernel of the physical transfer operator `T_D` with the dyadic `D / d` factor (§2.1):
for `s = (κ, u, c)` and `s' = (κ', u', c')`, vanishes if `κ ≠ κ'`, and otherwise sums over
`b_vec ∈ ∏_i c_i` and `a_vec ∈ ∏_i (P_i \ c_i)` with `d_tuple i = (c i).erase (b_vec i)`,
`d = tupleProd d_tuple ∈ [D, 2D)`, `c' i = insert (a_vec i) (d_tuple i)`, and `d * h ∣ det2 u u'`. -/
noncomputable def transferKernelD {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (s s' : PhysState h P J A B₀) : ℂ :=
  if s.val.1 ≠ s'.val.1 then 0
  else
    let u := s.val.2.1
    let c := s.val.2.2
    let u' := s'.val.2.1
    let c' := s'.val.2.2
    let V : ℝ := ∏ i : Fin k, V_i i
    ((1 / (shimProd J : ℝ) * (1 / V) : ℝ) : ℂ) *
      ∑ b_vec ∈ Fintype.piFinset c,
        let d_tuple : Fin k → Finset ℕ := fun i => (c i).erase (b_vec i)
        let d : ℕ := tupleProd d_tuple
        if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 u u' then
          ((D / (d : ℝ) : ℝ) : ℂ) *
            ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
              if c' = fun i => insert (a_vec i) (d_tuple i) then
                let a : ℕ := ∏ i : Fin k, a_vec i
                let b : ℕ := ∏ i : Fin k, b_vec i
                ((η_Y a * η_Y b : ℝ) : ℂ) *
                  H_min L_val A₀ Y ψ₁ (det2 u u' / ((d : ℤ) * (h : ℤ))) (a : ℤ) (b : ℤ)
              else 0
        else 0

/-- Physical transfer operator `T_D = ⨁_κ T_{D, κ}` on `ℋ_D = ℓ²(𝒮_D, κ_J)` with explicit `D/d`. -/
noncomputable def transferOpD {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) :
    EuclideanSpace ℂ (PhysState h P J A B₀) →ₗ[ℂ] EuclideanSpace ℂ (PhysState h P J A B₀) :=
  kernelLinearMap (transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁)

/-- Good-state truncated transfer operator `A_D = G T_D G`. -/
noncomputable def goodTransferOpD {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (isGood : PhysState h P J A B₀ → Prop) :
    EuclideanSpace ℂ (PhysState h P J A B₀) →ₗ[ℂ] EuclideanSpace ℂ (PhysState h P J A B₀) :=
  goodDiagOp isGood ∘ₗ transferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ ∘ₗ goodDiagOp isGood

/-- Every state in `physStateFinset` has `c i ⊆ P i` and `(c i).card = J i + 1`. -/
lemma physState_tuple_mem {k : ℕ} {h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {A B₀ : ℝ}
    (s : PhysState h P J A B₀) (i : Fin k) :
    s.val.2.2 i ⊆ P i ∧ (s.val.2.2 i).card = J i + 1 := by
  have hs := s.property
  unfold physStateFinset activeTuples at hs
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_powersetCard] at hs
  exact hs.1.2.2 i

/-- Auxiliary Finset swap identity for single-prime replacement in a window:
if `c ⊆ P`, `b ∈ c`, `a ∈ P \ c`, and `c' = insert a (c.erase b)`, then
`a ∈ c'`, `b ∈ P \ c'`, `c'.erase a = c.erase b`, and `insert b (c'.erase a) = c`. -/
private lemma window_swap_props {P c c' : Finset ℕ} {a b : ℕ}
    (hcP : c ⊆ P) (hb : b ∈ c) (ha : a ∈ P \ c) (hc' : c' = insert a (c.erase b)) :
    a ∈ c' ∧ b ∈ P \ c' ∧ c'.erase a = c.erase b ∧ insert b (c'.erase a) = c := by
  have haP : a ∈ P := (Finset.mem_sdiff.mp ha).1
  have hac : a ∉ c := (Finset.mem_sdiff.mp ha).2
  have hab : a ≠ b := fun h => hac (h ▸ hb)
  have ha_not_erase : a ∉ c.erase b := fun h => hac (Finset.mem_of_mem_erase h)
  have ha_c' : a ∈ c' := by rw [hc']; exact Finset.mem_insert_self a _
  have hb_not_c' : b ∉ c' := by
    rw [hc', Finset.mem_insert]
    rintro (rfl | h)
    · exact hab rfl
    · exact (Finset.mem_erase.mp h).1 rfl
  have herase : c'.erase a = c.erase b := by
    rw [hc', Finset.erase_insert ha_not_erase]
  have hins : insert b (c'.erase a) = c := by
    rw [herase, Finset.insert_erase hb]
  exact ⟨ha_c', Finset.mem_sdiff.mpr ⟨hcP hb, hb_not_c'⟩, herase, hins⟩

/-- Symmetry and real-valuedness of `transferKernelD`: `star (K s' s) = K s s'`
whenever `ψ₁` is even (via `H_min_symm` and `H_min_im_eq_zero`). -/
theorem transferKernelD_conj_symm {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) {ψ₁ : ℝ → ℝ}
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) (s s' : PhysState h P J A B₀) :
    starRingEnd ℂ (transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s' s) =
      transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s s' := by
  unfold transferKernelD
  by_cases hκ : s.val.1 = s'.val.1
  · have hκ' : ¬ s'.val.1 ≠ s.val.1 := not_not.mpr hκ.symm
    have hκ1 : ¬ s.val.1 ≠ s'.val.1 := not_not.mpr hκ
    simp only [hκ', hκ1, ↓reduceIte]
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    set u := s.val.2.1
    set c := s.val.2.2
    set u' := s'.val.2.1
    set c' := s'.val.2.2
    rw [map_sum]
    have hLHS_flat :
        ∑ a_vec ∈ Fintype.piFinset c',
          starRingEnd ℂ
            (if D ≤ (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) ∧
                (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) < 2 * D ∧
                ((tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u' u then
              ((D / (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) : ℝ) : ℂ) *
                ∑ b_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c' i),
                  if c = fun i => insert (b_vec i) ((c' i).erase (a_vec i)) then
                    ((η_Y (∏ i, b_vec i) * η_Y (∏ i, a_vec i) : ℝ) : ℂ) *
                      H_min L_val A₀ Y ψ₁
                        (det2 u' u / ((tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ) * (h : ℤ)))
                        ((∏ i, b_vec i : ℕ) : ℤ) ((∏ i, a_vec i : ℕ) : ℤ)
                  else 0
            else 0) =
        ∑ p ∈ (Fintype.piFinset c' ×ˢ Fintype.piFinset (fun i : Fin k => P i \ c' i)).filter
            (fun p =>
              c = (fun i => insert (p.2 i) ((c' i).erase (p.1 i))) ∧
              D ≤ (tupleProd (fun i => (c' i).erase (p.1 i)) : ℝ) ∧
              (tupleProd (fun i => (c' i).erase (p.1 i)) : ℝ) < 2 * D ∧
              ((tupleProd (fun i => (c' i).erase (p.1 i)) : ℤ) * (h : ℤ)) ∣ det2 u' u),
          ((D / (tupleProd (fun i => (c' i).erase (p.1 i)) : ℝ) : ℝ) : ℂ) *
            (((η_Y (∏ i, p.2 i) * η_Y (∏ i, p.1 i) : ℝ) : ℂ) *
              starRingEnd ℂ (H_min L_val A₀ Y ψ₁
                (det2 u' u / ((tupleProd (fun i => (c' i).erase (p.1 i)) : ℤ) * (h : ℤ)))
                ((∏ i, p.2 i : ℕ) : ℤ) ((∏ i, p.1 i : ℕ) : ℤ))) := by
      rw [Finset.sum_filter, Finset.sum_product]
      dsimp only
      refine Finset.sum_congr rfl fun a_vec _ => ?_
      by_cases hcond :
          D ≤ (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) ∧
          (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) < 2 * D ∧
          ((tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u' u
      · conv_lhs => simp only [hcond, and_self, ↓reduceIte]
        rw [map_mul, Complex.conj_ofReal, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b_vec _ => ?_
        by_cases hc_eq : c = fun i => insert (b_vec i) ((c' i).erase (a_vec i))
        · simp only [hc_eq, hcond, and_self, ↓reduceIte, map_mul, Complex.conj_ofReal]
        · simp only [hc_eq, false_and, ↓reduceIte, map_zero, mul_zero]
      · conv_lhs => simp only [eq_false hcond, ↓reduceIte]
        rw [map_zero]
        symm
        refine Finset.sum_eq_zero fun b_vec _ => ?_
        have hfalse : ¬ ((c = fun i => insert (b_vec i) ((c' i).erase (a_vec i))) ∧
            D ≤ (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) ∧
            (tupleProd (fun i => (c' i).erase (a_vec i)) : ℝ) < 2 * D ∧
            ((tupleProd (fun i => (c' i).erase (a_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u' u) :=
          fun h => hcond h.2
        simp only [hfalse, ↓reduceIte]
    have hRHS_flat :
        ∑ b_vec ∈ Fintype.piFinset c,
          (if D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
              (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
              ((tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u u' then
            ((D / (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) : ℝ) : ℂ) *
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c i),
                if c' = fun i => insert (a_vec i) ((c i).erase (b_vec i)) then
                  ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                    H_min L_val A₀ Y ψ₁
                      (det2 u u' / ((tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) * (h : ℤ)))
                      ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                else 0
          else 0) =
        ∑ q ∈ (Fintype.piFinset c ×ˢ Fintype.piFinset (fun i : Fin k => P i \ c i)).filter
            (fun q =>
              c' = (fun i => insert (q.2 i) ((c i).erase (q.1 i))) ∧
              D ≤ (tupleProd (fun i => (c i).erase (q.1 i)) : ℝ) ∧
              (tupleProd (fun i => (c i).erase (q.1 i)) : ℝ) < 2 * D ∧
              ((tupleProd (fun i => (c i).erase (q.1 i)) : ℤ) * (h : ℤ)) ∣ det2 u u'),
          ((D / (tupleProd (fun i => (c i).erase (q.1 i)) : ℝ) : ℝ) : ℂ) *
            (((η_Y (∏ i, q.2 i) * η_Y (∏ i, q.1 i) : ℝ) : ℂ) *
              H_min L_val A₀ Y ψ₁
                (det2 u u' / ((tupleProd (fun i => (c i).erase (q.1 i)) : ℤ) * (h : ℤ)))
                ((∏ i, q.2 i : ℕ) : ℤ) ((∏ i, q.1 i : ℕ) : ℤ)) := by
      rw [Finset.sum_filter, Finset.sum_product]
      dsimp only
      refine Finset.sum_congr rfl fun b_vec _ => ?_
      by_cases hcond :
          D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
          (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
          ((tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u u'
      · conv_lhs => simp only [hcond, and_self, ↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a_vec _ => ?_
        by_cases hc'_eq : c' = fun i => insert (a_vec i) ((c i).erase (b_vec i))
        · simp only [hc'_eq, hcond, and_self, ↓reduceIte]
        · simp only [hc'_eq, false_and, ↓reduceIte, mul_zero]
      · conv_lhs => simp only [eq_false hcond, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a_vec _ => ?_
        have hfalse : ¬ ((c' = fun i => insert (a_vec i) ((c i).erase (b_vec i))) ∧
            D ≤ (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) ∧
            (tupleProd (fun i => (c i).erase (b_vec i)) : ℝ) < 2 * D ∧
            ((tupleProd (fun i => (c i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣ det2 u u') :=
          fun h => hcond h.2
        simp only [hfalse, ↓reduceIte]
    rw [hLHS_flat, hRHS_flat]
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨a_vec, b_vec⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Prod.swap_prod_mk] at hp ⊢
      rcases hp with ⟨⟨ha, hb⟩, hc_eq, hD_lo, hD_hi, hdvd⟩
      have hsw : ∀ i, b_vec i ∈ c i ∧ a_vec i ∈ P i \ c i ∧
          (c i).erase (b_vec i) = (c' i).erase (a_vec i) ∧
          insert (a_vec i) ((c i).erase (b_vec i)) = c' i := fun i =>
        window_swap_props (physState_tuple_mem s' i).1 (ha i) (hb i) (congrFun hc_eq i)
      have herase_fun : (fun i => (c i).erase (b_vec i)) = (fun i => (c' i).erase (a_vec i)) :=
        funext fun i => (hsw i).2.2.1
      refine ⟨⟨fun i => (hsw i).1, fun i => (hsw i).2.1⟩,
        funext fun i => ((hsw i).2.2.2).symm, ?_, ?_, ?_⟩
      · rwa [herase_fun]
      · rwa [herase_fun]
      · rw [herase_fun, det2_antisymm u u']
        exact dvd_neg.mpr hdvd
    · rintro ⟨b_vec, a_vec⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Prod.swap_prod_mk] at hq ⊢
      rcases hq with ⟨⟨hb, ha⟩, hc'_eq, hD_lo, hD_hi, hdvd⟩
      have hsw : ∀ i, a_vec i ∈ c' i ∧ b_vec i ∈ P i \ c' i ∧
          (c' i).erase (a_vec i) = (c i).erase (b_vec i) ∧
          insert (b_vec i) ((c' i).erase (a_vec i)) = c i := fun i =>
        window_swap_props (physState_tuple_mem s i).1 (hb i) (ha i) (congrFun hc'_eq i)
      have herase_fun : (fun i => (c' i).erase (a_vec i)) = (fun i => (c i).erase (b_vec i)) :=
        funext fun i => (hsw i).2.2.1
      refine ⟨⟨fun i => (hsw i).1, fun i => (hsw i).2.1⟩,
        funext fun i => ((hsw i).2.2.2).symm, ?_, ?_, ?_⟩
      · rwa [herase_fun]
      · rwa [herase_fun]
      · rw [herase_fun, det2_antisymm u' u]
        exact dvd_neg.mpr hdvd
    · rintro ⟨a_vec, b_vec⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Prod.swap_prod_mk] at hp ⊢
      rcases hp with ⟨⟨ha, hb⟩, hc_eq, _, _, hdvd⟩
      have herase_fun : (fun i => (c i).erase (b_vec i)) = (fun i => (c' i).erase (a_vec i)) :=
        funext fun i => (window_swap_props (physState_tuple_mem s' i).1 (ha i) (hb i)
          (congrFun hc_eq i)).2.2.1
      rw [herase_fun]
      set d := tupleProd (fun i => (c' i).erase (a_vec i))
      have hH_conj :
          starRingEnd ℂ (H_min L_val A₀ Y ψ₁ (det2 u' u / ((d : ℤ) * (h : ℤ)))
            ((∏ i, b_vec i : ℕ) : ℤ) ((∏ i, a_vec i : ℕ) : ℤ)) =
          H_min L_val A₀ Y ψ₁ (det2 u' u / ((d : ℤ) * (h : ℤ)))
            ((∏ i, b_vec i : ℕ) : ℤ) ((∏ i, a_vec i : ℕ) : ℤ) :=
        Complex.conj_eq_iff_im.mpr (H_min_im_eq_zero _ _ _ _ _ _ _)
      have hdiv_neg :
          det2 u' u / ((d : ℤ) * (h : ℤ)) = -(det2 u u' / ((d : ℤ) * (h : ℤ))) := by
        rw [det2_antisymm u' u]
        exact Int.neg_ediv_of_dvd (dvd_neg.mp (by rwa [← det2_antisymm u' u]))
      rw [hH_conj, hdiv_neg, H_min_symm hψ_even, mul_comm (η_Y (∏ i, b_vec i))]
  · have hκ' : s'.val.1 ≠ s.val.1 := Ne.symm hκ
    simp only [hκ', hκ, ne_eq, not_false_eq_true, ↓reduceIte, map_zero]

/-- **Self-adjointness of `transferOpD`**: whenever `ψ₁` is even, `T_D` is self-adjoint on
`ℋ_D = ℓ²(𝒮_D, κ_J)` (equivalently on `EuclideanSpace ℂ (PhysState h P J A B₀)`). -/
theorem transferOpD_isSymmetric {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) {ψ₁ : ℝ → ℝ}
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) :
    (transferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁).IsSymmetric :=
  kernelLinearMap_isSymmetric (transferKernelD_conj_symm h P J A B₀ V_i L_val A₀ Y D η_Y hψ_even)

/-- **Self-adjointness of `goodTransferOpD`** (`A_D = G T_D G`). -/
theorem goodTransferOpD_isSymmetric {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) {ψ₁ : ℝ → ℝ}
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (isGood : PhysState h P J A B₀ → Prop) :
    (goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood).IsSymmetric :=
  comp_isSymmetric_conj (transferOpD_isSymmetric h P J A B₀ V_i L_val A₀ Y D η_Y hψ_even)
    (goodDiagOp_isSymmetric isGood)

end StateSpaceAndOperator

/-! ## Section 2: Bilinear Padding Transfer Identity (Lemma 4.6) & Unique-State Embedding -/

section PaddingTransfer

/-- Prime factors of `tupleProd c` when `P i` are prime windows. -/
private lemma tupleProd_pos_of_mem {k : ℕ} {P : Fin k → Finset ℕ} {m : Fin k → ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {c : Fin k → Finset ℕ} (hc : c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (m i))) :
    0 < tupleProd c := by
  unfold tupleProd
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun p hp => ?_
  have hsub : c i ⊆ P i := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc i)).1
  exact (hP_prime i p (hsub hp)).pos

private lemma tupleProd_isSmooth {k : ℕ} {P : Fin k → Finset ℕ} {m : Fin k → ℕ} {z : ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime) (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    {c : Fin k → Finset ℕ} (hc : c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (m i))) :
    isSmooth z (tupleProd c) := by
  refine ⟨tupleProd_pos_of_mem hP_prime hc, fun p hp hdvd => ?_⟩
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hi
  have hsub : c i ⊆ P i := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc i)).1
  have hqP : q ∈ P i := hsub hq
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP_prime i q hqP)).mp hpq
  exact heq ▸ hP_le_z i q hqP

private lemma tupleProd_coprime_of_forall {k : ℕ} {n : ℕ} {c : Fin k → Finset ℕ}
    (hcop : ∀ i, ∀ p ∈ c i, Nat.Coprime p n) :
    Nat.Coprime (tupleProd c) n := by
  unfold tupleProd
  exact Nat.coprime_prod_left_iff.mpr fun i _ =>
    Nat.coprime_prod_left_iff.mpr fun p hp => hcop i p hp

private lemma tupleProd_inj_of_disjoint {k : ℕ} {P : Fin k → Finset ℕ} {m : Fin k → ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {c c' : Fin k → Finset ℕ}
    (hc : c ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (m i)))
    (hc' : c' ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (m i)))
    (hdvd : tupleProd c ∣ tupleProd c') :
    c = c' := by
  funext i
  have hsub : ∀ j, c j ⊆ P j ∧ (c j).card = m j := fun j =>
    Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc j)
  have hsub' : ∀ j, c' j ⊆ P j ∧ (c' j).card = m j := fun j =>
    Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc' j)
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [(hsub i).2, (hsub' i).2])
  intro p hp
  have hp_prime : p.Prime := hP_prime i p ((hsub i).1 hp)
  have hp_dvd : p ∣ tupleProd c' :=
    dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) hdvd
  obtain ⟨j, _, hj⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
  obtain ⟨q, hq, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hj
  have hqP : q ∈ P j := (hsub' j).1 hq
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime (hP_prime j q hqP)).mp hpq
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj i j hne) ((hsub i).1 hp) (heq ▸ hqP)
  subst hij
  exact heq ▸ hq

/-- **Exact `z`-roughness unique-state lemma**: if `v₁ = tupleProd c * m` with `m` `z`-rough and
every window prime `≤ z` across pairwise disjoint windows `P i`, then ANY `c' ∈ activeTuples P J`
satisfying `tupleProd c' ∣ v₁` must equal `c`, and `v₁ / tupleProd c' = m`. -/
theorem unique_active_tuple_of_rough {k z : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    {c c' : Fin k → Finset ℕ} {m : ℕ}
    (hc : c ∈ activeTuples P J) (hc' : c' ∈ activeTuples P J)
    (hm : isRough z m)
    (hdvd : tupleProd c' ∣ tupleProd c * m) :
    c' = c ∧ (tupleProd c * m) / tupleProd c' = m := by
  have hc'_sm : isSmooth z (tupleProd c') := tupleProd_isSmooth hP_prime hP_le_z hc'
  have hc_sm : isSmooth z (tupleProd c) := tupleProd_isSmooth hP_prime hP_le_z hc
  have hcop : Nat.Coprime (tupleProd c') m := isSmooth_coprime_isRough hc'_sm hm
  have hc'_dvd_c : tupleProd c' ∣ tupleProd c := hcop.dvd_of_dvd_mul_right hdvd
  have hcc' : c' = c := tupleProd_inj_of_disjoint hP_prime hP_disj hc' hc hc'_dvd_c
  subst hcc'
  have huniq := unique_active_divisor_of_rough hc'_sm hc'_sm hm hm (rfl : tupleProd c' * m = tupleProd c' * m)
  exact ⟨rfl, by rw [Nat.mul_div_cancel_left m (tupleProd_pos_of_mem hP_prime hc')]⟩

/-- Endpoint function `F_D(κ, v, c) = conj(α(v₁/c)) * β(v₂)` supported on physical vectors `v`
whose class matches `κ` (`rev1` §4.2). -/
noncomputable def endpointVec {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (α β : ℕ → ℂ) : EuclideanSpace ℂ (PhysState h P J A B₀) :=
  WithLp.toLp 2 fun s =>
    if hv : IsPhysical h s.val.2.1 then
      if s.val.1 = (vecClass_isUnit hv).unit then
        starRingEnd ℂ (α (s.val.2.1.1.natAbs / tupleProd s.val.2.2)) * β s.val.2.1.2.natAbs
      else 0
    else 0

lemma endpointVec_apply {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (α β : ℕ → ℂ) (s : PhysState h P J A B₀) :
    endpointVec h P J A B₀ α β s =
      if hv : IsPhysical h s.val.2.1 then
        if s.val.1 = (vecClass_isUnit hv).unit then
          starRingEnd ℂ (α (s.val.2.1.1.natAbs / tupleProd s.val.2.2)) * β s.val.2.1.2.natAbs
        else 0
      else 0 := rfl

/-- Indicator vector `u_v ∈ ℋ_D` of all states `(κ(v), v, c)` attached to a physical vector `v`. -/
noncomputable def basepointIndicator {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (v : Vec2) : EuclideanSpace ℂ (PhysState h P J A B₀) :=
  WithLp.toLp 2 fun s =>
    if hv : IsPhysical h v then
      if s.val.1 = (vecClass_isUnit hv).unit ∧ s.val.2.1 = v then 1 else 0
    else 0

lemma basepointIndicator_apply {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (v : Vec2) (s : PhysState h P J A B₀) :
    basepointIndicator h P J A B₀ v s =
      if hv : IsPhysical h v then
        if s.val.1 = (vecClass_isUnit hv).unit ∧ s.val.2.1 = v then 1 else 0
      else 0 := rfl

/-- Physical vectors in the box `physBox A B₀`. -/
noncomputable def physVecsInBox (h : ℕ) (A B₀ : ℝ) : Finset Vec2 :=
  (physBox A B₀).filter (IsPhysical h)

/-- Unique-state scalar value `f_val(v)` attached to a physical vector `v` in `supp f_D`:
the value of `endpointVec` at the unique active divisor `c` of `v.1` (if any), else `0`. -/
noncomputable def endpointVecScalar {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (α β : ℕ → ℂ) (v : Vec2) : ℂ :=
  if hEx : ∃ c ∈ activeTuples P J,
      ((tupleProd c : ℕ) : ℤ) ∣ v.1 ∧ α (v.1.natAbs / tupleProd c) ≠ 0 then
    starRingEnd ℂ (α (v.1.natAbs / tupleProd hEx.choose)) * β v.2.natAbs
  else 0

/-- **Exact Unique-State Decomposition (`final-paper.md` §3.1)**:
when `α` is supported on `z`-rough integers and every active prime is `≤ z` across pairwise disjoint
windows, `f_D = ∑ v ∈ physVecsInBox h A B₀, endpointVecScalar h P J α β v • basepointIndicator v`
holds EXACTLY in `ℋ_D = ℓ²(𝒮_D, κ_J)` with ZERO extra `κ_J` factor! -/
theorem endpointVec_eq_sum_basepointIndicator {k z : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    (α β : ℕ → ℂ) (hα_rough : ∀ m, α m ≠ 0 → isRough z m) :
    endpointVec h P J A B₀ α β =
      ∑ v ∈ physVecsInBox h A B₀,
        endpointVecScalar h P J α β v • basepointIndicator h P J A B₀ v := by
  ext s
  have hs := s.property
  unfold physStateFinset at hs
  simp only [Finset.mem_filter, Finset.mem_product] at hs
  rcases hs with ⟨⟨_, hu_box, hc_act⟩, _, hc_dvd⟩
  rw [endpointVec_apply]
  have hsum_eval :
      (∑ v ∈ physVecsInBox h A B₀,
          endpointVecScalar h P J α β v • basepointIndicator h P J A B₀ v) s =
        ∑ v ∈ physVecsInBox h A B₀,
          endpointVecScalar h P J α β v * basepointIndicator h P J A B₀ v s := by
    change (WithLp.ofLp (∑ v ∈ physVecsInBox h A B₀,
      endpointVecScalar h P J α β v • basepointIndicator h P J A B₀ v)) s = _
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum_eval]
  by_cases hv : IsPhysical h s.val.2.1
  · simp only [hv, ↓reduceDIte]
    have hu_mem : s.val.2.1 ∈ physVecsInBox h A B₀ := Finset.mem_filter.mpr ⟨hu_box, hv⟩
    rw [Finset.sum_eq_single s.val.2.1]
    · rw [basepointIndicator_apply]
      simp only [hv, ↓reduceDIte]
      by_cases hκ : s.val.1 = (vecClass_isUnit hv).unit
      · simp only [hκ, and_self, ↓reduceIte, mul_one]
        unfold endpointVecScalar
        have hc_dvd_nat : tupleProd s.val.2.2 ∣ s.val.2.1.1.natAbs := by
          have h1 := Int.natAbs_dvd_natAbs.mpr hc_dvd
          simpa using h1
        by_cases hEx : ∃ c₀ ∈ activeTuples P J,
            ((tupleProd c₀ : ℕ) : ℤ) ∣ s.val.2.1.1 ∧ α (s.val.2.1.1.natAbs / tupleProd c₀) ≠ 0
        · simp only [hEx, ↓reduceDIte]
          rcases hEx.choose_spec with ⟨hc0_act, hc0_dvd, hα0_ne⟩
          have hc0_dvd_nat : tupleProd hEx.choose ∣ s.val.2.1.1.natAbs := by
            have h1 := Int.natAbs_dvd_natAbs.mpr hc0_dvd
            simpa using h1
          have hm0_rough : isRough z (s.val.2.1.1.natAbs / tupleProd hEx.choose) := hα_rough _ hα0_ne
          have hmul : tupleProd hEx.choose * (s.val.2.1.1.natAbs / tupleProd hEx.choose) =
              s.val.2.1.1.natAbs :=
            Nat.mul_div_cancel' hc0_dvd_nat
          have hc_eq : s.val.2.2 = hEx.choose :=
            (unique_active_tuple_of_rough hP_prime hP_disj hP_le_z hc0_act hc_act hm0_rough
              (hmul.symm ▸ hc_dvd_nat)).1
          rw [hc_eq]
        · simp only [hEx, ↓reduceDIte]
          have hα0 : α (s.val.2.1.1.natAbs / tupleProd s.val.2.2) = 0 := by
            by_contra hne
            exact hEx ⟨s.val.2.2, hc_act, hc_dvd, hne⟩
          rw [hα0, map_zero, zero_mul]
      · simp only [hκ, false_and, ↓reduceIte, mul_zero]
    · intro v _ hvu
      rw [basepointIndicator_apply]
      split_ifs with hv' hcond
      · exact absurd hcond.2.symm hvu
      · simp
      · simp
    · intro hnot
      exact absurd hu_mem hnot
  · simp only [hv, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun v hv_mem => ?_
    have hv' : IsPhysical h v := (Finset.mem_filter.mp hv_mem).2
    rw [basepointIndicator_apply]
    simp only [hv', ↓reduceDIte]
    split_ifs with hcond
    · exact absurd (hcond.2 ▸ hv') hv
    · simp

lemma endpointVecScalar_norm_le {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    {α β : ℕ → ℂ} {M_sup : ℝ} (hM_nonneg : 0 ≤ M_sup)
    (hbound : ∀ m s : ℕ, ‖α m‖ * ‖β s‖ ≤ M_sup) (v : Vec2) :
    ‖endpointVecScalar h P J α β v‖ ≤ M_sup := by
  unfold endpointVecScalar
  split_ifs with hEx
  · rw [norm_mul, RCLike.norm_conj]
    exact hbound _ _
  · simpa using hM_nonneg

/-- Restricted off-diagonal minor-arc bilinear form `Q_Y^{min}` (`rev1` Eq. `(4.1)`), summed over
active prime-window tuples `a_vec, b_vec ∈ ∏_i P_i` with `(a, b) = (b, s) = (a, n) = 1`, `h ∣ t`, `t ≠ 0`. -/
noncomputable def Q_Y_min_restricted {k : ℕ} (h : ℕ)
    (P : Fin k → Finset ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ) : ℂ :=
  let V : ℝ := ∏ i : Fin k, V_i i
  ((1 / V ^ 2 : ℝ) : ℂ) *
    ∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
      let a : ℕ := ∏ i : Fin k, a_vec i
      let b : ℕ := ∏ i : Fin k, b_vec i
      if Nat.Coprime a b then
        ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
          let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
          if Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0 then
            ((η_Y a * η_Y b : ℝ) : ℂ) *
              (α₁ m * starRingEnd ℂ (α₂ r) * β₁ n * starRingEnd ℂ (β₂ s)) *
              H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)
          else 0
      else 0

/-- Absolute majorant `Q_Y^{min,abs}` of `Q_Y_min_restricted`. -/
noncomputable def Q_Y_min_abs {k : ℕ} (h : ℕ)
    (P : Fin k → Finset ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ) : ℝ :=
  let V : ℝ := ∏ i : Fin k, V_i i
  (1 / V ^ 2) *
    ∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
      let a : ℕ := ∏ i : Fin k, a_vec i
      let b : ℕ := ∏ i : Fin k, b_vec i
      if Nat.Coprime a b then
        ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
          let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
          if Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0 then
            |η_Y a * η_Y b| *
              (‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖) *
              ‖H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)‖
          else 0
      else 0

/-- Auxiliary padding mass `M_pad(m_bad) = (∏_i (J_i)! / V_i^{J_i}) * ∑_{(d, m_bad)=1} 1 / d`. -/
noncomputable def padMass {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (V_i : Fin k → ℝ) (m_bad : ℕ) : ℝ :=
  (∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) *
    ∑ d_t ∈ (padTuples P J).filter (fun d_t => Nat.Coprime (tupleProd d_t) m_bad),
      (1 : ℝ) / (tupleProd d_t : ℝ)

/-- Elementary distinct-tuple defect bound:
`(∑_{a ∈ Q} f a)^m - m! * ∑_{s ∈ Q.powersetCard m} ∏_{a ∈ s} f a ≤ (m.choose 2) * (∑ f^2) * (∑ f)^(m - 2)`. -/
lemma pow_sub_factorial_mul_sum_powersetCard_le {α : Type*} [DecidableEq α]
    (Q : Finset α) (f : α → ℝ) (hf : ∀ a ∈ Q, 0 ≤ f a) (m : ℕ) :
    (∑ a ∈ Q, f a) ^ m - (m.factorial : ℝ) * ∑ s ∈ Q.powersetCard m, (∏ a ∈ s, f a) ≤
      ((Nat.choose m 2 : ℕ) : ℝ) * (∑ a ∈ Q, f a ^ 2) * (∑ a ∈ Q, f a) ^ (m - 2) := by
  set S : ℝ := ∑ a ∈ Q, f a
  set S₂ : ℝ := ∑ a ∈ Q, f a ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  induction m with
  | zero =>
    simp
  | succ m ih =>
    -- Exact recurrence from `Q.powersetCard (m + 1)`.
    have hstep_eq :
        ((m + 1).factorial : ℝ) * ∑ s ∈ Q.powersetCard (m + 1), (∏ a ∈ s, f a) =
          (m.factorial : ℝ) * ∑ a ∈ Q, f a * ∑ t ∈ (Q.erase a).powersetCard m, (∏ b ∈ t, f b) := by
      have hfac : ((m + 1).factorial : ℝ) = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, mul_assoc]
      congr 1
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
        ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨s, a⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
        rcases hx with ⟨⟨hsQ, hscard⟩, has⟩
        refine ⟨hsQ has, ?_, ?_⟩
        · intro b hb; rw [Finset.mem_erase] at hb ⊢; exact ⟨hb.1, hsQ hb.2⟩
        · rw [Finset.card_erase_of_mem has, hscard]; omega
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
    cases m with
    | zero =>
      -- `m + 1 = 1`: exact equality `S - ∑ f = 0`.
      have h1 : ∑ s ∈ Q.powersetCard 1, (∏ a ∈ s, f a) = S := by
        rw [Finset.powersetCard_one, Finset.sum_map]
        simp [S]
      rw [h1]
      simp [S]
    | succ r =>
      -- Now `m = r + 1 ≥ 1`, so `m + 1 = r + 2`.
      -- Bound `S * E (r + 1) - E (r + 2) ≤ (r + 1) * S₂ * S ^ r`.
      have hdiff_one : ∀ a ∈ Q,
          ∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b) -
            ∑ t ∈ (Q.erase a).powersetCard (r + 1), (∏ b ∈ t, f b) =
          f a * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b) := by
        intro a ha
        have hsub : (Q.erase a).powersetCard (r + 1) ⊆ Q.powersetCard (r + 1) :=
          Finset.powersetCard_mono (Finset.erase_subset a Q)
        rw [← Finset.sum_sdiff hsub]
        have hcancel :
            (∑ t ∈ Q.powersetCard (r + 1) \ (Q.erase a).powersetCard (r + 1), ∏ b ∈ t, f b) +
              (∑ t ∈ (Q.erase a).powersetCard (r + 1), ∏ b ∈ t, f b) -
              (∑ t ∈ (Q.erase a).powersetCard (r + 1), ∏ b ∈ t, f b) =
            ∑ t ∈ Q.powersetCard (r + 1) \ (Q.erase a).powersetCard (r + 1), ∏ b ∈ t, f b := by ring
        rw [hcancel, Finset.mul_sum]
        refine Finset.sum_nbij' (fun t => t.erase a) (fun u => insert a u) ?_ ?_ ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_sdiff, Finset.mem_powersetCard] at ht ⊢
          rcases ht with ⟨⟨htQ, htcard⟩, hnot⟩
          have hat : a ∈ t := by
            by_contra hna
            apply hnot
            refine ⟨fun b hb => Finset.mem_erase.mpr ⟨fun hba => hna (hba ▸ hb), htQ hb⟩, htcard⟩
          refine ⟨fun b hb => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1,
            htQ (Finset.mem_of_mem_erase hb)⟩, ?_⟩
          rw [Finset.card_erase_of_mem hat, htcard]; omega
        · intro u hu
          simp only [Finset.mem_sdiff, Finset.mem_powersetCard] at hu ⊢
          rcases hu with ⟨huQ, hucard⟩
          have hau : a ∉ u := fun h => (Finset.mem_erase.mp (huQ h)).1 rfl
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hbu
            · exact ha
            · exact (Finset.mem_erase.mp (huQ hbu)).2
          · rw [Finset.card_insert_of_notMem hau, hucard]
          · intro hsub'
            exact (Finset.mem_erase.mp (hsub'.1 (Finset.mem_insert_self a u))).1 rfl
        · intro t ht
          simp only [Finset.mem_sdiff, Finset.mem_powersetCard] at ht
          have hat : a ∈ t := by
            by_contra hna
            apply ht.2
            exact ⟨fun b hb => Finset.mem_erase.mpr ⟨fun hba => hna (hba ▸ hb), ht.1.1 hb⟩, ht.1.2⟩
          exact Finset.insert_erase hat
        · intro u hu
          have hau : a ∉ u := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hu).1 h)).1 rfl
          exact Finset.erase_insert hau
        · intro t ht
          simp only [Finset.mem_sdiff, Finset.mem_powersetCard] at ht
          have hat : a ∈ t := by
            by_contra hna
            apply ht.2
            exact ⟨fun b hb => Finset.mem_erase.mpr ⟨fun hba => hna (hba ▸ hb), ht.1.1 hb⟩, ht.1.2⟩
          exact (Finset.mul_prod_erase t f hat).symm
      have hstep_gap :
          S * (((r + 1).factorial : ℝ) * ∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b)) -
            (((r + 2).factorial : ℝ) * ∑ s ∈ Q.powersetCard (r + 2), (∏ a ∈ s, f a)) ≤
          ((r + 1 : ℕ) : ℝ) * S₂ * S ^ r := by
        rw [hstep_eq]
        have hrew :
            S * (((r + 1).factorial : ℝ) * ∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b)) -
              ((r + 1).factorial : ℝ) * ∑ a ∈ Q, f a * ∑ t ∈ (Q.erase a).powersetCard (r + 1), (∏ b ∈ t, f b) =
            ((r + 1).factorial : ℝ) *
              ∑ a ∈ Q, f a * (∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b) -
                ∑ t ∈ (Q.erase a).powersetCard (r + 1), (∏ b ∈ t, f b)) := by
          have h1 : S * (((r + 1).factorial : ℝ) * ∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b)) =
              ((r + 1).factorial : ℝ) *
                ∑ a ∈ Q, f a * ∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b) := by
            rw [← Finset.sum_mul]
            dsimp only [S]
            ring
          rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hrew]
        have hsub_eq :
            ∑ a ∈ Q, f a * (∑ t ∈ Q.powersetCard (r + 1), (∏ b ∈ t, f b) -
                ∑ t ∈ (Q.erase a).powersetCard (r + 1), (∏ b ∈ t, f b)) =
            ∑ a ∈ Q, f a ^ 2 * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [hdiff_one a ha]; ring
        rw [hsub_eq]
        have hfac_r : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hle_sum :
            (r.factorial : ℝ) * ∑ a ∈ Q, f a ^ 2 * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b) ≤
              S₂ * S ^ r := by
          rw [Finset.mul_sum]
          calc ∑ a ∈ Q, (r.factorial : ℝ) * (f a ^ 2 * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b))
              ≤ ∑ a ∈ Q, f a ^ 2 * ((r.factorial : ℝ) * ∑ u ∈ Q.powersetCard r, (∏ b ∈ u, f b)) := by
                refine Finset.sum_le_sum fun a _ => ?_
                have hmono : ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b) ≤
                    ∑ u ∈ Q.powersetCard r, (∏ b ∈ u, f b) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.powersetCard_mono (Finset.erase_subset a Q))
                    (fun u hu _ => Finset.prod_nonneg fun b hb =>
                      hf b ((Finset.mem_powersetCard.mp hu).1 hb))
                have hnn : 0 ≤ (r.factorial : ℝ) * f a ^ 2 := by positivity
                calc (r.factorial : ℝ) * (f a ^ 2 * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b))
                    = ((r.factorial : ℝ) * f a ^ 2) * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b) := by ring
                  _ ≤ ((r.factorial : ℝ) * f a ^ 2) * ∑ u ∈ Q.powersetCard r, (∏ b ∈ u, f b) :=
                      mul_le_mul_of_nonneg_left hmono hnn
                  _ = f a ^ 2 * ((r.factorial : ℝ) * ∑ u ∈ Q.powersetCard r, (∏ b ∈ u, f b)) := by ring
            _ ≤ ∑ a ∈ Q, f a ^ 2 * S ^ r := by
                refine Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left (factorial_mul_sum_powersetCard_le_pow Q f hf r) (sq_nonneg _)
            _ = S₂ * S ^ r := (Finset.sum_mul _ _ _).symm
        calc ((r + 1).factorial : ℝ) * ∑ a ∈ Q, f a ^ 2 * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b)
            = ((r + 1 : ℕ) : ℝ) *
                ((r.factorial : ℝ) * ∑ a ∈ Q, f a ^ 2 * ∑ u ∈ (Q.erase a).powersetCard r, (∏ b ∈ u, f b)) := by
                rw [hfac_r, mul_assoc]
          _ ≤ ((r + 1 : ℕ) : ℝ) * (S₂ * S ^ r) :=
                mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg _)
          _ = ((r + 1 : ℕ) : ℝ) * S₂ * S ^ r := by ring
      -- Combine with `ih`!
      have hchoose : ((Nat.choose (r + 2) 2 : ℕ) : ℝ) =
          ((Nat.choose (r + 1) 2 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        have hc : Nat.choose (r + 2) 2 = Nat.choose (r + 1) 2 + (r + 1) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        exact_mod_cast hc
      have hsub_r : r + 2 - 2 = r := by omega
      rw [hsub_r, hchoose]
      cases r with
      | zero =>
        -- `r + 1 = 1`: `S^1 - E 1 = 0`, `choose 1 2 = 0`.
        have hE1 : ((1 : ℕ).factorial : ℝ) * ∑ s ∈ Q.powersetCard 1, (∏ a ∈ s, f a) = S := by
          rw [Nat.factorial_one, Nat.cast_one, one_mul, Finset.powersetCard_one, Finset.sum_map]
          simp [S]
        have hS2 : S ^ 2 - ((2 : ℕ).factorial : ℝ) * ∑ s ∈ Q.powersetCard 2, (∏ a ∈ s, f a) =
            S * (((1 : ℕ).factorial : ℝ) * ∑ t ∈ Q.powersetCard 1, (∏ b ∈ t, f b)) -
              (((2 : ℕ).factorial : ℝ) * ∑ s ∈ Q.powersetCard 2, (∏ a ∈ s, f a)) := by
          rw [hE1]; ring
        simp only [Nat.reduceAdd, Nat.choose_eq_zero_of_lt (by omega : 1 < 2),
          Nat.cast_zero, zero_add, pow_zero]
        linarith [hstep_gap, hS2]
      | succ q =>
        -- `r = q + 1`, so `r + 1 - 2 = q` and `S * S^q = S^(q + 1) = S^r`.
        have hsub_q : q + 1 + 1 - 2 = q := by omega
        rw [hsub_q] at ih
        have hmul_ih := mul_le_mul_of_nonneg_left ih hS_nn
        have hS_pow : S * S ^ (q + 1 + 1) = S ^ (q + 1 + 2) := by ring
        have hS_q : S * (((Nat.choose (q + 1 + 1) 2 : ℕ) : ℝ) * S₂ * S ^ q) =
            ((Nat.choose (q + 1 + 1) 2 : ℕ) : ℝ) * S₂ * S ^ (q + 1) := by
          rw [pow_succ']; ring
        linarith [hmul_ih, hstep_gap, hS_pow, hS_q]

/-- Telescoping product bound: if `0 ≤ x i ≤ 1` for all `i ∈ s`, then `1 - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (1 - x i)`. -/
lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (1 - x i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ha := hx a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ t, x i := Finset.prod_nonneg fun i hi => (ht i hi).1
    have hprod_le : ∏ i ∈ t, x i ≤ 1 := Finset.prod_le_one₀ (fun i hi => (ht i hi).1) (fun i hi => (ht i hi).2)
    have hih := ih ht
    have hstep : (1 - x a) * (1 - ∏ i ∈ t, x i) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    linarith

/-- Elementary power difference bound: for `0 ≤ W ≤ V` and `m : ℕ`,
`V^m - W^m ≤ m * (V - W) * V^(m - 1)`. -/
lemma pow_sub_pow_le_mul_sub {V W : ℝ} (hW : 0 ≤ W) (hWV : W ≤ V) (m : ℕ) :
    V ^ m - W ^ m ≤ (m : ℝ) * (V - W) * V ^ (m - 1) := by
  have hV : 0 ≤ V := le_trans hW hWV
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have h1 : V ^ (r + 2) - W ^ (r + 2) =
          (V - W) * V ^ (r + 1) + W * (V ^ (r + 1) - W ^ (r + 1)) := by ring
      have h2 : W * (V ^ (r + 1) - W ^ (r + 1)) ≤ V * (((r + 1 : ℕ) : ℝ) * (V - W) * V ^ r) := by
        have hnn : 0 ≤ V ^ (r + 1) - W ^ (r + 1) := sub_nonneg.mpr (pow_le_pow_left₀ hW hWV _)
        calc W * (V ^ (r + 1) - W ^ (r + 1))
            ≤ V * (V ^ (r + 1) - W ^ (r + 1)) := mul_le_mul_of_nonneg_right hWV hnn
          _ ≤ V * (((r + 1 : ℕ) : ℝ) * (V - W) * V ^ r) := by
              have hsub : r + 1 - 1 = r := by omega
              rw [hsub] at ih
              exact mul_le_mul_of_nonneg_left ih hV
      have hsub2 : r + 2 - 1 = r + 1 := by omega
      rw [hsub2, h1]
      push_cast at h2 ⊢
      have hring : V * (((r : ℝ) + 1) * (V - W) * V ^ r) = ((r : ℝ) + 1) * (V - W) * V ^ (r + 1) := by
        rw [pow_succ']; ring
      linarith [h2, hring]

/-- **Padding-Mass Defect Bound (`rev1` Lemma 4.6, Eq. `eq:030`)**:
For prime windows `P i` with `V_i i = ∑_{p ∈ P i} 1 / p ≥ V_min > 0` and every `p ∈ P i` satisfying
`exp lam₁ < p`, for any positive integer `m_bad`:
`0 ≤ 1 - padMass P J V_i m_bad ≤ (2 / V_min^2 + 1 / V_min) * (∑ i, (J i)^2 + m_bad.primeFactors.card * ∑ i, J i) * exp(-lam₁)`. -/
theorem one_sub_padMass_le {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    {lam₁ V_min : ℝ} (hV_min : 0 < V_min)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime ∧ Real.exp lam₁ < (p : ℝ))
    (hVi_ge : ∀ i : Fin k, V_min ≤ ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    {m_bad : ℕ} (hm_bad : m_bad ≠ 0) :
    let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    0 ≤ 1 - padMass P J V_i m_bad ∧
    1 - padMass P J V_i m_bad ≤
      (2 / V_min ^ 2 + 1 / V_min) *
        ((∑ i : Fin k, ((J i : ℝ) ^ 2)) +
          (m_bad.primeFactors.card : ℝ) * (∑ i : Fin k, (J i : ℝ))) *
        Real.exp (-lam₁) := by
  intro V_i
  have hVi_pos : ∀ i : Fin k, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hVi_ge i)
  let P_good : Fin k → Finset ℕ := fun i => (P i).filter (fun p => Nat.Coprime p m_bad)
  let x : Fin k → ℝ := fun i =>
    (((J i).factorial : ℝ) / (V_i i) ^ (J i)) *
      ∑ s ∈ (P_good i).powersetCard (J i), ∏ p ∈ s, ((1 : ℝ) / (p : ℝ))
  -- Factor `padMass` across `i : Fin k`.
  have hpad_eq : padMass P J V_i m_bad = ∏ i : Fin k, x i := by
    unfold padMass padTuples
    have hfilt_eq :
        (Fintype.piFinset fun i : Fin k => (P i).powersetCard (J i)).filter
            (fun d_t => Nat.Coprime (tupleProd d_t) m_bad) =
          Fintype.piFinset fun i : Fin k => (P_good i).powersetCard (J i) := by
      ext d_t
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powersetCard, P_good]
      constructor
      · rintro ⟨hd, hcop⟩ i
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨(hd i).1 hp, ?_⟩, (hd i).2⟩
        exact Nat.Coprime.coprime_dvd_left
          (dvd_trans (Finset.dvd_prod_of_mem _ hp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
          hcop
      · intro hgood
        refine ⟨fun i => ⟨fun p hp => (Finset.mem_filter.mp ((hgood i).1 hp)).1, (hgood i).2⟩, ?_⟩
        unfold tupleProd
        exact Nat.coprime_prod_left_iff.mpr fun i _ =>
          Nat.coprime_prod_left_iff.mpr fun p hp => (Finset.mem_filter.mp ((hgood i).1 hp)).2
    rw [hfilt_eq]
    have hsum_factor :
        (∑ d_t ∈ Fintype.piFinset (fun i : Fin k => (P_good i).powersetCard (J i)),
            (1 : ℝ) / (tupleProd d_t : ℝ)) =
          ∏ i : Fin k, ∑ s ∈ (P_good i).powersetCard (J i), ∏ p ∈ s, ((1 : ℝ) / (p : ℝ)) := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun d_t _ => ?_
      rw [tupleProd_cast_eq]
      simp only [one_div, Finset.prod_inv_distrib]
    rw [hsum_factor, ← Finset.prod_mul_distrib]
  -- Bounds `0 ≤ x i ≤ 1` for each window `i`.
  have hx_bd : ∀ i : Fin k, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    have hnn : 0 ≤ x i := by
      dsimp only [x]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hVi_pos i).le _))
        (Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun p _ => by positivity)
    refine ⟨hnn, ?_⟩
    dsimp only [x]
    rw [div_mul_eq_mul_div, div_le_one (pow_pos (hVi_pos i) _)]
    have h1 := factorial_mul_sum_powersetCard_le_pow (P_good i) (fun p => (1 : ℝ) / (p : ℝ))
      (fun p _ => by positivity) (J i)
    have h2 : ∑ p ∈ P_good i, (1 : ℝ) / (p : ℝ) ≤ V_i i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    exact le_trans h1 (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 _)
  -- Per-window upper bound on `1 - x i`.
  have hx_gap : ∀ i : Fin k,
      1 - x i ≤
        ((J i : ℝ) * (m_bad.primeFactors.card : ℝ) / V_min +
          (J i : ℝ) ^ 2 * 2 / V_min ^ 2) * Real.exp (-lam₁) := by
    intro i
    by_cases hJ0 : J i = 0
    · have hx1 : x i = 1 := by
        dsimp only [x]
        simp [hJ0]
      rw [hx1, sub_self]
      positivity
    · set W_i : ℝ := ∑ p ∈ P_good i, (1 : ℝ) / (p : ℝ)
      have hW_nn : 0 ≤ W_i := Finset.sum_nonneg fun _ _ => by positivity
      have hW_le : W_i ≤ V_i i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      have hΔ : V_i i - W_i ≤ (m_bad.primeFactors.card : ℝ) * Real.exp (-lam₁) := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (P i) (fun p => Nat.Coprime p m_bad)
          (fun p => (1 : ℝ) / (p : ℝ))
        have hdiff_eq : V_i i - W_i =
            ∑ p ∈ (P i).filter (fun p => ¬ Nat.Coprime p m_bad), (1 : ℝ) / (p : ℝ) := by
          dsimp only [V_i, W_i, P_good]
          linarith
        rw [hdiff_eq]
        have hsub_pf : (P i).filter (fun p => ¬ Nat.Coprime p m_bad) ⊆ m_bad.primeFactors := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hncop⟩
          have hp_pr : p.Prime := (hP_prime i p hpP).1
          have hdvd : p ∣ m_bad := by
            by_contra hndvd
            exact hncop (hp_pr.coprime_iff_not_dvd.mpr hndvd)
          exact Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hm_bad⟩
        have hterm_le : ∀ p ∈ (P i).filter (fun p => ¬ Nat.Coprime p m_bad),
            (1 : ℝ) / (p : ℝ) ≤ Real.exp (-lam₁) := by
          intro p hp
          have hpP : p ∈ P i := (Finset.mem_filter.mp hp).1
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos lam₁) (le_of_lt (hP_prime i p hpP).2)
        calc ∑ p ∈ (P i).filter (fun p => ¬ Nat.Coprime p m_bad), (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ (P i).filter (fun p => ¬ Nat.Coprime p m_bad), Real.exp (-lam₁) :=
              Finset.sum_le_sum hterm_le
          _ = (((P i).filter (fun p => ¬ Nat.Coprime p m_bad)).card : ℝ) * Real.exp (-lam₁) := by
              simp
          _ ≤ (m_bad.primeFactors.card : ℝ) * Real.exp (-lam₁) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_pf)
                (Real.exp_pos _).le
      -- Duplicate-prime bound via `pow_sub_factorial_mul_sum_powersetCard_le` + `sum_inv_sq_tail_le`.
      have hdup := pow_sub_factorial_mul_sum_powersetCard_le (P_good i) (fun p => (1 : ℝ) / (p : ℝ))
        (fun p _ => by positivity) (J i)
      have hinv2 : ∑ p ∈ P_good i, ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ 2 * Real.exp (-lam₁) := by
        have htail := sum_inv_sq_tail_le (P := P_good i) (L := Real.exp lam₁) (Real.exp_pos lam₁)
          (fun p hp => by
            have hpP : p ∈ P i := (Finset.mem_filter.mp hp).1
            exact ⟨(hP_prime i p hpP).1.two_le, (hP_prime i p hpP).2⟩)
        have hcongr : ∑ p ∈ P_good i, ((1 : ℝ) / (p : ℝ)) ^ 2 =
            ∑ p ∈ P_good i, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun p _ => by ring
        rw [hcongr, Real.exp_neg]
        linarith [show 2 / Real.exp lam₁ = 2 * (Real.exp lam₁)⁻¹ by ring]
      have hpow_diff := pow_sub_pow_le_mul_sub hW_nn hW_le (J i)
      have hVi_pow_pos : 0 < (V_i i) ^ (J i) := pow_pos (hVi_pos i) _
      have h1_sub_x :
          1 - x i =
            ((V_i i ^ (J i) - W_i ^ (J i)) +
              (W_i ^ (J i) - ((J i).factorial : ℝ) *
                ∑ s ∈ (P_good i).powersetCard (J i), ∏ p ∈ s, ((1 : ℝ) / (p : ℝ)))) /
              (V_i i) ^ (J i) := by
        dsimp only [x]
        field_simp [hVi_pow_pos.ne']
        ring
      rw [h1_sub_x, add_div]
      -- Bound part 1: `(V_i^(J i) - W_i^(J i)) / V_i^(J i) ≤ J i * Δ / V_min`.
      have hpart1 : (V_i i ^ (J i) - W_i ^ (J i)) / (V_i i) ^ (J i) ≤
          (J i : ℝ) * (m_bad.primeFactors.card : ℝ) / V_min * Real.exp (-lam₁) := by
        have hpow_eq : (V_i i) ^ (J i - 1) / (V_i i) ^ (J i) = 1 / V_i i := by
          have hJpow : (V_i i) ^ (J i) = (V_i i) ^ (J i - 1) * V_i i := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          have hne : (V_i i) ^ (J i - 1) ≠ 0 := (pow_pos (hVi_pos i) _).ne'
          rw [hJpow]
          field_simp [hne, (hVi_pos i).ne']
        calc (V_i i ^ (J i) - W_i ^ (J i)) / (V_i i) ^ (J i)
            ≤ ((J i : ℝ) * (V_i i - W_i) * (V_i i) ^ (J i - 1)) / (V_i i) ^ (J i) :=
              div_le_div_of_nonneg_right hpow_diff hVi_pow_pos.le
          _ = (J i : ℝ) * (V_i i - W_i) * ((V_i i) ^ (J i - 1) / (V_i i) ^ (J i)) := by ring
          _ = (J i : ℝ) * (V_i i - W_i) * (1 / V_i i) := by rw [hpow_eq]
          _ ≤ (J i : ℝ) * ((m_bad.primeFactors.card : ℝ) * Real.exp (-lam₁)) * (1 / V_min) := by
              have hinv_le : 1 / V_i i ≤ 1 / V_min := one_div_le_one_div_of_le hV_min (hVi_ge i)
              have h1 := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (J i))
              exact mul_le_mul h1 hinv_le (by positivity) (by positivity)
          _ = (J i : ℝ) * (m_bad.primeFactors.card : ℝ) / V_min * Real.exp (-lam₁) := by ring
      -- Bound part 2: `(W_i^(J i) - E (J i)) / V_i^(J i) ≤ (J i)^2 * 2 / V_min^2 * exp(-lam₁)`.
      have hpart2 :
          (W_i ^ (J i) - ((J i).factorial : ℝ) *
              ∑ s ∈ (P_good i).powersetCard (J i), ∏ p ∈ s, ((1 : ℝ) / (p : ℝ))) /
            (V_i i) ^ (J i) ≤
          (J i : ℝ) ^ 2 * 2 / V_min ^ 2 * Real.exp (-lam₁) := by
        by_cases hJ1 : J i = 1
        · have hzero : W_i ^ 1 - ((1 : ℕ).factorial : ℝ) *
              ∑ s ∈ (P_good i).powersetCard 1, ∏ p ∈ s, ((1 : ℝ) / (p : ℝ)) = 0 := by
            rw [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Finset.powersetCard_one,
              Finset.sum_map]
            simp [W_i]
          rw [hJ1, hzero, zero_div]
          positivity
        · have hJ2 : 2 ≤ J i := by omega
          have hchoose_le : ((Nat.choose (J i) 2 : ℕ) : ℝ) ≤ (J i : ℝ) ^ 2 := by
            have hnat : Nat.choose (J i) 2 ≤ (J i) ^ 2 := by
              rw [Nat.choose_two_right, sq]
              exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
            exact_mod_cast hnat
          have hWpow : W_i ^ (J i - 2) ≤ (V_i i) ^ (J i - 2) :=
            pow_le_pow_left₀ hW_nn hW_le _
          have hpow_eq2 : (V_i i) ^ (J i - 2) / (V_i i) ^ (J i) = 1 / (V_i i) ^ 2 := by
            have hJpow : (V_i i) ^ (J i) = (V_i i) ^ (J i - 2) * (V_i i) ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel hJ2]
            have hne : (V_i i) ^ (J i - 2) ≠ 0 := (pow_pos (hVi_pos i) _).ne'
            have hne2 : (V_i i) ^ 2 ≠ 0 := (pow_pos (hVi_pos i) 2).ne'
            rw [hJpow]
            field_simp [hne, hne2]
          have hinv_le2 : 1 / (V_i i) ^ 2 ≤ 1 / V_min ^ 2 :=
            one_div_le_one_div_of_le (pow_pos hV_min 2) (pow_le_pow_left₀ hV_min.le (hVi_ge i) 2)
          calc (W_i ^ (J i) - ((J i).factorial : ℝ) *
                  ∑ s ∈ (P_good i).powersetCard (J i), ∏ p ∈ s, ((1 : ℝ) / (p : ℝ))) /
                (V_i i) ^ (J i)
              ≤ (((Nat.choose (J i) 2 : ℕ) : ℝ) *
                  (∑ p ∈ P_good i, ((1 : ℝ) / (p : ℝ)) ^ 2) * W_i ^ (J i - 2)) / (V_i i) ^ (J i) :=
                div_le_div_of_nonneg_right hdup hVi_pow_pos.le
            _ ≤ ((J i : ℝ) ^ 2 * (2 * Real.exp (-lam₁)) * (V_i i) ^ (J i - 2)) / (V_i i) ^ (J i) := by
                refine div_le_div_of_nonneg_right ?_ hVi_pow_pos.le
                exact mul_le_mul (mul_le_mul hchoose_le hinv2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (sq_nonneg _)) hWpow (pow_nonneg hW_nn _) (by positivity)
            _ = (J i : ℝ) ^ 2 * (2 * Real.exp (-lam₁)) * ((V_i i) ^ (J i - 2) / (V_i i) ^ (J i)) := by ring
            _ = (J i : ℝ) ^ 2 * (2 * Real.exp (-lam₁)) * (1 / (V_i i) ^ 2) := by rw [hpow_eq2]
            _ ≤ (J i : ℝ) ^ 2 * (2 * Real.exp (-lam₁)) * (1 / V_min ^ 2) :=
                mul_le_mul_of_nonneg_left hinv_le2 (by positivity)
            _ = (J i : ℝ) ^ 2 * 2 / V_min ^ 2 * Real.exp (-lam₁) := by ring
      linarith [hpart1, hpart2]
  rw [hpad_eq]
  refine ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => (hx_bd i).1) (fun i _ => (hx_bd i).2)), ?_⟩
  calc 1 - ∏ i : Fin k, x i
      ≤ ∑ i : Fin k, (1 - x i) := one_sub_prod_le_sum_one_sub Finset.univ x (fun i _ => hx_bd i)
    _ ≤ ∑ i : Fin k, ((J i : ℝ) * (m_bad.primeFactors.card : ℝ) / V_min +
          (J i : ℝ) ^ 2 * 2 / V_min ^ 2) * Real.exp (-lam₁) :=
        Finset.sum_le_sum fun i _ => hx_gap i
    _ = ((1 / V_min) * ((m_bad.primeFactors.card : ℝ) * ∑ i : Fin k, (J i : ℝ)) +
          (2 / V_min ^ 2) * ∑ i : Fin k, (J i : ℝ) ^ 2) * Real.exp (-lam₁) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (2 / V_min ^ 2 + 1 / V_min) *
          ((∑ i : Fin k, ((J i : ℝ) ^ 2)) +
            (m_bad.primeFactors.card : ℝ) * (∑ i : Fin k, (J i : ℝ))) *
          Real.exp (-lam₁) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hA_nn : 0 ≤ ∑ i : Fin k, (J i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hB_nn : 0 ≤ (m_bad.primeFactors.card : ℝ) * ∑ i : Fin k, (J i : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        have h1 : 0 ≤ 2 / V_min ^ 2 := by positivity
        have h2 : 0 ≤ 1 / V_min := by positivity
        nlinarith

private lemma dyadic_scale_unique {j₁ j₂ : ℤ} {x : ℝ}
    (h₁ : (2 : ℝ) ^ j₁ ≤ x ∧ x < 2 * (2 : ℝ) ^ j₁)
    (h₂ : (2 : ℝ) ^ j₂ ≤ x ∧ x < 2 * (2 : ℝ) ^ j₂) : j₁ = j₂ := by
  have hlt1 : (2 : ℝ) ^ j₁ < (2 : ℝ) ^ (j₂ + 1) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    linarith [h₁.1, h₂.2]
  have hlt2 : (2 : ℝ) ^ j₂ < (2 : ℝ) ^ (j₁ + 1) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    linarith [h₂.1, h₁.2]
  have h1 : j₁ < j₂ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt1
  have h2 : j₂ < j₁ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt2
  omega

private lemma tupleProd_insert_of_notMem {k : ℕ} {x : Fin k → ℕ} {d_t : Fin k → Finset ℕ}
    (hnot : ∀ i, x i ∉ d_t i) :
    tupleProd (fun i => insert (x i) (d_t i)) = (∏ i : Fin k, x i) * tupleProd d_t := by
  unfold tupleProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_insert (hnot i)

private lemma tupleProd_erase_mul {k : ℕ} {x : Fin k → ℕ} {c : Fin k → Finset ℕ}
    (hmem : ∀ i, x i ∈ c i) :
    (∏ i : Fin k, x i) * tupleProd (fun i => (c i).erase (x i)) = tupleProd c := by
  unfold tupleProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.mul_prod_erase (c i) id (hmem i)

private lemma coprime_prod_iff_ne {k : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {a_vec b_vec : Fin k → ℕ}
    (ha : a_vec ∈ Fintype.piFinset P) (hb : b_vec ∈ Fintype.piFinset P) :
    Nat.Coprime (∏ i : Fin k, a_vec i) (∏ i : Fin k, b_vec i) ↔ ∀ i, a_vec i ≠ b_vec i := by
  have ha' : ∀ i, a_vec i ∈ P i := Fintype.mem_piFinset.mp ha
  have hb' : ∀ i, b_vec i ∈ P i := Fintype.mem_piFinset.mp hb
  constructor
  · intro hcop i heq
    have hpi : (a_vec i).Prime := hP_prime i _ (ha' i)
    have h1 : a_vec i ∣ ∏ j, a_vec j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h2 : a_vec i ∣ ∏ j, b_vec j := heq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hpi.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  · intro hne
    refine Nat.coprime_prod_left_iff.mpr fun i _ => Nat.coprime_prod_right_iff.mpr fun j _ => ?_
    have hpi : (a_vec i).Prime := hP_prime i _ (ha' i)
    have hpj : (b_vec j).Prime := hP_prime j _ (hb' j)
    refine (Nat.coprime_primes hpi hpj).mpr fun heq => ?_
    by_cases hij : i = j
    · subst hij; exact hne i heq
    · exact Finset.disjoint_left.mp (hP_disj i j hij) (ha' i) (heq ▸ hb' j)

private lemma coprime_tupleProd_prod_iff_notMem {k : ℕ} {P : Fin k → Finset ℕ} {m : Fin k → ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {d_t : Fin k → Finset ℕ}
    (hd : d_t ∈ Fintype.piFinset fun i : Fin k => (P i).powersetCard (m i))
    {x : Fin k → ℕ} (hx : x ∈ Fintype.piFinset P) :
    Nat.Coprime (tupleProd d_t) (∏ i : Fin k, x i) ↔ ∀ i, x i ∉ d_t i := by
  have hd' : ∀ i, d_t i ⊆ P i := fun i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hd i)).1
  have hx' : ∀ i, x i ∈ P i := Fintype.mem_piFinset.mp hx
  constructor
  · intro hcop i hmem
    have hpi : (x i).Prime := hP_prime i _ (hx' i)
    have h1 : x i ∣ tupleProd d_t :=
      dvd_trans (Finset.dvd_prod_of_mem id hmem)
        (Finset.dvd_prod_of_mem (fun j => ∏ p ∈ d_t j, p) (Finset.mem_univ i))
    have h2 : x i ∣ ∏ j, x j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hpi.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  · intro hnot
    unfold tupleProd
    refine Nat.coprime_prod_left_iff.mpr fun i _ =>
      Nat.coprime_prod_left_iff.mpr fun p hp =>
        Nat.coprime_prod_right_iff.mpr fun j _ => ?_
    have hp_pr : p.Prime := hP_prime i p (hd' i hp)
    have hxj_pr : (x j).Prime := hP_prime j _ (hx' j)
    refine (Nat.coprime_primes hp_pr hxj_pr).mpr fun heq => ?_
    by_cases hij : i = j
    · subst hij; exact hnot i (heq ▸ hp)
    · exact Finset.disjoint_left.mp (hP_disj i j hij) (hd' i hp) (heq ▸ hx' j)

/-- Elementary prime-factor count bound: for every `n ≥ 1`, `ω(n) ≤ 2 log n`. -/
lemma card_primeFactors_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have h2pow : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h2powR : ((2 : ℝ) ^ n.primeFactors.card) ≤ (n : ℝ) := by exact_mod_cast h2pow
  have hlog_le : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2powR
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 : ℝ) < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hmul : (n.primeFactors.card : ℝ) * (1 / 2) ≤ (n.primeFactors.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
  linarith

private def lemma46Valid7 {k : ℕ} (h : ℕ) (Y C_psi : ℝ)
    (x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Finset ℕ) × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let a_vec := x.1
  let b_vec := x.2.1
  let d_t := x.2.2.1
  let m := x.2.2.2.1
  let r := x.2.2.2.2.1
  let n := x.2.2.2.2.2.1
  let s := x.2.2.2.2.2.2
  let a := ∏ i : Fin k, a_vec i
  let b := ∏ i : Fin k, b_vec i
  let d := tupleProd d_t
  let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
  Nat.Coprime a b ∧ Nat.Coprime b s ∧ Nat.Coprime a n ∧ Nat.Coprime d (a * b * n * s) ∧
    (h : ℤ) ∣ t ∧ t ≠ 0 ∧ |((t / (h : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y ∧
    Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y ∧ Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y

private noncomputable def lemma46Term7 {k : ℕ} (h : ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (x : (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Finset ℕ) × ℕ × ℕ × ℕ × ℕ) : ℂ :=
  let a_vec := x.1
  let b_vec := x.2.1
  let d_t := x.2.2.1
  let m := x.2.2.2.1
  let r := x.2.2.2.2.1
  let n := x.2.2.2.2.2.1
  let s := x.2.2.2.2.2.2
  let a := ∏ i : Fin k, a_vec i
  let b := ∏ i : Fin k, b_vec i
  let d := tupleProd d_t
  let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
  let V : ℝ := ∏ i : Fin k, V_i i
  ((1 / V ^ 2 : ℝ) : ℂ) *
    ((((∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / (d : ℝ)) : ℝ) : ℂ) *
    ((η_Y a * η_Y b : ℝ) : ℂ) *
    (α₁ m * starRingEnd ℂ (α₂ r) * β₁ n * starRingEnd ℂ (β₂ s)) *
    H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)

private noncomputable def lemma46ScaleTuple {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (Y M N₀ C_psi : ℝ) (I_M I_N₀ : Finset ℕ)
    (j : ℤ) :
    Finset (((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) ×
      ((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) × (Fin k → ℕ) × (Fin k → ℕ)) :=
  (physStateFinset h P J ((2 : ℝ) ^ j * Y * M) N₀ ×ˢ
    physStateFinset h P J ((2 : ℝ) ^ j * Y * M) N₀ ×ˢ
    Fintype.piFinset P ×ˢ Fintype.piFinset P).filter fun q =>
      let s_st := q.1
      let s'_st := q.2.1
      let b_vec := q.2.2.1
      let a_vec := q.2.2.2
      let u := s_st.2.1
      let c := s_st.2.2
      let u' := s'_st.2.1
      let c' := s'_st.2.2
      let d_t : Fin k → Finset ℕ := fun i => (c i).erase (b_vec i)
      let d : ℕ := tupleProd d_t
      let a : ℕ := ∏ i : Fin k, a_vec i
      let b : ℕ := ∏ i : Fin k, b_vec i
      s_st.1 = s'_st.1 ∧
        (∀ i, b_vec i ∈ c i) ∧ (∀ i, a_vec i ∈ P i \ c i) ∧
        c' = (fun i => insert (a_vec i) (d_t i)) ∧
        (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * (2 : ℝ) ^ j ∧
        ((d : ℤ) * (h : ℤ)) ∣ det2 u u' ∧
        (∃ hv : IsPhysical h u, s_st.1 = (vecClass_isUnit hv).unit) ∧
        (∃ hv' : IsPhysical h u', s'_st.1 = (vecClass_isUnit hv').unit) ∧
        u.1.natAbs / tupleProd c ∈ I_M ∧ u'.1.natAbs / tupleProd c' ∈ I_M ∧
        u'.2.natAbs ∈ I_N₀ ∧ u.2.natAbs ∈ I_N₀ ∧
        |((det2 u u' / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤ C_psi * Y ∧
        Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y ∧ Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y

private noncomputable def lemma46TermOp {k : ℕ} (h : ℕ) [NeZero h]
    (J : Fin k → ℕ) (V_i : Fin k → ℝ) (L_val A₀ Y : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (p : Σ _j : ℤ, ((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) ×
      ((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) × (Fin k → ℕ) × (Fin k → ℕ)) : ℂ :=
  let j := p.1
  let s_st := p.2.1
  let s'_st := p.2.2.1
  let b_vec := p.2.2.2.1
  let a_vec := p.2.2.2.2
  let u := s_st.2.1
  let c := s_st.2.2
  let u' := s'_st.2.1
  let c' := s'_st.2.2
  let d := tupleProd (fun i => (c i).erase (b_vec i))
  let a := ∏ i : Fin k, a_vec i
  let b := ∏ i : Fin k, b_vec i
  let V : ℝ := ∏ i : Fin k, V_i i
  (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) * (kappaJHetero J V_i : ℂ) *
    ((1 / (shimProd J : ℝ) * (1 / V) : ℝ) : ℂ) *
    ((((2 : ℝ) ^ j / (d : ℝ)) : ℝ) : ℂ) *
    ((η_Y a * η_Y b : ℝ) : ℂ) *
    (α₁ (u.1.natAbs / tupleProd c) * starRingEnd ℂ (α₂ (u'.1.natAbs / tupleProd c')) *
      β₁ u'.2.natAbs * starRingEnd ℂ (β₂ u.2.natAbs)) *
    H_min L_val A₀ Y ψ₁ (det2 u u' / ((d : ℤ) * (h : ℤ))) (a : ℤ) (b : ℤ)

private lemma lemma46_rhs_eq {k : ℕ} (h : ℕ)
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {L_val A₀ Y C_psi : ℝ} (hY : 0 < Y)
    (η_Y : ℕ → ℝ) (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ) :
    ((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) *
      ∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
        (if Nat.Coprime (∏ i : Fin k, a_vec i) (∏ i : Fin k, b_vec i) then
          ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
            if Nat.Coprime (∏ i : Fin k, b_vec i) s ∧
                Nat.Coprime (∏ i : Fin k, a_vec i) n ∧
                (h : ℤ) ∣ ((∏ i : Fin k, b_vec i : ℕ) : ℤ) * (m : ℤ) * (n : ℤ) -
                  ((∏ i : Fin k, a_vec i : ℕ) : ℤ) * (r : ℤ) * (s : ℤ) ∧
                ((∏ i : Fin k, b_vec i : ℕ) : ℤ) * (m : ℤ) * (n : ℤ) -
                  ((∏ i : Fin k, a_vec i : ℕ) : ℤ) * (r : ℤ) * (s : ℤ) ≠ 0 then
              ((η_Y (∏ i : Fin k, a_vec i) * η_Y (∏ i : Fin k, b_vec i) : ℝ) : ℂ) *
                (α₁ m * starRingEnd ℂ (α₂ r) * β₁ n * starRingEnd ℂ (β₂ s)) *
                H_min L_val A₀ Y ψ₁
                  ((((∏ i : Fin k, b_vec i : ℕ) : ℤ) * (m : ℤ) * (n : ℤ) -
                    ((∏ i : Fin k, a_vec i : ℕ) : ℤ) * (r : ℤ) * (s : ℤ)) / (h : ℤ))
                  ((∏ i : Fin k, a_vec i : ℕ) : ℤ) ((∏ i : Fin k, b_vec i : ℕ) : ℤ) *
                (padMass P J V_i ((∏ i : Fin k, a_vec i) * (∏ i : Fin k, b_vec i) * n * s) : ℂ)
            else 0
        else 0) =
    ∑ x ∈ ((Fintype.piFinset P) ×ˢ (Fintype.piFinset P) ×ˢ (padTuples P J) ×ˢ
        I_M ×ˢ I_M ×ˢ I_N₀ ×ˢ I_N₀).filter (lemma46Valid7 h Y C_psi),
      lemma46Term7 h J V_i L_val A₀ Y η_Y ψ₁ α₁ α₂ β₁ β₂ x := by
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a_vec _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b_vec _ => ?_
  by_cases hab : Nat.Coprime (∏ i : Fin k, a_vec i) (∏ i : Fin k, b_vec i)
  · conv_lhs => simp only [eq_true hab, ↓reduceIte]
    rw [Finset.mul_sum]
    have hswap_d :
        (∑ d_t ∈ padTuples P J, ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
            if lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) then
              lemma46Term7 h J V_i L_val A₀ Y η_Y ψ₁ α₁ α₂ β₁ β₂ (a_vec, b_vec, d_t, m, r, n, s)
            else 0) =
        ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀, ∑ d_t ∈ padTuples P J,
            if lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) then
              lemma46Term7 h J V_i L_val A₀ Y η_Y ψ₁ α₁ α₂ β₁ β₂ (a_vec, b_vec, d_t, m, r, n, s)
            else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
    rw [hswap_d]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    set a := ∏ i : Fin k, a_vec i
    set b := ∏ i : Fin k, b_vec i
    set t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    by_cases hcond : Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0
    · conv_lhs => simp only [eq_true hcond, ↓reduceIte]
      by_cases hsupp : |((t / (h : ℤ) : ℤ) : ℝ)| ≤ C_psi * Y ∧
          Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y ∧ Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y
      · unfold padMass
        push_cast
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d_t _ => ?_
        by_cases hcop_d : Nat.Coprime (tupleProd d_t) (a * b * n * s)
        · have hv7 : lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) :=
            ⟨hab, hcond.1, hcond.2.1, hcop_d, hcond.2.2.1, hcond.2.2.2, hsupp⟩
          simp only [eq_true hcop_d, hv7, ↓reduceIte, lemma46Term7]
          dsimp only [a, b, t]
          push_cast
          ring
        · have hnv7 : ¬ lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) :=
            fun hv => hcop_d hv.2.2.2.1
          simp only [eq_false hcop_d, hnv7, ↓reduceIte, mul_zero]
      · have hRHS0 : ∑ d_t ∈ padTuples P J,
            (if lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) then
              lemma46Term7 h J V_i L_val A₀ Y η_Y ψ₁ α₁ α₂ β₁ β₂ (a_vec, b_vec, d_t, m, r, n, s)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun d_t _ => ?_
          have hnv7 : ¬ lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) :=
            fun hv => hsupp hv.2.2.2.2.2.2
          simp only [hnv7, ↓reduceIte]
        rw [hRHS0]
        by_cases ht_gt : C_psi * Y < |((t / (h : ℤ) : ℤ) : ℝ)|
        · rw [H_min_eq_zero_of_abs_gt hY hψ_supp ht_gt]; ring
        · push Not at ht_gt
          by_cases ha_ok : Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y
          · have hb_bad : ¬ (Y ≤ (b : ℝ) ∧ (b : ℝ) ≤ 4 * Y) :=
              fun hb_ok => hsupp ⟨ht_gt, ha_ok.1, ha_ok.2, hb_ok⟩
            have hηb : η_Y b = 0 := by
              by_contra hne; exact hb_bad (hη_supp b hne)
            simp [hηb]
          · have hηa : η_Y a = 0 := by
              by_contra hne; exact ha_ok (hη_supp a hne)
            simp [hηa]
    · conv_lhs => simp only [eq_false hcond, ↓reduceIte]
      rw [mul_zero]
      symm
      refine Finset.sum_eq_zero fun d_t _ => ?_
      have hnv7 : ¬ lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) :=
        fun hv => hcond ⟨hv.2.1, hv.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
      simp only [hnv7, ↓reduceIte]
  · conv_lhs => simp only [eq_false hab, ↓reduceIte]
    rw [mul_zero]
    symm
    refine Finset.sum_eq_zero fun d_t _ => Finset.sum_eq_zero fun m _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
        Finset.sum_eq_zero fun s _ => ?_
    have hnv7 : ¬ lemma46Valid7 h Y C_psi (a_vec, b_vec, d_t, m, r, n, s) := fun hv => hab hv.1
    simp only [hnv7, ↓reduceIte]

private lemma lemma46_lhs_scale_eq {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {L_val A₀ Y M N₀ C_psi : ℝ} (hY : 0 < Y)
    (η_Y : ℕ → ℝ) (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (hα₁_supp : ∀ m, α₁ m ≠ 0 → m ∈ I_M) (hα₂_supp : ∀ r, α₂ r ≠ 0 → r ∈ I_M)
    (hβ₁_supp : ∀ n, β₁ n ≠ 0 → n ∈ I_N₀) (hβ₂_supp : ∀ s, β₂ s ≠ 0 → s ∈ I_N₀)
    (j : ℤ) :
    (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
      physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) =
    ∑ q ∈ lemma46ScaleTuple h P J Y M N₀ C_psi I_M I_N₀ j,
      lemma46TermOp h J V_i L_val A₀ Y η_Y ψ₁ α₁ α₂ β₁ β₂ ⟨j, q⟩ := by
  set D : ℝ := (2 : ℝ) ^ j
  set A_j : ℝ := D * Y * M
  set V : ℝ := ∏ i : Fin k, V_i i
  rw [physWeightedInner_eq_sum]
  simp_rw [transferOpD, kernelLinearMap_apply, Finset.mul_sum]
  let F_raw : ((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) →
      ((ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)) → ℂ := fun s s' =>
    if s.1 = s'.1 then
      if hv : IsPhysical h s.2.1 then
        if s.1 = (vecClass_isUnit hv).unit then
          if hv' : IsPhysical h s'.2.1 then
            if s'.1 = (vecClass_isUnit hv').unit then
              (((1 / D : ℝ) : ℂ)) * (kappaJHetero J V_i : ℂ) *
                ((1 / (shimProd J : ℝ) * (1 / V) : ℝ) : ℂ) *
                (α₁ (s.2.1.1.natAbs / tupleProd s.2.2) *
                  starRingEnd ℂ (α₂ (s'.2.1.1.natAbs / tupleProd s'.2.2)) *
                  β₁ s'.2.1.2.natAbs * starRingEnd ℂ (β₂ s.2.1.2.natAbs)) *
                ∑ b_vec ∈ Fintype.piFinset s.2.2,
                  let d_t := fun i => (s.2.2 i).erase (b_vec i)
                  let d := tupleProd d_t
                  if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 s.2.1 s'.2.1 then
                    ((D / (d : ℝ) : ℝ) : ℂ) *
                      ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.2.2 i),
                        if s'.2.2 = fun i => insert (a_vec i) (d_t i) then
                          ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                            H_min L_val A₀ Y ψ₁ (det2 s.2.1 s'.2.1 / ((d : ℤ) * (h : ℤ)))
                              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                        else 0
                  else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  have hcoe :
      (∑ s : PhysState h P J A_j N₀, ∑ s' : PhysState h P J A_j N₀,
        (((1 / D : ℝ) : ℂ)) * ((kappaJHetero J V_i : ℂ) *
          (starRingEnd ℂ (endpointVec h P J A_j N₀ α₁ β₂ s) *
            (transferKernelD h P J A_j N₀ V_i L_val A₀ Y D η_Y ψ₁ s s' *
              endpointVec h P J A_j N₀ α₂ β₁ s')))) =
      ∑ s ∈ physStateFinset h P J A_j N₀, ∑ s' ∈ physStateFinset h P J A_j N₀, F_raw s s' := by
    have hinner_eq : ∀ s : PhysState h P J A_j N₀,
        (∑ s' : PhysState h P J A_j N₀,
          (((1 / D : ℝ) : ℂ)) * ((kappaJHetero J V_i : ℂ) *
            (starRingEnd ℂ (endpointVec h P J A_j N₀ α₁ β₂ s) *
              (transferKernelD h P J A_j N₀ V_i L_val A₀ Y D η_Y ψ₁ s s' *
                endpointVec h P J A_j N₀ α₂ β₁ s')))) =
        ∑ s' ∈ physStateFinset h P J A_j N₀, F_raw s.val s' := by
      intro s
      rw [← Finset.sum_coe_sort (physStateFinset h P J A_j N₀) (fun s' => F_raw s.val s')]
      refine Finset.sum_congr rfl fun s' _ => ?_
      dsimp only [F_raw]
      rw [endpointVec_apply, endpointVec_apply, transferKernelD]
      by_cases hκ : s.val.1 = s'.val.1
      · have hne : ¬ s.val.1 ≠ s'.val.1 := not_not.mpr hκ
        simp only [eq_true hκ, hne, ↓reduceIte]
        by_cases hv : IsPhysical h s.val.2.1
        · simp only [hv, ↓reduceDIte]
          by_cases hκ1 : s.val.1 = (vecClass_isUnit hv).unit
          · simp only [eq_true hκ1, ↓reduceIte]
            by_cases hv' : IsPhysical h s'.val.2.1
            · simp only [hv', ↓reduceDIte]
              by_cases hκ2 : s'.val.1 = (vecClass_isUnit hv').unit
              · simp only [eq_true hκ2, ↓reduceIte, map_mul, starRingEnd_self_apply]
                ring
              · simp only [eq_false hκ2, ↓reduceIte, mul_zero]
            · simp only [hv', ↓reduceDIte, mul_zero]
          · simp only [eq_false hκ1, ↓reduceIte, map_zero, zero_mul, mul_zero]
        · simp only [hv, ↓reduceDIte, map_zero, zero_mul, mul_zero]
      · simp only [eq_false hκ, ne_eq, not_false_eq_true, ↓reduceIte, zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun s _ => hinner_eq s]
    exact Finset.sum_coe_sort (physStateFinset h P J A_j N₀)
      (fun s => ∑ s' ∈ physStateFinset h P J A_j N₀, F_raw s s')
  rw [hcoe]
  dsimp only [lemma46ScaleTuple]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun s_st hs_st => ?_
  refine Finset.sum_congr rfl fun s'_st _ => ?_
  have hc_sub_P : ∀ i, s_st.2.2 i ⊆ P i := fun i => by
    unfold physStateFinset activeTuples at hs_st
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_powersetCard] at hs_st
    exact (hs_st.1.2.2 i).1
  dsimp only [F_raw]
  by_cases hκ : s_st.1 = s'_st.1
  · conv_lhs => simp only [eq_true hκ, ↓reduceIte]
    by_cases hv : IsPhysical h s_st.2.1
    · conv_lhs => simp only [hv, ↓reduceDIte]
      by_cases hκ1 : s_st.1 = (vecClass_isUnit hv).unit
      · conv_lhs => simp only [eq_true hκ1, ↓reduceIte]
        by_cases hv' : IsPhysical h s'_st.2.1
        · conv_lhs => simp only [hv', ↓reduceDIte]
          by_cases hκ2 : s'_st.1 = (vecClass_isUnit hv').unit
          · conv_lhs => simp only [eq_true hκ2, ↓reduceIte]
            have hfilter_b : Fintype.piFinset s_st.2.2 =
                (Fintype.piFinset P).filter (fun b_vec => ∀ i, b_vec i ∈ s_st.2.2 i) := by
              ext b_vec
              simp only [Finset.mem_filter, Fintype.mem_piFinset]
              exact ⟨fun h => ⟨fun i => hc_sub_P i (h i), h⟩, fun h => h.2⟩
            have hfilter_a : Fintype.piFinset (fun i : Fin k => P i \ s_st.2.2 i) =
                (Fintype.piFinset P).filter (fun a_vec => ∀ i, a_vec i ∈ P i \ s_st.2.2 i) := by
              ext a_vec
              simp only [Finset.mem_filter, Fintype.mem_piFinset]
              exact ⟨fun h => ⟨fun i => (Finset.mem_sdiff.mp (h i)).1, h⟩, fun h => h.2⟩
            rw [hfilter_b, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b_vec _ => ?_
            by_cases hb_mem : ∀ i, b_vec i ∈ s_st.2.2 i
            · conv_lhs => simp only [eq_true hb_mem, ↓reduceIte]
              by_cases hcond :
                  D ≤ (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) ∧
                  (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) < 2 * D ∧
                  ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣
                    det2 s_st.2.1 s'_st.2.1
              · conv_lhs => simp only [eq_true hcond, ↓reduceIte]
                rw [hfilter_a, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a_vec _ => ?_
                by_cases ha_mem : ∀ i, a_vec i ∈ P i \ s_st.2.2 i
                · conv_lhs => simp only [eq_true ha_mem, ↓reduceIte]
                  by_cases hc'_eq : s'_st.2.2 =
                      fun i => insert (a_vec i) ((s_st.2.2 i).erase (b_vec i))
                  · conv_lhs => simp only [eq_true hc'_eq, ↓reduceIte]
                    dsimp only [lemma46TermOp]
                    by_cases hsupp_op :
                        s_st.2.1.1.natAbs / tupleProd s_st.2.2 ∈ I_M ∧
                        s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 ∈ I_M ∧
                        s'_st.2.1.2.natAbs ∈ I_N₀ ∧ s_st.2.1.2.natAbs ∈ I_N₀ ∧
                        |((det2 s_st.2.1 s'_st.2.1 /
                            ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤
                          C_psi * Y ∧
                        Y ≤ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ≤ 4 * Y ∧
                        Y ≤ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ≤ 4 * Y
                    · have htrue_op :
                          s_st.1 = s'_st.1 ∧
                          (∀ i, b_vec i ∈ s_st.2.2 i) ∧ (∀ i, a_vec i ∈ P i \ s_st.2.2 i) ∧
                          s'_st.2.2 = (fun i => insert (a_vec i) ((s_st.2.2 i).erase (b_vec i))) ∧
                          D ≤ (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) ∧
                          (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) < 2 * D ∧
                          ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣
                            det2 s_st.2.1 s'_st.2.1 ∧
                          (∃ hv : IsPhysical h s_st.2.1, s_st.1 = (vecClass_isUnit hv).unit) ∧
                          (∃ hv' : IsPhysical h s'_st.2.1, s'_st.1 = (vecClass_isUnit hv').unit) ∧
                          s_st.2.1.1.natAbs / tupleProd s_st.2.2 ∈ I_M ∧
                          s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 ∈ I_M ∧
                          s'_st.2.1.2.natAbs ∈ I_N₀ ∧ s_st.2.1.2.natAbs ∈ I_N₀ ∧
                          |((det2 s_st.2.1 s'_st.2.1 /
                              ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤
                            C_psi * Y ∧
                          Y ≤ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ≤ 4 * Y ∧
                          Y ≤ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ≤ 4 * Y :=
                        ⟨hκ, hb_mem, ha_mem, hc'_eq, hcond.1, hcond.2.1, hcond.2.2,
                          ⟨hv, hκ1⟩, ⟨hv', hκ2⟩, hsupp_op⟩
                      dsimp only [D] at htrue_op
                      conv_rhs => simp only [eq_true htrue_op, ↓reduceIte]
                      dsimp only [D, V]
                      ring
                    · have hfalse_op : ¬ (s_st.1 = s'_st.1 ∧
                          (∀ i, b_vec i ∈ s_st.2.2 i) ∧ (∀ i, a_vec i ∈ P i \ s_st.2.2 i) ∧
                          s'_st.2.2 = (fun i => insert (a_vec i) ((s_st.2.2 i).erase (b_vec i))) ∧
                          D ≤ (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) ∧
                          (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) < 2 * D ∧
                          ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣
                            det2 s_st.2.1 s'_st.2.1 ∧
                          (∃ hv : IsPhysical h s_st.2.1, s_st.1 = (vecClass_isUnit hv).unit) ∧
                          (∃ hv' : IsPhysical h s'_st.2.1, s'_st.1 = (vecClass_isUnit hv').unit) ∧
                          s_st.2.1.1.natAbs / tupleProd s_st.2.2 ∈ I_M ∧
                          s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 ∈ I_M ∧
                          s'_st.2.1.2.natAbs ∈ I_N₀ ∧ s_st.2.1.2.natAbs ∈ I_N₀ ∧
                          |((det2 s_st.2.1 s'_st.2.1 /
                              ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤
                            C_psi * Y ∧
                          Y ≤ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ≤ 4 * Y ∧
                          Y ≤ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ≤ 4 * Y) :=
                        fun h => hsupp_op h.2.2.2.2.2.2.2.2.2
                      dsimp only [D] at hfalse_op
                      conv_rhs => simp only [eq_false hfalse_op, ↓reduceIte]
                      by_cases hm_in : s_st.2.1.1.natAbs / tupleProd s_st.2.2 ∈ I_M
                      · by_cases hr_in : s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 ∈ I_M
                        · by_cases hn_in : s'_st.2.1.2.natAbs ∈ I_N₀
                          · by_cases hs_in : s_st.2.1.2.natAbs ∈ I_N₀
                            · by_cases ht_gt : C_psi * Y <
                                  |((det2 s_st.2.1 s'_st.2.1 /
                                    ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) : ℤ) : ℝ)|
                              · rw [H_min_eq_zero_of_abs_gt hY hψ_supp ht_gt]; ring
                              · push Not at ht_gt
                                by_cases ha_ok : Y ≤ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ∧
                                    ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ≤ 4 * Y
                                · have hb_bad : ¬ (Y ≤ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ∧
                                      ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ≤ 4 * Y) :=
                                    fun hb_ok => hsupp_op ⟨hm_in, hr_in, hn_in, hs_in, ht_gt,
                                      ha_ok.1, ha_ok.2, hb_ok⟩
                                  have hηb : η_Y (∏ i, b_vec i) = 0 := by
                                    by_contra hne; exact hb_bad (hη_supp _ hne)
                                  simp [hηb]
                                · have hηa : η_Y (∏ i, a_vec i) = 0 := by
                                    by_contra hne; exact ha_ok (hη_supp _ hne)
                                  simp [hηa]
                            · have hβ2 : β₂ s_st.2.1.2.natAbs = 0 := by
                                by_contra hne; exact hs_in (hβ₂_supp _ hne)
                              simp [hβ2]
                          · have hβ1 : β₁ s'_st.2.1.2.natAbs = 0 := by
                              by_contra hne; exact hn_in (hβ₁_supp _ hne)
                            simp [hβ1]
                        · have hα2 : α₂ (s'_st.2.1.1.natAbs / tupleProd s'_st.2.2) = 0 := by
                            by_contra hne; exact hr_in (hα₂_supp _ hne)
                          simp [hα2]
                      · have hα1 : α₁ (s_st.2.1.1.natAbs / tupleProd s_st.2.2) = 0 := by
                          by_contra hne; exact hm_in (hα₁_supp _ hne)
                        simp [hα1]
                  · conv_lhs => simp only [eq_false hc'_eq, ↓reduceIte, mul_zero]
                    symm; simp only [eq_false hc'_eq, false_and, and_false, ↓reduceIte]
                · conv_lhs => simp only [eq_false ha_mem, ↓reduceIte, mul_zero]
                  symm; simp only [eq_false ha_mem, false_and, and_false, ↓reduceIte]
              · conv_lhs => simp only [eq_false hcond, ↓reduceIte, mul_zero]
                symm
                refine Finset.sum_eq_zero fun a_vec _ => ?_
                have hfalse : ¬ (s_st.1 = s'_st.1 ∧
                    (∀ i, b_vec i ∈ s_st.2.2 i) ∧ (∀ i, a_vec i ∈ P i \ s_st.2.2 i) ∧
                    s'_st.2.2 = (fun i => insert (a_vec i) ((s_st.2.2 i).erase (b_vec i))) ∧
                    D ≤ (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) ∧
                    (tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℝ) < 2 * D ∧
                    ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣
                      det2 s_st.2.1 s'_st.2.1 ∧
                    (∃ hv : IsPhysical h s_st.2.1, s_st.1 = (vecClass_isUnit hv).unit) ∧
                    (∃ hv' : IsPhysical h s'_st.2.1, s'_st.1 = (vecClass_isUnit hv').unit) ∧
                    s_st.2.1.1.natAbs / tupleProd s_st.2.2 ∈ I_M ∧
                    s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 ∈ I_M ∧
                    s'_st.2.1.2.natAbs ∈ I_N₀ ∧ s_st.2.1.2.natAbs ∈ I_N₀ ∧
                    |((det2 s_st.2.1 s'_st.2.1 /
                        ((tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤
                      C_psi * Y ∧
                    Y ≤ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, a_vec i : ℕ) : ℝ) ≤ 4 * Y ∧
                    Y ≤ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ∧ ((∏ i : Fin k, b_vec i : ℕ) : ℝ) ≤ 4 * Y) :=
                  fun h => hcond ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
                dsimp only [D] at hfalse
                simp only [eq_false hfalse, ↓reduceIte]
            · conv_lhs => simp only [eq_false hb_mem, ↓reduceIte, mul_zero]
              symm
              refine Finset.sum_eq_zero fun a_vec _ => ?_
              simp only [eq_false hb_mem, false_and, and_false, ↓reduceIte]
          · conv_lhs => simp only [eq_false hκ2, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun b_vec _ => Finset.sum_eq_zero fun a_vec _ => ?_
            have hno : ¬ ∃ hv'0 : IsPhysical h s'_st.2.1, s'_st.1 = (vecClass_isUnit hv'0).unit :=
              fun ⟨_, hEq⟩ => hκ2 hEq
            simp only [hno, false_and, and_false, ↓reduceIte]
        · conv_lhs => simp only [hv', ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun b_vec _ => Finset.sum_eq_zero fun a_vec _ => ?_
          have hno : ¬ ∃ hv'0 : IsPhysical h s'_st.2.1, s'_st.1 = (vecClass_isUnit hv'0).unit :=
            fun ⟨h0, _⟩ => hv' h0
          simp only [hno, false_and, and_false, ↓reduceIte]
      · conv_lhs => simp only [eq_false hκ1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b_vec _ => Finset.sum_eq_zero fun a_vec _ => ?_
        have hno : ¬ ∃ hv0 : IsPhysical h s_st.2.1, s_st.1 = (vecClass_isUnit hv0).unit :=
          fun ⟨_, hEq⟩ => hκ1 hEq
        simp only [hno, false_and, and_false, ↓reduceIte]
    · conv_lhs => simp only [hv, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun b_vec _ => Finset.sum_eq_zero fun a_vec _ => ?_
      have hno : ¬ ∃ hv0 : IsPhysical h s_st.2.1, s_st.1 = (vecClass_isUnit hv0).unit :=
        fun ⟨h0, _⟩ => hv h0
      simp only [hno, false_and, and_false, ↓reduceIte]
  · conv_lhs => simp only [eq_false hκ, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b_vec _ => Finset.sum_eq_zero fun a_vec _ => ?_
    simp only [eq_false hκ, false_and, ↓reduceIte]

/-- **Exact Auxiliary Padding Identity (`rev1` Lemma 4.6, algebraic core)**:
summing `(1 / D) * ⟨f_D, T_D g_D⟩_κ` over dyadic scales `D = 2^j` (`j ∈ J_scales`) covering all
padding products `d ∈ padTuples P J` reproduces `Q_Y_min_restricted` term-by-term weighted by
the exact padding mass `padMass P J V_i (a * b * n * s)`. -/
theorem lemma46_exact_padding_identity {k z : ℕ} (hk : 1 ≤ k) (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {L_val A₀ Y M N₀ C_psi : ℝ}
    (hY : 0 < Y) (hM : 1 ≤ M) (hN₀ : 0 < N₀)
    (hC_psi_Y_le_z : C_psi * Y ≤ (z : ℝ))
    (hV_ne : (∏ i : Fin k, V_i i) ≠ 0)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_cop_h : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    (η_Y : ℕ → ℝ) (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (hIM : ∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ isRough z m ∧ Nat.Coprime m h)
    (hIN₀ : ∀ n ∈ I_N₀, N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₀ ∧ Nat.Coprime n h)
    (hα₁_supp : ∀ m, α₁ m ≠ 0 → m ∈ I_M) (hα₂_supp : ∀ r, α₂ r ≠ 0 → r ∈ I_M)
    (hβ₁_supp : ∀ n, β₁ n ≠ 0 → n ∈ I_N₀) (hβ₂_supp : ∀ s, β₂ s ≠ 0 → s ∈ I_N₀)
    (J_scales : Finset ℤ)
    (hJ_cover : ∀ d_t ∈ padTuples P J, ∃ j ∈ J_scales,
      (2 : ℝ) ^ j ≤ (tupleProd d_t : ℝ) ∧ (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ j) :
    ∑ j ∈ J_scales,
      (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
        physWeightedInner (kappaJHetero J V_i)
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
          (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
            (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) =
    ((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) *
      ∑ a_vec ∈ Fintype.piFinset P, ∑ b_vec ∈ Fintype.piFinset P,
        let a : ℕ := ∏ i : Fin k, a_vec i
        let b : ℕ := ∏ i : Fin k, b_vec i
        if Nat.Coprime a b then
          ∑ m ∈ I_M, ∑ r ∈ I_M, ∑ n ∈ I_N₀, ∑ s ∈ I_N₀,
            let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
            if Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0 then
              ((η_Y a * η_Y b : ℝ) : ℂ) *
                (α₁ m * starRingEnd ℂ (α₂ r) * β₁ n * starRingEnd ℂ (β₂ s)) *
                H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ) *
                (padMass P J V_i (a * b * n * s) : ℂ)
            else 0
        else 0 := by
  have hM_pos : 0 < M := by linarith
  rw [lemma46_rhs_eq h P J V_i hY η_Y hη_supp ψ₁ hψ_supp I_M I_N₀ α₁ α₂ β₁ β₂]
  have hLHS :
      ∑ j ∈ J_scales,
        (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
          physWeightedInner (kappaJHetero J V_i)
            (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
            (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
              (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) =
      ∑ p ∈ J_scales.sigma (lemma46ScaleTuple h P J Y M N₀ C_psi I_M I_N₀),
        lemma46TermOp h J V_i L_val A₀ Y η_Y ψ₁ α₁ α₂ β₁ β₂ p := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ =>
      lemma46_lhs_scale_eq h P J V_i hY η_Y hη_supp ψ₁ hψ_supp I_M I_N₀ α₁ α₂ β₁ β₂
        hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp j
  rw [hLHS]
  let RawState := (ZMod h)ˣ × Vec2 × (Fin k → Finset ℕ)
  let to7 : (Σ _j : ℤ, RawState × RawState × (Fin k → ℕ) × (Fin k → ℕ)) →
      ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Finset ℕ) × ℕ × ℕ × ℕ × ℕ) :=
    fun p =>
      let s_st := p.2.1
      let s'_st := p.2.2.1
      let b_vec := p.2.2.2.1
      let a_vec := p.2.2.2.2
      (a_vec, b_vec, fun i => (s_st.2.2 i).erase (b_vec i),
        s_st.2.1.1.natAbs / tupleProd s_st.2.2,
        s'_st.2.1.1.natAbs / tupleProd s'_st.2.2,
        s'_st.2.1.2.natAbs, s_st.2.1.2.natAbs)
  let from7 : ((Fin k → ℕ) × (Fin k → ℕ) × (Fin k → Finset ℕ) × ℕ × ℕ × ℕ × ℕ) →
      (Σ _j : ℤ, RawState × RawState × (Fin k → ℕ) × (Fin k → ℕ)) :=
    fun x =>
      let a_vec := x.1
      let b_vec := x.2.1
      let d_t := x.2.2.1
      let m := x.2.2.2.1
      let r := x.2.2.2.2.1
      let n := x.2.2.2.2.2.1
      let s := x.2.2.2.2.2.2
      let a := ∏ i : Fin k, a_vec i
      let b := ∏ i : Fin k, b_vec i
      let d := tupleProd d_t
      let j : ℤ := if hd : d_t ∈ padTuples P J then (hJ_cover d_t hd).choose else 0
      let v : Vec2 := (((b * d * m : ℕ) : ℤ), (s : ℤ))
      let v' : Vec2 := (((a * d * r : ℕ) : ℤ), (n : ℤ))
      let κ : (ZMod h)ˣ := if hv : IsPhysical h v then (vecClass_isUnit hv).unit else 1
      let c : Fin k → Finset ℕ := fun i => insert (b_vec i) (d_t i)
      let c' : Fin k → Finset ℕ := fun i => insert (a_vec i) (d_t i)
      ⟨j, ((κ, v, c), (κ, v', c'), b_vec, a_vec)⟩
  refine Finset.sum_nbij' to7 from7 ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, s_st, s'_st, b_vec, a_vec⟩ hp
    simp only [Finset.mem_sigma, lemma46ScaleTuple, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨hj_sc, ⟨⟨hs_st, hs'_st, hb_P, ha_P⟩,
      hκ_eq, hb_c, ha_Pc, hc'_eq, hD_lo, hD_hi, hdvd_det, ⟨hv, hκ1⟩, ⟨hv', hκ2⟩,
      hm_in, hr_in, hn_in, hs_in, ht_le, ha_lo, ha_hi, hb_lo, hb_hi⟩⟩
    unfold physStateFinset activeTuples at hs_st hs'_st
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_powersetCard] at hs_st hs'_st
    rcases hs_st with ⟨⟨_, hu_box, hc_act⟩, _, hc_dvd⟩
    rcases hs'_st with ⟨⟨_, hu'_box, hc'_act⟩, _, hc'_dvd⟩
    set u := s_st.2.1; set c := s_st.2.2; set u' := s'_st.2.1; set c' := s'_st.2.2
    set d_t : Fin k → Finset ℕ := fun i => (c i).erase (b_vec i)
    set d : ℕ := tupleProd d_t
    set a : ℕ := ∏ i : Fin k, a_vec i; set b : ℕ := ∏ i : Fin k, b_vec i
    set m : ℕ := u.1.natAbs / tupleProd c; set r : ℕ := u'.1.natAbs / tupleProd c'
    set n : ℕ := u'.2.natAbs; set s : ℕ := u.2.natAbs
    have hd_pad : d_t ∈ padTuples P J := by
      unfold padTuples; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_powersetCard]
      refine ⟨fun p hp => (hc_act i).1 (Finset.mem_of_mem_erase hp), ?_⟩
      rw [Finset.card_erase_of_mem (hb_c i), (hc_act i).2]; omega
    have hprod_c : tupleProd c = b * d := (tupleProd_erase_mul hb_c).symm
    have ha_not_dt : ∀ i, a_vec i ∉ d_t i := fun i h =>
      (Finset.mem_sdiff.mp (ha_Pc i)).2 (Finset.mem_of_mem_erase h)
    have hprod_c' : tupleProd c' = a * d := by
      rw [hc'_eq]; exact tupleProd_insert_of_notMem ha_not_dt
    have hu1_pos : 0 < u.1 := by linarith [hv.2.2.2]
    have hu'1_pos : 0 < u'.1 := by linarith [hv'.2.2.2]
    have hu2_pos : 0 < u.2 := by
      have : (0 : ℝ) < (u.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hu_box).2.2.1
      exact_mod_cast this
    have hu'2_pos : 0 < u'.2 := by
      have : (0 : ℝ) < (u'.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hu'_box).2.2.1
      exact_mod_cast this
    have hu1_eq : u.1 = ((b * d * m : ℕ) : ℤ) := by
      have hdvd_nat : tupleProd c ∣ u.1.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hc_dvd
      have hnat : u.1.natAbs = b * d * m := by dsimp only [m]; rw [← hprod_c, Nat.mul_div_cancel' hdvd_nat]
      rw [← hnat, Int.natCast_natAbs, abs_of_pos hu1_pos]
    have hu'1_eq : u'.1 = ((a * d * r : ℕ) : ℤ) := by
      have hdvd_nat : tupleProd c' ∣ u'.1.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hc'_dvd
      have hnat : u'.1.natAbs = a * d * r := by dsimp only [r]; rw [← hprod_c', Nat.mul_div_cancel' hdvd_nat]
      rw [← hnat, Int.natCast_natAbs, abs_of_pos hu'1_pos]
    have hu2_eq : u.2 = (s : ℤ) := by dsimp only [s]; rw [Int.natCast_natAbs, abs_of_pos hu2_pos]
    have hu'2_eq : u'.2 = (n : ℤ) := by dsimp only [n]; rw [Int.natCast_natAbs, abs_of_pos hu'2_pos]
    have hdet_eq : det2 u u' = (d : ℤ) * ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) := by
      unfold det2; rw [hu1_eq, hu'1_eq, hu2_eq, hu'2_eq]; push_cast; ring
    have hcop_ab : Nat.Coprime a b := (coprime_prod_iff_ne hP_prime hP_disj ha_P hb_P).mpr fun i heq =>
      (Finset.mem_sdiff.mp (ha_Pc i)).2 (heq ▸ hb_c i)
    have hcop_da : Nat.Coprime d a :=
      (coprime_tupleProd_prod_iff_notMem hP_prime hP_disj hd_pad ha_P).mpr ha_not_dt
    have hcop_db : Nat.Coprime d b :=
      (coprime_tupleProd_prod_iff_notMem hP_prime hP_disj hd_pad hb_P).mpr fun i =>
        Finset.notMem_erase (b_vec i) (c i)
    have hprim_u : Nat.Coprime (b * d * m) s := by
      have h1 := hv.1; unfold IsPrimitive at h1; rw [hu1_eq, hu2_eq, Int.gcd_natCast_natCast] at h1; exact h1
    have hprim_u' : Nat.Coprime (a * d * r) n := by
      have h1 := hv'.1; unfold IsPrimitive at h1; rw [hu'1_eq, hu'2_eq, Int.gcd_natCast_natCast] at h1; exact h1
    have hcop_bs : Nat.Coprime b s := Nat.Coprime.coprime_dvd_left ⟨d * m, by ring⟩ hprim_u
    have hcop_ds : Nat.Coprime d s := Nat.Coprime.coprime_dvd_left ⟨b * m, by ring⟩ hprim_u
    have hcop_an : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left ⟨d * r, by ring⟩ hprim_u'
    have hcop_dn : Nat.Coprime d n := Nat.Coprime.coprime_dvd_left ⟨a * r, by ring⟩ hprim_u'
    have hcop_d_all : Nat.Coprime d (a * b * n * s) :=
      ((hcop_da.mul_right hcop_db).mul_right hcop_dn).mul_right hcop_ds
    have hd_pos : 0 < d := tupleProd_pos_of_mem hP_prime hd_pad
    have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hh_dvd_t : (h : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) := by
      rw [hdet_eq] at hdvd_det; exact (mul_dvd_mul_iff_left hd_ne).mp hdvd_det
    have hdiv_eq : det2 u u' / ((d : ℤ) * (h : ℤ)) =
        ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (h : ℤ) := by
      rw [hdet_eq, Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hd_pos)]
    have hb_ge2 : 2 ≤ b := by
      let i0 : Fin k := ⟨0, hk⟩
      have hpr0 : (b_vec i0).Prime := hP_prime i0 _ (Fintype.mem_piFinset.mp hb_P i0)
      have hb_pos : 0 < b := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp hb_P i)).pos
      exact le_trans hpr0.two_le (Nat.le_of_dvd hb_pos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)))
    have hb_sm : isSmooth z b := by
      refine ⟨Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp hb_P i)).pos,
        fun p hp hdvd => ?_⟩
      obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hbi : b_vec i ∈ P i := Fintype.mem_piFinset.mp hb_P i
      exact (Nat.prime_dvd_prime_iff_eq hp (hP_prime i _ hbi)).mp hi ▸ hP_le_z i _ hbi
    have ht_ne : (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) ≠ 0 :=
      det_ne_zero_of_coprime_bs hcop_ab hcop_bs hb_ge2 hb_sm (hIM r hr_in).2.2.1
    simp only [Finset.mem_filter, Finset.mem_product, lemma46Valid7, to7]
    refine ⟨⟨ha_P, hb_P, hd_pad, hm_in, hr_in, hn_in, hs_in⟩,
      hcop_ab, hcop_bs, hcop_an, hcop_d_all, hh_dvd_t, ht_ne, ?_, ha_lo, ha_hi, hb_lo, hb_hi⟩
    rwa [← hdiv_eq]
  · rintro ⟨a_vec, b_vec, d_t, m, r, n, s⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, lemma46Valid7] at hx
    rcases hx with ⟨⟨ha_P, hb_P, hd_pad, hm_in, hr_in, hn_in, hs_in⟩,
      hcop_ab, hcop_bs, hcop_an, hcop_d_all, hh_dvd_t, ht_ne, ht_le, ha_lo, ha_hi, hb_lo, hb_hi⟩
    set a := ∏ i : Fin k, a_vec i; set b := ∏ i : Fin k, b_vec i; set d := tupleProd d_t
    set t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    set v : Vec2 := (((b * d * m : ℕ) : ℤ), (s : ℤ))
    set v' : Vec2 := (((a * d * r : ℕ) : ℤ), (n : ℤ))
    set c : Fin k → Finset ℕ := fun i => insert (b_vec i) (d_t i)
    set c' : Fin k → Finset ℕ := fun i => insert (a_vec i) (d_t i)
    have hcop_da : Nat.Coprime d a := Nat.Coprime.coprime_dvd_right ⟨b * n * s, by ring⟩ hcop_d_all
    have hcop_db : Nat.Coprime d b := Nat.Coprime.coprime_dvd_right ⟨a * n * s, by ring⟩ hcop_d_all
    have hb_not_dt : ∀ i, b_vec i ∉ d_t i :=
      (coprime_tupleProd_prod_iff_notMem hP_prime hP_disj hd_pad hb_P).mp hcop_db
    have ha_not_dt : ∀ i, a_vec i ∉ d_t i :=
      (coprime_tupleProd_prod_iff_notMem hP_prime hP_disj hd_pad ha_P).mp hcop_da
    have ha_ne_b : ∀ i, a_vec i ≠ b_vec i :=
      (coprime_prod_iff_ne hP_prime hP_disj ha_P hb_P).mp hcop_ab
    have hc_act : c ∈ activeTuples P J := by
      unfold activeTuples; rw [Fintype.mem_piFinset]; intro i
      have hdi := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hd_pad i)
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset (Fintype.mem_piFinset.mp hb_P i) hdi.1,
        by rw [Finset.card_insert_of_notMem (hb_not_dt i), hdi.2]⟩
    have hc'_act : c' ∈ activeTuples P J := by
      unfold activeTuples; rw [Fintype.mem_piFinset]; intro i
      have hdi := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hd_pad i)
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset (Fintype.mem_piFinset.mp ha_P i) hdi.1,
        by rw [Finset.card_insert_of_notMem (ha_not_dt i), hdi.2]⟩
    have hprod_c : tupleProd c = b * d := tupleProd_insert_of_notMem hb_not_dt
    have hprod_c' : tupleProd c' = a * d := tupleProd_insert_of_notMem ha_not_dt
    have ha_pos : 0 < a := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp ha_P i)).pos
    have hb_pos : 0 < b := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp hb_P i)).pos
    have hd_pos : 0 < d := tupleProd_pos_of_mem hP_prime hd_pad
    have hm_ge2 : 2 ≤ m := by
      have : 1 < m := by exact_mod_cast (lt_of_le_of_lt hM (hIM m hm_in).1)
      omega
    have hr_ge2 : 2 ≤ r := by
      have : 1 < r := by exact_mod_cast (lt_of_le_of_lt hM (hIM r hr_in).1)
      omega
    have hcop_ah : Nat.Coprime a h :=
      Nat.coprime_prod_left_iff.mpr fun i _ => hP_cop_h i _ (Fintype.mem_piFinset.mp ha_P i)
    have hcop_bh : Nat.Coprime b h :=
      Nat.coprime_prod_left_iff.mpr fun i _ => hP_cop_h i _ (Fintype.mem_piFinset.mp hb_P i)
    have hcop_dh : Nat.Coprime d h :=
      tupleProd_coprime_of_forall fun i p hp =>
        hP_cop_h i p ((Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hd_pad i)).1 hp)
    have hcop_all_h : Nat.Coprime (b * d * m * s * a * r * n) h :=
      (((((hcop_bh.mul_left hcop_dh).mul_left (hIM m hm_in).2.2.2).mul_left
        (hIN₀ s hs_in).2.2).mul_left hcop_ah).mul_left (hIM r hr_in).2.2.2).mul_left (hIN₀ n hn_in).2.2
    set t_tilde : ℤ := t / (h : ℤ)
    have ht_eq : t = (h : ℤ) * t_tilde := (Int.mul_ediv_cancel' hh_dvd_t).symm
    have ht_tilde_pos : 0 < |t_tilde| := by
      rw [abs_pos]; intro h0; rw [h0, mul_zero] at ht_eq; exact ht_ne ht_eq
    have ht_tilde_le : |t_tilde| ≤ (z : ℤ) := by
      have hR : ((|t_tilde| : ℤ) : ℝ) ≤ (z : ℝ) := by
        rw [Int.cast_abs]; exact le_trans ht_le hC_psi_Y_le_z
      exact_mod_cast hR
    have hv_ge2 : 2 ≤ b * d * m :=
      le_trans hm_ge2 (Nat.le_mul_of_pos_left m (Nat.mul_pos hb_pos hd_pos))
    have hv'_ge2 : 2 ≤ a * d * r :=
      le_trans hr_ge2 (Nat.le_mul_of_pos_left r (Nat.mul_pos ha_pos hd_pos))
    have hphys := padded_vectors_physical hcop_ab hcop_bs hcop_an hcop_d_all
      (hIM m hm_in).2.2.1 (hIM r hr_in).2.2.1 hcop_all_h rfl ht_eq ht_tilde_pos ht_tilde_le
      hv_ge2 hv'_ge2
    have hv_cast : ((b : ℤ) * (d : ℤ) * (m : ℤ), (s : ℤ)) = v := by dsimp only [v]; push_cast; rfl
    have hv'_cast : ((a : ℤ) * (d : ℤ) * (r : ℤ), (n : ℤ)) = v' := by dsimp only [v']; push_cast; rfl
    rw [hv_cast, hv'_cast] at hphys
    rcases hphys with ⟨hv, hv', hdet_eq⟩
    have hcls_eq : (vecClass_isUnit hv).unit = (vecClass_isUnit hv').unit := by
      apply Units.ext
      simp only [IsUnit.unit_spec]
      exact (dvd_det2_iff_vecClass_eq hv hv').mp (by rw [hdet_eq]; exact dvd_mul_of_dvd_right hh_dvd_t _)
    set j : ℤ := (hJ_cover d_t hd_pad).choose
    rcases (hJ_cover d_t hd_pad).choose_spec with ⟨hj_sc, hD_lo, hD_hi⟩
    set D : ℝ := (2 : ℝ) ^ j
    have hD_pos : 0 < D := zpow_pos (by norm_num) j
    have hv_box : v ∈ physBox (D * Y * M) N₀ := by
      rw [mem_physBox_iff]; dsimp only [v]; push_cast
      have hm_lo := (hIM m hm_in).1; have hm_hi := (hIM m hm_in).2.1
      have hs_lo := (hIN₀ s hs_in).1; have hs_hi := (hIN₀ s hs_in).2.1
      have hbd_lo : D * Y ≤ (b : ℝ) * (d : ℝ) := by
        calc D * Y ≤ (d : ℝ) * (b : ℝ) := mul_le_mul hD_lo hb_lo hY.le (by positivity)
          _ = (b : ℝ) * (d : ℝ) := mul_comm _ _
      have hbd_hi : (b : ℝ) * (d : ℝ) ≤ 8 * D * Y := by
        calc (b : ℝ) * (d : ℝ) ≤ (4 * Y) * (2 * D) :=
              mul_le_mul hb_hi (le_of_lt hD_hi) (Nat.cast_nonneg d) (by positivity)
          _ = 8 * D * Y := by ring
      refine ⟨?_, ?_, le_of_lt hs_lo, hs_hi⟩
      · exact le_trans (mul_le_mul_of_nonneg_right hbd_lo hM_pos.le)
          (mul_le_mul_of_nonneg_left (le_of_lt hm_lo) (by positivity))
      · calc (b : ℝ) * (d : ℝ) * (m : ℝ) ≤ (8 * D * Y) * (2 * M) :=
              mul_le_mul hbd_hi hm_hi (Nat.cast_nonneg m) (by positivity)
          _ = 16 * (D * Y * M) := by ring
    have hv'_box : v' ∈ physBox (D * Y * M) N₀ := by
      rw [mem_physBox_iff]; dsimp only [v']; push_cast
      have hr_lo := (hIM r hr_in).1; have hr_hi := (hIM r hr_in).2.1
      have hn_lo := (hIN₀ n hn_in).1; have hn_hi := (hIN₀ n hn_in).2.1
      have had_lo : D * Y ≤ (a : ℝ) * (d : ℝ) := by
        calc D * Y ≤ (d : ℝ) * (a : ℝ) := mul_le_mul hD_lo ha_lo hY.le (by positivity)
          _ = (a : ℝ) * (d : ℝ) := mul_comm _ _
      have had_hi : (a : ℝ) * (d : ℝ) ≤ 8 * D * Y := by
        calc (a : ℝ) * (d : ℝ) ≤ (4 * Y) * (2 * D) :=
              mul_le_mul ha_hi (le_of_lt hD_hi) (Nat.cast_nonneg d) (by positivity)
          _ = 8 * D * Y := by ring
      refine ⟨?_, ?_, le_of_lt hn_lo, hn_hi⟩
      · exact le_trans (mul_le_mul_of_nonneg_right had_lo hM_pos.le)
          (mul_le_mul_of_nonneg_left (le_of_lt hr_lo) (by positivity))
      · calc (a : ℝ) * (d : ℝ) * (r : ℝ) ≤ (8 * D * Y) * (2 * M) :=
              mul_le_mul had_hi hr_hi (Nat.cast_nonneg r) (by positivity)
          _ = 16 * (D * Y * M) := by ring
    have hst_mem : ((vecClass_isUnit hv).unit, v, c) ∈ physStateFinset h P J (D * Y * M) N₀ := by
      unfold physStateFinset
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨⟨hv_box, hc_act⟩, ?_, ?_⟩
      · simpa only [IsUnit.unit_spec] using hv.isLatticePrimitive
      · rw [hprod_c]; dsimp only [v]; exact ⟨(m : ℤ), by push_cast; ring⟩
    have hst'_mem : ((vecClass_isUnit hv).unit, v', c') ∈ physStateFinset h P J (D * Y * M) N₀ := by
      unfold physStateFinset
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨⟨hv'_box, hc'_act⟩, ?_, ?_⟩
      · rw [hcls_eq]; simpa only [IsUnit.unit_spec] using hv'.isLatticePrimitive
      · rw [hprod_c']; dsimp only [v']; exact ⟨(r : ℤ), by push_cast; ring⟩
    have herase_c : (fun i => (c i).erase (b_vec i)) = d_t :=
      funext fun i => Finset.erase_insert (hb_not_dt i)
    have hfrom7 : from7 (a_vec, b_vec, d_t, m, r, n, s) =
        ⟨j, (((vecClass_isUnit hv).unit, v, c), ((vecClass_isUnit hv).unit, v', c'), b_vec, a_vec)⟩ := by
      dsimp only [from7]
      have hv_raw : IsPhysical h ((((∏ i, b_vec i) * tupleProd d_t * m : ℕ) : ℤ), (s : ℤ)) := hv
      simp only [hd_pad, hv_raw, ↓reduceDIte]
      rfl
    rw [hfrom7]
    simp only [Finset.mem_sigma, lemma46ScaleTuple, Finset.mem_filter, Finset.mem_product]
    refine ⟨hj_sc, ⟨hst_mem, hst'_mem, hb_P, ha_P⟩, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ha_lo, ha_hi, hb_lo, hb_hi⟩
    · intro i; exact Finset.mem_insert_self (b_vec i) (d_t i)
    · intro i
      rw [Finset.mem_sdiff]
      refine ⟨Fintype.mem_piFinset.mp ha_P i, fun hmem => ?_⟩
      rcases Finset.mem_insert.mp hmem with heq | hdt
      · exact ha_ne_b i heq
      · exact ha_not_dt i hdt
    · funext i; exact congrArg (insert (a_vec i)) (Finset.erase_insert (hb_not_dt i)).symm
    · rw [herase_c]; exact hD_lo
    · rw [herase_c]; exact hD_hi
    · rw [herase_c, hdet_eq]; exact mul_dvd_mul_left (d : ℤ) hh_dvd_t
    · exact ⟨hv, trivial⟩
    · exact ⟨hv', hcls_eq⟩
    · dsimp only [v]; rw [Int.natAbs_natCast, hprod_c, Nat.mul_div_cancel_left m (Nat.mul_pos hb_pos hd_pos)]
      exact hm_in
    · dsimp only [v']; rw [Int.natAbs_natCast, hprod_c', Nat.mul_div_cancel_left r (Nat.mul_pos ha_pos hd_pos)]
      exact hr_in
    · dsimp only [v']; rw [Int.natAbs_natCast]; exact hn_in
    · dsimp only [v]; rw [Int.natAbs_natCast]; exact hs_in
    · rw [herase_c, hdet_eq, Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hd_pos)]
      exact ht_le
  · rintro ⟨j, s_st, s'_st, b_vec, a_vec⟩ hp
    simp only [Finset.mem_sigma, lemma46ScaleTuple, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨_, ⟨⟨hs_st, hs'_st, _, _⟩,
      hκ_eq, hb_c, ha_Pc, hc'_eq, hD_lo, hD_hi, _, ⟨hv, hκ1⟩, ⟨hv', _⟩, _, _, _, _, _, _, _, _, _⟩⟩
    unfold physStateFinset activeTuples at hs_st hs'_st
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_powersetCard] at hs_st hs'_st
    rcases hs_st with ⟨⟨_, hu_box, hc_act⟩, _, hc_dvd⟩
    rcases hs'_st with ⟨⟨_, hu'_box, _⟩, _, hc'_dvd⟩
    set d_t : Fin k → Finset ℕ := fun i => (s_st.2.2 i).erase (b_vec i)
    have hd_pad : d_t ∈ padTuples P J := by
      unfold padTuples; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_powersetCard]
      refine ⟨fun p hp => (hc_act i).1 (Finset.mem_of_mem_erase hp), ?_⟩
      rw [Finset.card_erase_of_mem (hb_c i), (hc_act i).2]; omega
    have hj_eq : (hJ_cover d_t hd_pad).choose = j :=
      dyadic_scale_unique ⟨(hJ_cover d_t hd_pad).choose_spec.2.1, (hJ_cover d_t hd_pad).choose_spec.2.2⟩
        ⟨hD_lo, hD_hi⟩
    have hc_eq : (fun i => insert (b_vec i) (d_t i)) = s_st.2.2 :=
      funext fun i => Finset.insert_erase (hb_c i)
    have hu1_pos : 0 < s_st.2.1.1 := by linarith [hv.2.2.2]
    have hu'1_pos : 0 < s'_st.2.1.1 := by linarith [hv'.2.2.2]
    have hu2_pos : 0 < s_st.2.1.2 := by
      have : (0 : ℝ) < (s_st.2.1.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hu_box).2.2.1
      exact_mod_cast this
    have hu'2_pos : 0 < s'_st.2.1.2 := by
      have : (0 : ℝ) < (s'_st.2.1.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hu'_box).2.2.1
      exact_mod_cast this
    have hv_eq : ((((∏ i, b_vec i) * tupleProd d_t * (s_st.2.1.1.natAbs / tupleProd s_st.2.2) : ℕ) : ℤ),
        (s_st.2.1.2.natAbs : ℤ)) = s_st.2.1 := by
      have hprod_c : (∏ i, b_vec i) * tupleProd d_t = tupleProd s_st.2.2 := tupleProd_erase_mul hb_c
      have hdvd_nat : tupleProd s_st.2.2 ∣ s_st.2.1.1.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hc_dvd
      rw [hprod_c, Nat.mul_div_cancel' hdvd_nat]
      ext <;> dsimp only <;> rw [Int.natCast_natAbs]
      · exact abs_of_pos hu1_pos
      · exact abs_of_pos hu2_pos
    have ha_not_dt : ∀ i, a_vec i ∉ d_t i := fun i h =>
      (Finset.mem_sdiff.mp (ha_Pc i)).2 (Finset.mem_of_mem_erase h)
    have hv'_eq : ((((∏ i, a_vec i) * tupleProd d_t * (s'_st.2.1.1.natAbs / tupleProd s'_st.2.2) : ℕ) : ℤ),
        (s'_st.2.1.2.natAbs : ℤ)) = s'_st.2.1 := by
      have hprod_c' : (∏ i, a_vec i) * tupleProd d_t = tupleProd s'_st.2.2 := by
        rw [hc'_eq]; exact (tupleProd_insert_of_notMem ha_not_dt).symm
      have hdvd_nat : tupleProd s'_st.2.2 ∣ s'_st.2.1.1.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hc'_dvd
      rw [hprod_c', Nat.mul_div_cancel' hdvd_nat]
      ext <;> dsimp only <;> rw [Int.natCast_natAbs]
      · exact abs_of_pos hu'1_pos
      · exact abs_of_pos hu'2_pos
    have hphys_v : IsPhysical h
        ((((∏ i, b_vec i) * tupleProd d_t * (s_st.2.1.1.natAbs / tupleProd s_st.2.2) : ℕ) : ℤ),
          (s_st.2.1.2.natAbs : ℤ)) := hv_eq.symm ▸ hv
    have hκ_match : (vecClass_isUnit hphys_v).unit = s_st.1 := by
      rw [hκ1]
      apply Units.ext
      simp only [IsUnit.unit_spec]
      unfold vecClass
      rw [hv_eq]
    dsimp only [from7, to7]
    have hd_pad' : (fun i => (s_st.2.2 i).erase (b_vec i)) ∈ padTuples P J := hd_pad
    have hphys_v' : IsPhysical h
        ((((∏ i, b_vec i) * tupleProd (fun i => (s_st.2.2 i).erase (b_vec i)) *
            (s_st.2.1.1.natAbs / tupleProd s_st.2.2) : ℕ) : ℤ),
          (s_st.2.1.2.natAbs : ℤ)) := hphys_v
    simp only [hd_pad', hphys_v', ↓reduceDIte]
    refine Sigma.ext hj_eq ?_
    rw [heq_eq_eq]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact Prod.ext hκ_match (Prod.ext hv_eq hc_eq)
    · exact Prod.ext (hκ_match.trans hκ_eq) (Prod.ext hv'_eq hc'_eq.symm)
  · rintro ⟨a_vec, b_vec, d_t, m, r, n, s⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, lemma46Valid7] at hx
    rcases hx with ⟨⟨ha_P, hb_P, hd_pad, _, _, _, _⟩, _, _, _, hcop_d_all, _, _, _, _, _, _, _⟩
    have hcop_da : Nat.Coprime (tupleProd d_t) (∏ i, a_vec i) :=
      Nat.Coprime.coprime_dvd_right ⟨(∏ i, b_vec i) * n * s, by ring⟩ hcop_d_all
    have hcop_db : Nat.Coprime (tupleProd d_t) (∏ i, b_vec i) :=
      Nat.Coprime.coprime_dvd_right ⟨(∏ i, a_vec i) * n * s, by ring⟩ hcop_d_all
    have hb_not_dt : ∀ i, b_vec i ∉ d_t i :=
      (coprime_tupleProd_prod_iff_notMem hP_prime hP_disj hd_pad hb_P).mp hcop_db
    have ha_not_dt : ∀ i, a_vec i ∉ d_t i :=
      (coprime_tupleProd_prod_iff_notMem hP_prime hP_disj hd_pad ha_P).mp hcop_da
    have ha_pos : 0 < ∏ i, a_vec i := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp ha_P i)).pos
    have hb_pos : 0 < ∏ i, b_vec i := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp hb_P i)).pos
    have hd_pos : 0 < tupleProd d_t := tupleProd_pos_of_mem hP_prime hd_pad
    simp only [to7, from7, Int.natAbs_natCast]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl)))))
    · funext i; exact Finset.erase_insert (hb_not_dt i)
    · rw [tupleProd_insert_of_notMem hb_not_dt, Nat.mul_div_cancel_left m (Nat.mul_pos hb_pos hd_pos)]
    · rw [tupleProd_insert_of_notMem ha_not_dt, Nat.mul_div_cancel_left r (Nat.mul_pos ha_pos hd_pos)]
  · rintro ⟨j, s_st, s'_st, b_vec, a_vec⟩ hp
    simp only [Finset.mem_sigma, lemma46ScaleTuple, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨_, ⟨⟨hs_st, hs'_st, _, _⟩,
      _, hb_c, ha_Pc, hc'_eq, _, _, _, ⟨hv, _⟩, ⟨hv', _⟩, _, _, _, _, _, _, _, _, _⟩⟩
    unfold physStateFinset activeTuples at hs_st hs'_st
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_powersetCard] at hs_st hs'_st
    rcases hs_st with ⟨⟨_, hu_box, hc_act⟩, _, hc_dvd⟩
    rcases hs'_st with ⟨⟨_, hu'_box, _⟩, _, hc'_dvd⟩
    set d_t : Fin k → Finset ℕ := fun i => (s_st.2.2 i).erase (b_vec i)
    set d : ℕ := tupleProd d_t
    have hd_pad : d_t ∈ padTuples P J := by
      unfold padTuples; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_powersetCard]
      refine ⟨fun p hp => (hc_act i).1 (Finset.mem_of_mem_erase hp), ?_⟩
      rw [Finset.card_erase_of_mem (hb_c i), (hc_act i).2]; omega
    have hd_pos : 0 < d := tupleProd_pos_of_mem hP_prime hd_pad
    have hD_ne : ((2 : ℝ) ^ j) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) j).ne'
    have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hweightR := padding_weight_identity_hetero J V_i hD_ne hd_neR hV_ne
    have hweightC :
        (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) * (kappaJHetero J V_i : ℂ) *
          ((1 / (shimProd J : ℝ) * (1 / (∏ i : Fin k, V_i i)) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ j / (d : ℝ)) : ℝ) : ℂ) =
        ((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) *
          ((((∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / (d : ℝ)) : ℝ) : ℂ) := by
      have hC := congrArg (fun x : ℝ => (x : ℂ)) hweightR
      push_cast at hC ⊢
      linear_combination hC
    have hu1_pos : 0 < s_st.2.1.1 := by linarith [hv.2.2.2]
    have hu'1_pos : 0 < s'_st.2.1.1 := by linarith [hv'.2.2.2]
    have hu2_pos : 0 < s_st.2.1.2 := by
      have : (0 : ℝ) < (s_st.2.1.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hu_box).2.2.1
      exact_mod_cast this
    have hu'2_pos : 0 < s'_st.2.1.2 := by
      have : (0 : ℝ) < (s'_st.2.1.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hu'_box).2.2.1
      exact_mod_cast this
    have ha_not_dt : ∀ i, a_vec i ∉ d_t i := fun i h =>
      (Finset.mem_sdiff.mp (ha_Pc i)).2 (Finset.mem_of_mem_erase h)
    have hu1_eq : s_st.2.1.1 = (((∏ i, b_vec i) * d * (s_st.2.1.1.natAbs / tupleProd s_st.2.2) : ℕ) : ℤ) := by
      have hprod_c : (∏ i, b_vec i) * d = tupleProd s_st.2.2 := tupleProd_erase_mul hb_c
      have hdvd_nat : tupleProd s_st.2.2 ∣ s_st.2.1.1.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hc_dvd
      rw [hprod_c, Nat.mul_div_cancel' hdvd_nat, Int.natCast_natAbs, abs_of_pos hu1_pos]
    have hu'1_eq : s'_st.2.1.1 = (((∏ i, a_vec i) * d * (s'_st.2.1.1.natAbs / tupleProd s'_st.2.2) : ℕ) : ℤ) := by
      have hprod_c' : (∏ i, a_vec i) * d = tupleProd s'_st.2.2 := by
        rw [hc'_eq]; exact (tupleProd_insert_of_notMem ha_not_dt).symm
      have hdvd_nat : tupleProd s'_st.2.2 ∣ s'_st.2.1.1.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hc'_dvd
      rw [hprod_c', Nat.mul_div_cancel' hdvd_nat, Int.natCast_natAbs, abs_of_pos hu'1_pos]
    have hu2_eq : s_st.2.1.2 = (s_st.2.1.2.natAbs : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hu2_pos]
    have hu'2_eq : s'_st.2.1.2 = (s'_st.2.1.2.natAbs : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hu'2_pos]
    have hdet_div :
        det2 s_st.2.1 s'_st.2.1 / ((d : ℤ) * (h : ℤ)) =
          (((∏ i, b_vec i : ℕ) : ℤ) * ((s_st.2.1.1.natAbs / tupleProd s_st.2.2 : ℕ) : ℤ) *
            (s'_st.2.1.2.natAbs : ℤ) -
           ((∏ i, a_vec i : ℕ) : ℤ) * ((s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 : ℕ) : ℤ) *
            (s_st.2.1.2.natAbs : ℤ)) / (h : ℤ) := by
      have hdet : det2 s_st.2.1 s'_st.2.1 =
          (d : ℤ) * (((∏ i, b_vec i : ℕ) : ℤ) * ((s_st.2.1.1.natAbs / tupleProd s_st.2.2 : ℕ) : ℤ) *
            (s'_st.2.1.2.natAbs : ℤ) -
           ((∏ i, a_vec i : ℕ) : ℤ) * ((s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 : ℕ) : ℤ) *
            (s_st.2.1.2.natAbs : ℤ)) := by
        unfold det2; conv_lhs => rw [hu1_eq, hu'1_eq, hu2_eq, hu'2_eq]
        push_cast; ring
      rw [hdet, Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hd_pos)]
    dsimp only [lemma46TermOp, lemma46Term7, to7]
    rw [hdet_div]
    set W_tail : ℂ :=
      ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
        (α₁ (s_st.2.1.1.natAbs / tupleProd s_st.2.2) *
          starRingEnd ℂ (α₂ (s'_st.2.1.1.natAbs / tupleProd s'_st.2.2)) *
          β₁ s'_st.2.1.2.natAbs * starRingEnd ℂ (β₂ s_st.2.1.2.natAbs)) *
        H_min L_val A₀ Y ψ₁
          ((((∏ i, b_vec i : ℕ) : ℤ) * ((s_st.2.1.1.natAbs / tupleProd s_st.2.2 : ℕ) : ℤ) *
              (s'_st.2.1.2.natAbs : ℤ) -
            ((∏ i, a_vec i : ℕ) : ℤ) * ((s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 : ℕ) : ℤ) *
              (s_st.2.1.2.natAbs : ℤ)) / (h : ℤ))
          ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
    have hmul_eq :
        ((((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) * (kappaJHetero J V_i : ℂ) *
          ((1 / (shimProd J : ℝ) * (1 / (∏ i : Fin k, V_i i)) : ℝ) : ℂ) *
          ((((2 : ℝ) ^ j / (d : ℝ)) : ℝ) : ℂ)) * W_tail =
        (((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) *
          ((((∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / (d : ℝ)) : ℝ) : ℂ)) * W_tail := by
      rw [hweightC]
    calc (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) * (kappaJHetero J V_i : ℂ) *
            ((1 / (shimProd J : ℝ) * (1 / (∏ i : Fin k, V_i i)) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ j / (d : ℝ)) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
            (α₁ (s_st.2.1.1.natAbs / tupleProd s_st.2.2) *
              starRingEnd ℂ (α₂ (s'_st.2.1.1.natAbs / tupleProd s'_st.2.2)) *
              β₁ s'_st.2.1.2.natAbs * starRingEnd ℂ (β₂ s_st.2.1.2.natAbs)) *
            H_min L_val A₀ Y ψ₁
              ((((∏ i, b_vec i : ℕ) : ℤ) * ((s_st.2.1.1.natAbs / tupleProd s_st.2.2 : ℕ) : ℤ) *
                  (s'_st.2.1.2.natAbs : ℤ) -
                ((∏ i, a_vec i : ℕ) : ℤ) * ((s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 : ℕ) : ℤ) *
                  (s_st.2.1.2.natAbs : ℤ)) / (h : ℤ))
              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
        = ((((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) * (kappaJHetero J V_i : ℂ) *
            ((1 / (shimProd J : ℝ) * (1 / (∏ i : Fin k, V_i i)) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ j / (d : ℝ)) : ℝ) : ℂ)) * W_tail := by dsimp only [W_tail]; ring
      _ = (((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) *
            ((((∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / (d : ℝ)) : ℝ) : ℂ)) * W_tail := hmul_eq
      _ = ((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) *
            ((((∏ i : Fin k, ((J i).factorial : ℝ) / (V_i i) ^ (J i)) / (d : ℝ)) : ℝ) : ℂ) *
            ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
            (α₁ (s_st.2.1.1.natAbs / tupleProd s_st.2.2) *
              starRingEnd ℂ (α₂ (s'_st.2.1.1.natAbs / tupleProd s'_st.2.2)) *
              β₁ s'_st.2.1.2.natAbs * starRingEnd ℂ (β₂ s_st.2.1.2.natAbs)) *
            H_min L_val A₀ Y ψ₁
              ((((∏ i, b_vec i : ℕ) : ℤ) * ((s_st.2.1.1.natAbs / tupleProd s_st.2.2 : ℕ) : ℤ) *
                  (s'_st.2.1.2.natAbs : ℤ) -
                ((∏ i, a_vec i : ℕ) : ℤ) * ((s'_st.2.1.1.natAbs / tupleProd s'_st.2.2 : ℕ) : ℤ) *
                  (s_st.2.1.2.natAbs : ℤ)) / (h : ℤ))
              ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) := by dsimp only [W_tail]; ring

/-- **Lemma 4.6 (Bilinear Padding Transfer Identity with Explicit Tail Error)**:
for `V_i i = ∑_{p ∈ P i} 1/p ≥ V_min > 0`, prime windows `P i` above `exp lam₁`, and
`ω(a b n s) ≤ C_pf * L` on the active range,
`‖Q_Y_min_restricted - ∑_{D = 2^j} D⁻¹ ⟨f_D, T_D g_D⟩_κ‖` is bounded by
`(2 / V_min^2 + 1 / V_min) * (∑_i (J i + 1)^2 + C_pf * L * ∑_i (J i + 1)) * exp(-lam₁) * Q_Y_min_abs`. -/
theorem lemma46_transfer_identity {k z : ℕ} (hk : 1 ≤ k) (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    {L_val A₀ Y M N₀ C_psi lam₁ V_min C_pf L : ℝ}
    (hY : 0 < Y) (hM : 1 ≤ M) (hN₀ : 0 < N₀) (hV_min : 0 < V_min)
    (hC_psi_Y_le_z : C_psi * Y ≤ (z : ℝ))
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime ∧ Real.exp lam₁ < (p : ℝ))
    (hVi_ge : ∀ i : Fin k, V_min ≤ ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_cop_h : ∀ i, ∀ p ∈ P i, Nat.Coprime p h)
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    (η_Y : ℕ → ℝ) (hη_supp : ∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (hIM : ∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ isRough z m ∧ Nat.Coprime m h)
    (hIN₀ : ∀ n ∈ I_N₀, N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₀ ∧ Nat.Coprime n h)
    (hα₁_supp : ∀ m, α₁ m ≠ 0 → m ∈ I_M) (hα₂_supp : ∀ r, α₂ r ≠ 0 → r ∈ I_M)
    (hβ₁_supp : ∀ n, β₁ n ≠ 0 → n ∈ I_N₀) (hβ₂_supp : ∀ s, β₂ s ≠ 0 → s ∈ I_N₀)
    (hpf_bound : ∀ a_vec ∈ Fintype.piFinset P, ∀ b_vec ∈ Fintype.piFinset P,
      ∀ n ∈ I_N₀, ∀ s ∈ I_N₀,
        (((∏ i, a_vec i) * (∏ i, b_vec i) * n * s).primeFactors.card : ℝ) ≤ C_pf * L)
    (J_scales : Finset ℤ)
    (hJ_cover : ∀ d_t ∈ padTuples P J, ∃ j ∈ J_scales,
      (2 : ℝ) ^ j ≤ (tupleProd d_t : ℝ) ∧ (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ j) :
    let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    ‖Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ -
      ∑ j ∈ J_scales,
        (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
          physWeightedInner (kappaJHetero J V_i)
            (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
            (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
              (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))‖ ≤
    (2 / V_min ^ 2 + 1 / V_min) *
      ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) *
      Real.exp (-lam₁) *
      Q_Y_min_abs h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ := by
  intro V_i
  have hVi_pos : ∀ i : Fin k, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hVi_ge i)
  have hV_pos : 0 < ∏ i : Fin k, V_i i := Finset.prod_pos fun i _ => hVi_pos i
  rw [lemma46_exact_padding_identity hk h P J V_i hY hM hN₀ hC_psi_Y_le_z hV_pos.ne'
    (fun i p hp => (hP_prime i p hp).1) hP_disj hP_cop_h hP_le_z
    η_Y hη_supp ψ₁ hψ_supp I_M I_N₀ α₁ α₂ β₁ β₂ hIM hIN₀
    hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp J_scales hJ_cover]
  unfold Q_Y_min_restricted Q_Y_min_abs
  set V : ℝ := ∏ i : Fin k, V_i i
  set B_err : ℝ := (2 / V_min ^ 2 + 1 / V_min) *
    ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) *
    Real.exp (-lam₁)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / V ^ 2)]
  rw [← mul_assoc, mul_comm B_err (1 / V ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a_vec ha_P => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b_vec hb_P => ?_)
  set a := ∏ i : Fin k, a_vec i
  set b := ∏ i : Fin k, b_vec i
  by_cases hab : Nat.Coprime a b
  · simp only [eq_true hab, ↓reduceIte]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n hn => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s hs => ?_)
    set t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    by_cases hcond : Nat.Coprime b s ∧ Nat.Coprime a n ∧ (h : ℤ) ∣ t ∧ t ≠ 0
    · simp only [eq_true hcond, ↓reduceIte]
      have ha_pos : 0 < a := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp ha_P i)).1.pos
      have hb_pos : 0 < b := Finset.prod_pos fun i _ => (hP_prime i _ (Fintype.mem_piFinset.mp hb_P i)).1.pos
      have hn_pos : 0 < n := by
        have : (0 : ℝ) < (n : ℝ) := lt_trans hN₀ (hIN₀ n hn).1; exact_mod_cast this
      have hs_pos : 0 < s := by
        have : (0 : ℝ) < (s : ℝ) := lt_trans hN₀ (hIN₀ s hs).1; exact_mod_cast this
      have hm_ne : a * b * n * s ≠ 0 := by positivity
      have hpad := one_sub_padMass_le P J hV_min hP_prime hVi_ge hm_ne
      have hpf := hpf_bound a_vec ha_P b_vec hb_P n hn s hs
      have h1_sub_le : 1 - padMass P J V_i (a * b * n * s) ≤ B_err := by
        have hJ_sq : ∑ i : Fin k, (J i : ℝ) ^ 2 ≤ ∑ i : Fin k, ((J i + 1 : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            have : (0 : ℝ) ≤ (J i : ℝ) := Nat.cast_nonneg _
            nlinarith
        have hJ_lin : ∑ i : Fin k, (J i : ℝ) ≤ ∑ i : Fin k, ((J i + 1 : ℝ)) :=
          Finset.sum_le_sum fun i _ => by linarith
        have hpf_mul : (((a * b * n * s).primeFactors.card : ℝ) * ∑ i : Fin k, (J i : ℝ)) ≤
            C_pf * L * ∑ i : Fin k, ((J i + 1 : ℝ)) := by
          have hCL_nn : 0 ≤ C_pf * L := le_trans (Nat.cast_nonneg _) hpf
          exact mul_le_mul hpf hJ_lin (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hCL_nn
        refine le_trans hpad.2 ?_
        dsimp only [B_err]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (add_le_add hJ_sq hpf_mul) (by positivity)
      set Z : ℂ := ((η_Y a * η_Y b : ℝ) : ℂ) *
        (α₁ m * starRingEnd ℂ (α₂ r) * β₁ n * starRingEnd ℂ (β₂ s)) *
        H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)
      have hsub_Z : Z - Z * (padMass P J V_i (a * b * n * s) : ℂ) =
          Z * ((1 - padMass P J V_i (a * b * n * s) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub_Z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpad.1]
      have hnorm_Z : ‖Z‖ = |η_Y a * η_Y b| * (‖α₁ m‖ * ‖α₂ r‖ * ‖β₁ n‖ * ‖β₂ s‖) *
          ‖H_min L_val A₀ Y ψ₁ (t / (h : ℤ)) (a : ℤ) (b : ℤ)‖ := by
        dsimp only [Z]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
        rw [abs_mul]
      rw [hnorm_Z, mul_comm B_err]
      exact mul_le_mul_of_nonneg_left h1_sub_le (by positivity)
    · simp only [eq_false hcond, ↓reduceIte, sub_self, norm_zero, mul_zero, le_refl]
  · simp only [eq_false hab, ↓reduceIte, sub_self, norm_zero, mul_zero, le_refl]

end PaddingTransfer

/-! ## Section 3: `L²` Norm Bound (Eq. `(3.2)`) and Endpoint `‖A_D^R F_D‖²` Bound (Lemma 4.3) -/

section EndpointAndSpectralBounds

/-- Bilinear `L²` energy `E_{α, β} = (1 / (M N₀)) * (∑_m |α_m|²) * (∑_s |β_s|²)` (`final-paper.md` §3.1). -/
noncomputable def bilinearEnergy (M N₀ : ℝ) (I_M I_N₀ : Finset ℕ) (α β : ℕ → ℂ) : ℝ :=
  (1 / (M * N₀)) * (∑ m ∈ I_M, ‖α m‖ ^ 2) * (∑ s ∈ I_N₀, ‖β s‖ ^ 2)

lemma bilinearEnergy_nonneg {M N₀ : ℝ} (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀)
    (I_M I_N₀ : Finset ℕ) (α β : ℕ → ℂ) :
    0 ≤ bilinearEnergy M N₀ I_M I_N₀ α β := by
  unfold bilinearEnergy
  exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hM hN₀))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Exact Endpoint `L²` Norm Bound (Eq. `(3.2)` of `final-paper.md`)**:
`‖f_D‖_κ² ≤ 16 * D * Y * M * N₀ * E_{α, β} * tildeVarpiHetero P J V_i Y D`. -/
theorem endpoint_L2_norm_sq_le {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {D Y M N₀ : ℝ} (hD : 0 < D) (hY : 0 < Y) (hM : 0 < M) (hN₀ : 0 < N₀)
    (hVi_nn : ∀ i, 0 ≤ V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (I_M I_N₀ : Finset ℕ) (α β : ℕ → ℂ)
    (hIM : ∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M)
    (hα_supp : ∀ m, α m ≠ 0 → m ∈ I_M)
    (hβ_supp : ∀ s, β s ≠ 0 → s ∈ I_N₀) :
    physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J (D * Y * M) N₀ α β) ≤
      16 * D * Y * M * N₀ * bilinearEnergy M N₀ I_M I_N₀ α β * tildeVarpiHetero P J V_i Y D := by
  rw [physWeightedNormSq_eq_sum]
  set C_D : Finset (Fin k → Finset ℕ) :=
    (activeTuples P J).filter fun c =>
      (1 / 2 : ℝ) * D * Y ≤ (tupleProd c : ℝ) ∧ (tupleProd c : ℝ) ≤ 16 * D * Y
  let S_supp : Finset (PhysState h P J (D * Y * M) N₀) :=
    Finset.univ.filter fun s => endpointVec h P J (D * Y * M) N₀ α β s ≠ 0
  have hsum_supp :
      ∑ s : PhysState h P J (D * Y * M) N₀, ‖endpointVec h P J (D * Y * M) N₀ α β s‖ ^ 2 =
        ∑ s ∈ S_supp, ‖endpointVec h P J (D * Y * M) N₀ α β s‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h0 : endpointVec h P J (D * Y * M) N₀ α β s = 0
    · simp [h0]
    · simp [h0]
  -- Map `s ∈ S_supp` injectively to `(c, m, s_nat) ∈ C_D × I_M × I_N₀`.
  let emb : PhysState h P J (D * Y * M) N₀ → (Fin k → Finset ℕ) × ℕ × ℕ := fun s =>
    (s.val.2.2, s.val.2.1.1.natAbs / tupleProd s.val.2.2, s.val.2.1.2.natAbs)
  have hemb_mem : ∀ s ∈ S_supp, emb s ∈ C_D ×ˢ (I_M ×ˢ I_N₀) := by
    intro s hs
    have hne : endpointVec h P J (D * Y * M) N₀ α β s ≠ 0 := (Finset.mem_filter.mp hs).2
    rw [endpointVec_apply] at hne
    have hv : IsPhysical h s.val.2.1 := by
      by_contra hnot; exact hne (by simp [hnot])
    have hκ : s.val.1 = (vecClass_isUnit hv).unit := by
      by_contra hnot; exact hne (by simp [hv, hnot])
    simp only [hv, hκ, ↓reduceDIte, ↓reduceIte] at hne
    have hα_ne : α (s.val.2.1.1.natAbs / tupleProd s.val.2.2) ≠ 0 := by
      intro h0; exact hne (by simp [h0])
    have hβ_ne : β s.val.2.1.2.natAbs ≠ 0 := by
      intro h0; exact hne (by simp [h0])
    have hm_in : s.val.2.1.1.natAbs / tupleProd s.val.2.2 ∈ I_M := hα_supp _ hα_ne
    have hs_in : s.val.2.1.2.natAbs ∈ I_N₀ := hβ_supp _ hβ_ne
    have hst := s.property
    unfold physStateFinset at hst
    simp only [Finset.mem_filter, Finset.mem_product] at hst
    rcases hst with ⟨⟨_, hu_box, hc_act⟩, _, hc_dvd⟩
    have hu1_pos : 0 < s.val.2.1.1 := by linarith [hv.2.2.2]
    have hdvd_nat : tupleProd s.val.2.2 ∣ s.val.2.1.1.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hc_dvd
    have hmul : tupleProd s.val.2.2 * (s.val.2.1.1.natAbs / tupleProd s.val.2.2) = s.val.2.1.1.natAbs :=
      Nat.mul_div_cancel' hdvd_nat
    have hmulR : (tupleProd s.val.2.2 : ℝ) * ((s.val.2.1.1.natAbs / tupleProd s.val.2.2 : ℕ) : ℝ) =
        (s.val.2.1.1 : ℝ) := by
      have h1 : ((tupleProd s.val.2.2 * (s.val.2.1.1.natAbs / tupleProd s.val.2.2) : ℕ) : ℝ) =
          (s.val.2.1.1.natAbs : ℝ) := by exact_mod_cast hmul
      push_cast at h1
      have h2 : (s.val.2.1.1.natAbs : ℝ) = (s.val.2.1.1 : ℝ) := by
        have hZ : ((s.val.2.1.1.natAbs : ℕ) : ℤ) = s.val.2.1.1 := by
          rw [Int.natCast_natAbs, abs_of_pos hu1_pos]
        have hR : (((s.val.2.1.1.natAbs : ℕ) : ℤ) : ℝ) = (s.val.2.1.1 : ℝ) := by exact_mod_cast hZ
        simpa only [Int.cast_natCast] using hR
      linarith
    have hbox := mem_physBox_iff.mp hu_box
    have hm_bd := hIM _ hm_in
    have hc_lo : (1 / 2 : ℝ) * D * Y ≤ (tupleProd s.val.2.2 : ℝ) := by
      have h1 : D * Y * M ≤ (tupleProd s.val.2.2 : ℝ) * (2 * M) := by
        have h2 : (tupleProd s.val.2.2 : ℝ) * ((s.val.2.1.1.natAbs / tupleProd s.val.2.2 : ℕ) : ℝ) ≤
            (tupleProd s.val.2.2 : ℝ) * (2 * M) :=
          mul_le_mul_of_nonneg_left hm_bd.2 (Nat.cast_nonneg _)
        linarith [hbox.1, hmulR, h2]
      nlinarith
    have hc_hi : (tupleProd s.val.2.2 : ℝ) ≤ 16 * D * Y := by
      have h1 : (tupleProd s.val.2.2 : ℝ) * M ≤ 16 * D * Y * M := by
        have h2 : (tupleProd s.val.2.2 : ℝ) * M ≤
            (tupleProd s.val.2.2 : ℝ) * ((s.val.2.1.1.natAbs / tupleProd s.val.2.2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hm_bd.1) (Nat.cast_nonneg _)
        linarith [hbox.2.1, hmulR, h2]
      nlinarith
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hc_act, hc_lo, hc_hi⟩,
      Finset.mem_product.mpr ⟨hm_in, hs_in⟩⟩
  have hemb_inj : Set.InjOn emb (S_supp : Set (PhysState h P J (D * Y * M) N₀)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hne₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
    have hne₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
    rw [endpointVec_apply] at hne₁ hne₂
    have hv₁ : IsPhysical h s₁.val.2.1 := by by_contra h0; exact hne₁ (by simp [h0])
    have hv₂ : IsPhysical h s₂.val.2.1 := by by_contra h0; exact hne₂ (by simp [h0])
    have hκ₁ : s₁.val.1 = (vecClass_isUnit hv₁).unit := by by_contra h0; exact hne₁ (by simp [hv₁, h0])
    have hκ₂ : s₂.val.1 = (vecClass_isUnit hv₂).unit := by by_contra h0; exact hne₂ (by simp [hv₂, h0])
    have hst₁ := s₁.property; have hst₂ := s₂.property
    unfold physStateFinset at hst₁ hst₂
    simp only [Finset.mem_filter, Finset.mem_product] at hst₁ hst₂
    have hu1_pos₁ : 0 < s₁.val.2.1.1 := by linarith [hv₁.2.2.2]
    have hu1_pos₂ : 0 < s₂.val.2.1.1 := by linarith [hv₂.2.2.2]
    have hu2_pos₁ : 0 < s₁.val.2.1.2 := by
      have : (0 : ℝ) < (s₁.val.2.1.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hst₁.1.2.1).2.2.1
      exact_mod_cast this
    have hu2_pos₂ : 0 < s₂.val.2.1.2 := by
      have : (0 : ℝ) < (s₂.val.2.1.2 : ℝ) := lt_of_lt_of_le hN₀ (mem_physBox_iff.mp hst₂.1.2.1).2.2.1
      exact_mod_cast this
    have hc_eq : s₁.val.2.2 = s₂.val.2.2 := congrArg Prod.fst heq
    have hm_eq : s₁.val.2.1.1.natAbs / tupleProd s₁.val.2.2 =
        s₂.val.2.1.1.natAbs / tupleProd s₂.val.2.2 := congrArg (fun p => p.2.1) heq
    have hs_eq : s₁.val.2.1.2.natAbs = s₂.val.2.1.2.natAbs := congrArg (fun p => p.2.2) heq
    have hdvd₁ : tupleProd s₁.val.2.2 ∣ s₁.val.2.1.1.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hst₁.2.2
    have hdvd₂ : tupleProd s₂.val.2.2 ∣ s₂.val.2.1.1.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hst₂.2.2
    have hu1_nat : s₁.val.2.1.1.natAbs = s₂.val.2.1.1.natAbs := by
      rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, hm_eq, hc_eq]
    have hu_eq : s₁.val.2.1 = s₂.val.2.1 := by
      ext
      · have h1 : (s₁.val.2.1.1.natAbs : ℤ) = s₁.val.2.1.1 := by rw [Int.natCast_natAbs, abs_of_pos hu1_pos₁]
        have h2 : (s₂.val.2.1.1.natAbs : ℤ) = s₂.val.2.1.1 := by rw [Int.natCast_natAbs, abs_of_pos hu1_pos₂]
        rw [← h1, ← h2, hu1_nat]
      · have h1 : (s₁.val.2.1.2.natAbs : ℤ) = s₁.val.2.1.2 := by rw [Int.natCast_natAbs, abs_of_pos hu2_pos₁]
        have h2 : (s₂.val.2.1.2.natAbs : ℤ) = s₂.val.2.1.2 := by rw [Int.natCast_natAbs, abs_of_pos hu2_pos₂]
        rw [← h1, ← h2, hs_eq]
    have hκ_eq : s₁.val.1 = s₂.val.1 := by
      rw [hκ₁, hκ₂]
      apply Units.ext
      simp only [IsUnit.unit_spec]
      unfold vecClass
      rw [hu_eq]
    exact Subtype.ext (Prod.ext hκ_eq (Prod.ext hu_eq hc_eq))
  have hsum_le :
      ∑ s ∈ S_supp, ‖endpointVec h P J (D * Y * M) N₀ α β s‖ ^ 2 ≤
        ∑ p ∈ C_D ×ˢ (I_M ×ˢ I_N₀), ‖α p.2.1‖ ^ 2 * ‖β p.2.2‖ ^ 2 := by
    have hval : ∀ s ∈ S_supp,
        ‖endpointVec h P J (D * Y * M) N₀ α β s‖ ^ 2 = ‖α (emb s).2.1‖ ^ 2 * ‖β (emb s).2.2‖ ^ 2 := by
      intro s hs
      have hne := (Finset.mem_filter.mp hs).2
      rw [endpointVec_apply] at hne ⊢
      have hv : IsPhysical h s.val.2.1 := by by_contra h0; exact hne (by simp [h0])
      have hκ : s.val.1 = (vecClass_isUnit hv).unit := by by_contra h0; exact hne (by simp [hv, h0])
      simp only [hv, hκ, ↓reduceDIte, ↓reduceIte, norm_mul, RCLike.norm_conj, mul_pow, emb]
    rw [Finset.sum_congr rfl hval,
      ← Finset.sum_image (f := fun p : (Fin k → Finset ℕ) × ℕ × ℕ => ‖α p.2.1‖ ^ 2 * ‖β p.2.2‖ ^ 2)
        hemb_inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hemb_mem) (fun _ _ _ => by positivity)
  have hprod_sum :
      ∑ p ∈ C_D ×ˢ (I_M ×ˢ I_N₀), ‖α p.2.1‖ ^ 2 * ‖β p.2.2‖ ^ 2 =
        (∑ _c ∈ C_D, (1 : ℝ)) * ((∑ m ∈ I_M, ‖α m‖ ^ 2) * (∑ s ∈ I_N₀, ‖β s‖ ^ 2)) := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hCD_le : ∑ _c ∈ C_D, (1 : ℝ) ≤ 16 * D * Y * ∑ c ∈ C_D, (1 : ℝ) / (tupleProd c : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have ⟨hc_act, _, hc_hi⟩ := Finset.mem_filter.mp hc
    have hc_pos : (0 : ℝ) < (tupleProd c : ℝ) := by
      exact_mod_cast tupleProd_pos_of_mem hP_prime hc_act
    rw [show 16 * D * Y * ((1 : ℝ) / (tupleProd c : ℝ)) = 16 * D * Y / (tupleProd c : ℝ) by ring,
      one_le_div hc_pos]
    exact hc_hi
  have hκ_nn : 0 ≤ kappaJHetero J V_i := kappaJHetero_nonneg J hVi_nn
  have hE_nn : 0 ≤ (∑ m ∈ I_M, ‖α m‖ ^ 2) * (∑ s ∈ I_N₀, ‖β s‖ ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc kappaJHetero J V_i * ∑ s : PhysState h P J (D * Y * M) N₀,
          ‖endpointVec h P J (D * Y * M) N₀ α β s‖ ^ 2
      = kappaJHetero J V_i * ∑ s ∈ S_supp, ‖endpointVec h P J (D * Y * M) N₀ α β s‖ ^ 2 := by
        rw [hsum_supp]
    _ ≤ kappaJHetero J V_i * ∑ p ∈ C_D ×ˢ (I_M ×ˢ I_N₀), ‖α p.2.1‖ ^ 2 * ‖β p.2.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le hκ_nn
    _ = kappaJHetero J V_i *
          ((∑ _c ∈ C_D, (1 : ℝ)) * ((∑ m ∈ I_M, ‖α m‖ ^ 2) * (∑ s ∈ I_N₀, ‖β s‖ ^ 2))) := by
        rw [hprod_sum]
    _ ≤ kappaJHetero J V_i *
          ((16 * D * Y * ∑ c ∈ C_D, (1 : ℝ) / (tupleProd c : ℝ)) *
            ((∑ m ∈ I_M, ‖α m‖ ^ 2) * (∑ s ∈ I_N₀, ‖β s‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCD_le hE_nn) hκ_nn
    _ = 16 * D * Y * M * N₀ * bilinearEnergy M N₀ I_M I_N₀ α β * tildeVarpiHetero P J V_i Y D := by
        unfold bilinearEnergy tildeVarpiHetero kappaJHetero
        dsimp only [C_D, activeTuples]
        field_simp [hM.ne', hN₀.ne']

/-- Symmetric `2R`-step endpoint determinant relation from `rev1` Lemma 4.3. -/
def detSlopeRel (h : ℕ) (C_psi R_val D Y : ℝ) (v v' : Vec2) : Prop :=
  (h : ℤ) ∣ det2 v v' ∧ |(det2 v v' : ℝ)| ≤ 1024 * C_psi * R_val * D * Y * (h : ℝ)

lemma detSlopeRel_symm {h : ℕ} {C_psi R_val D Y : ℝ} {v v' : Vec2}
    (hr : detSlopeRel h C_psi R_val D Y v v') : detSlopeRel h C_psi R_val D Y v' v := by
  refine ⟨?_, ?_⟩
  · rw [det2_antisymm]; exact dvd_neg.mpr hr.1
  · rw [det2_antisymm, Int.cast_neg, abs_neg]; exact hr.2

/-- **Geometric Degree Bound for `detSlopeRel` (`rev1` Lemma 4.3)**:
for every physical vector `v ∈ physBox A B₀` (`0 < A`, `0 < h`), at most
`16 * (2 * ⌊1024 * C_psi * R_val * D * Y⌋₊ + 1)` vectors `v' ∈ physBox A B₀` satisfy `detSlopeRel`. -/
theorem lemma43_support_degree_le {h : ℕ} (hh : 0 < h)
    {A B₀ C_psi R_val D Y : ℝ} (hA : 0 < A)
    {v : Vec2} (hv : v ∈ physVecsInBox h A B₀) :
    ((physVecsInBox h A B₀).filter (detSlopeRel h C_psi R_val D Y v)).card ≤
      16 * (2 * ⌊1024 * C_psi * R_val * D * Y⌋₊ + 1) := by
  have hv_box : v ∈ physBox A B₀ := (Finset.mem_filter.mp hv).1
  have hv_phys : IsPhysical h v := (Finset.mem_filter.mp hv).2
  obtain ⟨v_hat, hbez⟩ := hv_phys.1.exists_bezout
  set K : ℕ := ⌊1024 * C_psi * R_val * D * Y⌋₊
  let J1 : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hmaps : ∀ v' ∈ (physVecsInBox h A B₀).filter (detSlopeRel h C_psi R_val D Y v),
      det2 v v' / (h : ℤ) ∈ J1 := by
    intro v' hv'
    have hrel := (Finset.mem_filter.mp hv').2
    set j₁ : ℤ := det2 v v' / (h : ℤ)
    have hmul : (h : ℤ) * j₁ = det2 v v' := Int.mul_ediv_cancel' hrel.1
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hj1_abs : |(j₁ : ℝ)| ≤ 1024 * C_psi * R_val * D * Y := by
      have h1 : (h : ℝ) * |(j₁ : ℝ)| = |(det2 v v' : ℝ)| := by
        rw [← hmul, Int.cast_mul, abs_mul]; push_cast; rw [abs_of_pos hhR]
      nlinarith [hrel.2]
    have hj1_nat : j₁.natAbs ≤ K := by
      refine Nat.le_floor ?_
      have hna : ((j₁.natAbs : ℕ) : ℝ) = |(j₁ : ℝ)| := by
        have h1 : ((j₁.natAbs : ℕ) : ℤ) = |j₁| := Int.natCast_natAbs j₁
        have h2 : (((j₁.natAbs : ℕ) : ℤ) : ℝ) = ((|j₁| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa only [Int.cast_natCast, Int.cast_abs] using h2
      linarith
    rw [Finset.mem_Icc]
    have : (j₁.natAbs : ℤ) ≤ (K : ℤ) := by exact_mod_cast hj1_nat
    have := Int.natCast_natAbs j₁
    rw [abs_le] at *
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib_le : ∀ j₁ ∈ J1,
      (((physVecsInBox h A B₀).filter (detSlopeRel h C_psi R_val D Y v)).filter
        (fun v' => det2 v v' / (h : ℤ) = j₁)).card ≤ 16 := by
    intro j₁ _
    let F := ((physVecsInBox h A B₀).filter (detSlopeRel h C_psi R_val D Y v)).filter
      (fun v' => det2 v v' / (h : ℤ) = j₁)
    change F.card ≤ 16
    by_cases hFe : F = ∅
    · rw [hFe, Finset.card_empty]; omega
    · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
      have hv₀_box : v₀ ∈ physBox A B₀ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀).1).1).1
      have hv₀_det : det2 v v₀ = (h : ℤ) * j₁ := by
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₀).1).2.1
        have h2 := (Finset.mem_filter.mp hv₀).2
        rw [← h2]; exact (Int.mul_ediv_cancel' h1).symm
      obtain ⟨j₀_ref, hj₀_ref⟩ := (det2_eq_iff_linear_comb hbez ((h : ℤ) * j₁)).mp hv₀_det
      -- Map every `v' ∈ F` injectively to `det2 v' v_hat - j₀_ref ∈ Icc (-15) 15`?
      -- Better: `v'.1 = (h * j₁) * v_hat.1 + j₀ * v.1`, so `j₀ ∈ [⌈(A - c)/v.1⌉, ⌊(16 A - c)/v.1⌋]`.
      have hv1_ge : A ≤ (v.1 : ℝ) := (mem_physBox_iff.mp hv_box).1
      have hv1_pos : (0 : ℝ) < (v.1 : ℝ) := lt_of_lt_of_le hA hv1_ge
      set c₀ : ℝ := (((h : ℤ) * j₁) : ℝ) * (v_hat.1 : ℝ)
      let L_int : ℤ := ⌈(A - c₀) / (v.1 : ℝ)⌉
      let U_int : ℤ := ⌊(16 * A - c₀) / (v.1 : ℝ)⌋
      have hcard_le : F.card ≤ (Finset.Icc L_int U_int).card := by
        refine Finset.card_le_card_of_injOn (fun v' => det2 v' v_hat) ?_ ?_
        · intro v' hv'
          have hv'_box : v' ∈ physBox A B₀ :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).1).1
          have hv'_det : det2 v v' = (h : ℤ) * j₁ := by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).2.1
            have h2 := (Finset.mem_filter.mp hv').2
            rw [← h2]; exact (Int.mul_ediv_cancel' h1).symm
          obtain ⟨j₀, hj₀⟩ := (det2_eq_iff_linear_comb hbez ((h : ℤ) * j₁)).mp hv'_det
          have hj₀_eq : det2 v' v_hat = j₀ := by
            rw [hj₀]
            unfold det2 at hbez ⊢; dsimp only; linear_combination j₀ * hbez
          rw [Finset.mem_coe, Finset.mem_Icc]
          dsimp only
          rw [hj₀_eq]
          have hv'1_eq : (v'.1 : ℝ) = c₀ + (j₀ : ℝ) * (v.1 : ℝ) := by
            have h1 := congrArg Prod.fst hj₀; dsimp only at h1
            have hR : (v'.1 : ℝ) = (((h : ℤ) * j₁ * v_hat.1 + j₀ * v.1 : ℤ) : ℝ) := by exact_mod_cast h1
            dsimp only [c₀]; push_cast at hR ⊢; linarith
          have hlo : (A - c₀) / (v.1 : ℝ) ≤ (j₀ : ℝ) := by
            rw [div_le_iff₀ hv1_pos]; linarith [(mem_physBox_iff.mp hv'_box).1, hv'1_eq]
          have hhi : (j₀ : ℝ) ≤ (16 * A - c₀) / (v.1 : ℝ) := by
            rw [le_div_iff₀ hv1_pos]; linarith [(mem_physBox_iff.mp hv'_box).2.1, hv'1_eq]
          exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          dsimp only at heq
          have hv₁_det : det2 v v₁ = (h : ℤ) * j₁ := by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
            rw [← h2]; exact (Int.mul_ediv_cancel' h1).symm
          have hv₂_det : det2 v v₂ = (h : ℤ) * j₁ := by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).1).2.1
            have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
            rw [← h2]; exact (Int.mul_ediv_cancel' h1).symm
          obtain ⟨j₁', hj₁'⟩ := (det2_eq_iff_linear_comb hbez ((h : ℤ) * j₁)).mp hv₁_det
          obtain ⟨j₂', hj₂'⟩ := (det2_eq_iff_linear_comb hbez ((h : ℤ) * j₁)).mp hv₂_det
          have h1' : det2 v₁ v_hat = j₁' := by
            rw [hj₁']; unfold det2 at hbez ⊢; dsimp only; linear_combination j₁' * hbez
          have h2' : det2 v₂ v_hat = j₂' := by
            rw [hj₂']; unfold det2 at hbez ⊢; dsimp only; linear_combination j₂' * hbez
          rw [hj₁', hj₂', ← h1', ← h2', heq]
      have hIcc_le : (Finset.Icc L_int U_int).card ≤ 16 := by
        rw [Int.card_Icc]
        have hL_ge : (A - c₀) / (v.1 : ℝ) ≤ (L_int : ℝ) := Int.le_ceil _
        have hU_le : (U_int : ℝ) ≤ (16 * A - c₀) / (v.1 : ℝ) := Int.floor_le _
        have hdiff_R : (U_int : ℝ) - (L_int : ℝ) ≤ 15 := by
          have hgap : (16 * A - c₀) / (v.1 : ℝ) - (A - c₀) / (v.1 : ℝ) = 15 * A / (v.1 : ℝ) := by
            field_simp [hv1_pos.ne']; ring
          have h15 : 15 * A / (v.1 : ℝ) ≤ 15 := by
            rw [div_le_iff₀ hv1_pos]; nlinarith
          linarith
        have hdiff_Z : U_int - L_int ≤ 15 := by exact_mod_cast hdiff_R
        omega
      exact le_trans hcard_le hIcc_le
  calc ∑ j₁ ∈ J1, (((physVecsInBox h A B₀).filter (detSlopeRel h C_psi R_val D Y v)).filter
          (fun v' => det2 v v' / (h : ℤ) = j₁)).card
      ≤ ∑ _j₁ ∈ J1, 16 := Finset.sum_le_sum hfib_le
    _ = J1.card * 16 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 16 * (2 * K + 1) := by
        dsimp only [J1]
        rw [Int.card_Icc]
        have : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast, mul_comm]

/-- Slope drift helper for `kernelLinearMap` iterated `m` times:
if every nonzero matrix entry preserves class `κ` and moves slope `u.2 / u.1` by at most `Δ_σ`,
then any `s` with `((A^m) f) s ≠ 0` lies in the class and within `m * Δ_σ` slope of some `s₀ ∈ supp f`. -/
private lemma kernel_pow_slope_drift {k : ℕ} {h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {A B₀ Δ_σ : ℝ}
    {K : PhysState h P J A B₀ → PhysState h P J A B₀ → ℂ}
    (hK_step : ∀ s t : PhysState h P J A B₀, K s t ≠ 0 →
      s.val.1 = t.val.1 ∧
      |(t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ)| ≤ Δ_σ)
    (f : EuclideanSpace ℂ (PhysState h P J A B₀)) :
    ∀ (m : ℕ) (s : PhysState h P J A B₀),
      (((kernelLinearMap K) ^ m) f) s ≠ 0 →
      ∃ s₀ : PhysState h P J A B₀, f s₀ ≠ 0 ∧ s.val.1 = s₀.val.1 ∧
        |(s₀.val.2.1.2 : ℝ) / (s₀.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ)| ≤
          (m : ℝ) * Δ_σ := by
  intro m
  induction m with
  | zero =>
    intro s hs
    refine ⟨s, hs, rfl, ?_⟩
    simp
  | succ m ih =>
    intro s hs
    rw [pow_succ', Module.End.mul_apply, kernelLinearMap_apply] at hs
    have hex : ∃ t : PhysState h P J A B₀, K s t * (((kernelLinearMap K) ^ m) f) t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hs (Finset.sum_eq_zero fun t _ => hall t)
    obtain ⟨t, ht⟩ := hex
    have hKst : K s t ≠ 0 := left_ne_zero_of_mul ht
    have hmt : (((kernelLinearMap K) ^ m) f) t ≠ 0 := right_ne_zero_of_mul ht
    obtain ⟨hκ_st, hσ_st⟩ := hK_step s t hKst
    obtain ⟨s₀, hfs₀, hκ_ts₀, hσ_ts₀⟩ := ih t hmt
    refine ⟨s₀, hfs₀, hκ_st.trans hκ_ts₀, ?_⟩
    have htri :
        |(s₀.val.2.1.2 : ℝ) / (s₀.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ)| ≤
          |(s₀.val.2.1.2 : ℝ) / (s₀.val.2.1.1 : ℝ) - (t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ)| +
          |(t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ)| := by
      have hsplit : (s₀.val.2.1.2 : ℝ) / (s₀.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ) =
          ((s₀.val.2.1.2 : ℝ) / (s₀.val.2.1.1 : ℝ) - (t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ)) +
          ((t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ)) := by ring
      rw [hsplit]
      exact abs_add_le _ _
    push_cast
    linarith

/-- **`2R`-Step Support Relation for `goodTransferOpD` (`rev1` Lemma 4.3)**:
if `⟨A_D^R u_v, A_D^R u_{v'}⟩ ≠ 0` for `v, v' ∈ physVecsInBox h A B₀`, then `detSlopeRel h C_psi R D Y v v'`. -/
theorem goodTransferOpD_pow_inner_support {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) {A B₀ : ℝ} (hA : 0 < A)
    (V_i : Fin k → ℝ) {L_val A₀ Y D C_psi : ℝ} (hY : 0 < Y) (hD : 0 < D) (hC_psi : 0 ≤ C_psi)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (isGood : PhysState h P J A B₀ → Prop) (R : ℕ)
    {v v' : Vec2} (hv_mem : v ∈ physVecsInBox h A B₀) (hv'_mem : v' ∈ physVecsInBox h A B₀)
    (hinner : inner ℂ
      (((goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood) ^ R)
        (basepointIndicator h P J A B₀ v))
      (((goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood) ^ R)
        (basepointIndicator h P J A B₀ v')) ≠ 0) :
    detSlopeRel h C_psi (R : ℝ) D Y v v' := by
  -- Express `goodTransferOpD` as a `kernelLinearMap` with kernel `K_G`.
  let K_G : PhysState h P J A B₀ → PhysState h P J A B₀ → ℂ := fun s t =>
    (if isGood s then (1 : ℂ) else 0) *
      transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s t *
      (if isGood t then (1 : ℂ) else 0)
  have hOp_eq : goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood = kernelLinearMap K_G := by
    ext f s
    simp only [goodTransferOpD, LinearMap.comp_apply, goodDiagOp_apply, transferOpD,
      kernelLinearMap_apply, K_G]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    · symm
      refine Finset.sum_eq_zero fun t _ => by ring
  rw [hOp_eq] at hinner
  set Δ_σ : ℝ := 2 * C_psi * D * Y * (h : ℝ) / A ^ 2
  have hK_step : ∀ s t : PhysState h P J A B₀, K_G s t ≠ 0 →
      s.val.1 = t.val.1 ∧
      |(t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ)| ≤ Δ_σ := by
    intro s t hne
    have hT_ne : transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s t ≠ 0 := by
      intro h0; exact hne (by simp [K_G, h0])
    unfold transferKernelD at hT_ne
    have hκ : s.val.1 = t.val.1 := by
      by_contra hneq; exact hT_ne (by simp [hneq])
    refine ⟨hκ, ?_⟩
    have hne' : ¬ s.val.1 ≠ t.val.1 := not_not.mpr hκ
    simp only [hne', ↓reduceIte] at hT_ne
    have hsum_ne :
        ∑ b_vec ∈ Fintype.piFinset s.val.2.2,
          (if D ≤ (tupleProd (fun i => (s.val.2.2 i).erase (b_vec i)) : ℝ) ∧
              (tupleProd (fun i => (s.val.2.2 i).erase (b_vec i)) : ℝ) < 2 * D ∧
              ((tupleProd (fun i => (s.val.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)) ∣
                det2 s.val.2.1 t.val.2.1 then
            ((D / (tupleProd (fun i => (s.val.2.2 i).erase (b_vec i)) : ℝ) : ℝ) : ℂ) *
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ s.val.2.2 i),
                if t.val.2.2 = fun i => insert (a_vec i) ((s.val.2.2 i).erase (b_vec i)) then
                  ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                    H_min L_val A₀ Y ψ₁
                      (det2 s.val.2.1 t.val.2.1 /
                        ((tupleProd (fun i => (s.val.2.2 i).erase (b_vec i)) : ℤ) * (h : ℤ)))
                      ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
                else 0
          else 0) ≠ 0 := right_ne_zero_of_mul hT_ne
    obtain ⟨b_vec, _, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    set d := tupleProd (fun i => (s.val.2.2 i).erase (b_vec i))
    have hcond : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 s.val.2.1 t.val.2.1 := by
      by_contra hnot; exact hb_ne (by simp [d, hnot])
    simp only [hcond, and_self, ↓reduceIte] at hb_ne
    have hsum_a_ne := right_ne_zero_of_mul hb_ne
    obtain ⟨a_vec, _, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_a_ne
    have hH_ne : H_min L_val A₀ Y ψ₁ (det2 s.val.2.1 t.val.2.1 / ((d : ℤ) * (h : ℤ)))
        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ) ≠ 0 := by
      intro h0
      exact ha_ne (by split_ifs; exact mul_eq_zero_of_right _ h0; rfl)
    have ht_le : |((det2 s.val.2.1 t.val.2.1 / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤ C_psi * Y := by
      by_contra hgt
      push Not at hgt
      exact hH_ne (H_min_eq_zero_of_abs_gt hY hψ_supp hgt)
    have hdet_le : |(det2 s.val.2.1 t.val.2.1 : ℝ)| ≤ 2 * C_psi * D * Y * (h : ℝ) := by
      have hmul := Int.mul_ediv_cancel' hcond.2.2
      have hmulR : (det2 s.val.2.1 t.val.2.1 : ℝ) =
          (d : ℝ) * (h : ℝ) * ((det2 s.val.2.1 t.val.2.1 / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ) := by
        have h1 := congrArg (fun x : ℤ => (x : ℝ)) hmul.symm
        push_cast at h1; linarith
      rw [hmulR, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (Nat.cast_nonneg h)]
      have h1 : (d : ℝ) * (h : ℝ) ≤ (2 * D) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hcond.2.1) (Nat.cast_nonneg h)
      have h2 := mul_le_mul h1 ht_le (abs_nonneg _) (by positivity)
      linarith
    have hs_box : s.val.2.1 ∈ physBox A B₀ := by
      have hp := s.property; unfold physStateFinset at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.2.1
    have ht_box : t.val.2.1 ∈ physBox A B₀ := by
      have hp := t.property; unfold physStateFinset at hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.2.1
    have hs1_ge : A ≤ (s.val.2.1.1 : ℝ) := (mem_physBox_iff.mp hs_box).1
    have ht1_ge : A ≤ (t.val.2.1.1 : ℝ) := (mem_physBox_iff.mp ht_box).1
    have hs1_pos : (0 : ℝ) < (s.val.2.1.1 : ℝ) := lt_of_lt_of_le hA hs1_ge
    have ht1_pos : (0 : ℝ) < (t.val.2.1.1 : ℝ) := lt_of_lt_of_le hA ht1_ge
    have hslope :
        (t.val.2.1.2 : ℝ) / (t.val.2.1.1 : ℝ) - (s.val.2.1.2 : ℝ) / (s.val.2.1.1 : ℝ) =
          (det2 s.val.2.1 t.val.2.1 : ℝ) / ((s.val.2.1.1 : ℝ) * (t.val.2.1.1 : ℝ)) := by
      unfold det2; push_cast; field_simp [hs1_pos.ne', ht1_pos.ne']
    rw [hslope, abs_div, abs_of_pos (mul_pos hs1_pos ht1_pos)]
    have hden_ge : A ^ 2 ≤ (s.val.2.1.1 : ℝ) * (t.val.2.1.1 : ℝ) := by
      rw [sq]; exact mul_le_mul hs1_ge ht1_ge hA.le hs1_pos.le
    calc |(det2 s.val.2.1 t.val.2.1 : ℝ)| / ((s.val.2.1.1 : ℝ) * (t.val.2.1.1 : ℝ))
        ≤ (2 * C_psi * D * Y * (h : ℝ)) / ((s.val.2.1.1 : ℝ) * (t.val.2.1.1 : ℝ)) :=
          div_le_div_of_nonneg_right hdet_le (mul_pos hs1_pos ht1_pos).le
      _ ≤ (2 * C_psi * D * Y * (h : ℝ)) / A ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hA 2) hden_ge
  -- From `inner ≠ 0`, pick a state `w` where both `(K_G^R u_v) w` and `(K_G^R u_{v'}) w` are nonzero.
  rw [PiLp.inner_apply] at hinner
  obtain ⟨w, _, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinner
  rw [RCLike.inner_apply] at hw_ne
  have hw1 : (((kernelLinearMap K_G) ^ R) (basepointIndicator h P J A B₀ v)) w ≠ 0 := by
    intro h0; exact hw_ne (by simp [h0])
  have hw2 : (((kernelLinearMap K_G) ^ R) (basepointIndicator h P J A B₀ v')) w ≠ 0 :=
    left_ne_zero_of_mul hw_ne
  obtain ⟨s₁, hs₁_ne, hκ₁, hσ₁⟩ := kernel_pow_slope_drift hK_step _ R w hw1
  obtain ⟨s₂, hs₂_ne, hκ₂, hσ₂⟩ := kernel_pow_slope_drift hK_step _ R w hw2
  have hv : IsPhysical h v := (Finset.mem_filter.mp hv_mem).2
  have hv' : IsPhysical h v' := (Finset.mem_filter.mp hv'_mem).2
  rw [basepointIndicator_apply] at hs₁_ne hs₂_ne
  simp only [hv, hv', ↓reduceDIte] at hs₁_ne hs₂_ne
  have h1_eq : s₁.val.1 = (vecClass_isUnit hv).unit ∧ s₁.val.2.1 = v := by
    by_contra hnot; exact hs₁_ne (by simp [hnot])
  have h2_eq : s₂.val.1 = (vecClass_isUnit hv').unit ∧ s₂.val.2.1 = v' := by
    by_contra hnot; exact hs₂_ne (by simp [hnot])
  have hcls : vecClass h v hv = vecClass h v' hv' := by
    have hunit : (vecClass_isUnit hv).unit = (vecClass_isUnit hv').unit :=
      h1_eq.1.symm.trans (hκ₁.symm.trans (hκ₂.trans h2_eq.1))
    have := congrArg Units.val hunit
    simpa only [IsUnit.unit_spec] using this
  have hdvd_h : (h : ℤ) ∣ det2 v v' := (dvd_det2_iff_vecClass_eq hv hv').mpr hcls
  refine ⟨hdvd_h, ?_⟩
  rw [h1_eq.2] at hσ₁
  rw [h2_eq.2] at hσ₂
  have hslope_diff :
      |(v'.2 : ℝ) / (v'.1 : ℝ) - (v.2 : ℝ) / (v.1 : ℝ)| ≤ 2 * (R : ℝ) * Δ_σ := by
    have hsplit : (v'.2 : ℝ) / (v'.1 : ℝ) - (v.2 : ℝ) / (v.1 : ℝ) =
        ((v'.2 : ℝ) / (v'.1 : ℝ) - (w.val.2.1.2 : ℝ) / (w.val.2.1.1 : ℝ)) -
        ((v.2 : ℝ) / (v.1 : ℝ) - (w.val.2.1.2 : ℝ) / (w.val.2.1.1 : ℝ)) := by ring
    rw [hsplit]
    linarith [abs_sub ((v'.2 : ℝ) / (v'.1 : ℝ) - (w.val.2.1.2 : ℝ) / (w.val.2.1.1 : ℝ))
      ((v.2 : ℝ) / (v.1 : ℝ) - (w.val.2.1.2 : ℝ) / (w.val.2.1.1 : ℝ))]
  have hv_box := (Finset.mem_filter.mp hv_mem).1
  have hv'_box := (Finset.mem_filter.mp hv'_mem).1
  have hv1_pos : (0 : ℝ) < (v.1 : ℝ) := lt_of_lt_of_le hA (mem_physBox_iff.mp hv_box).1
  have hv'1_pos : (0 : ℝ) < (v'.1 : ℝ) := lt_of_lt_of_le hA (mem_physBox_iff.mp hv'_box).1
  have hv1_hi : (v.1 : ℝ) ≤ 16 * A := (mem_physBox_iff.mp hv_box).2.1
  have hv'1_hi : (v'.1 : ℝ) ≤ 16 * A := (mem_physBox_iff.mp hv'_box).2.1
  have hdet_eq : (det2 v v' : ℝ) =
      ((v.1 : ℝ) * (v'.1 : ℝ)) * ((v'.2 : ℝ) / (v'.1 : ℝ) - (v.2 : ℝ) / (v.1 : ℝ)) := by
    unfold det2; push_cast; field_simp [hv1_pos.ne', hv'1_pos.ne']
  rw [hdet_eq, abs_mul, abs_of_pos (mul_pos hv1_pos hv'1_pos)]
  have hprod_hi : (v.1 : ℝ) * (v'.1 : ℝ) ≤ 256 * A ^ 2 := by
    calc (v.1 : ℝ) * (v'.1 : ℝ) ≤ (16 * A) * (16 * A) :=
          mul_le_mul hv1_hi hv'1_hi hv'1_pos.le (by positivity)
      _ = 256 * A ^ 2 := by ring
  calc (v.1 : ℝ) * (v'.1 : ℝ) * |(v'.2 : ℝ) / (v'.1 : ℝ) - (v.2 : ℝ) / (v.1 : ℝ)|
      ≤ (256 * A ^ 2) * (2 * (R : ℝ) * Δ_σ) :=
        mul_le_mul hprod_hi hslope_diff (abs_nonneg _) (by positivity)
    _ = 1024 * C_psi * (R : ℝ) * D * Y * (h : ℝ) := by
        dsimp only [Δ_σ]
        field_simp [hA.ne']
        ring

/-- Weighted version of `Interpolation.endpoint_norm_AR_le` for `‖(A ^ R) F‖_κ²` (`κ ≥ 0`). -/
theorem weighted_endpoint_pow_norm_sq_le
    {ι S : Type*} [Fintype S]
    (V_fin : Finset ι) (f : ι → ℂ) (u : ι → EuclideanSpace ℂ S)
    (A : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S) (R : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (F : EuclideanSpace ℂ S) (hF : F = ∑ v ∈ V_fin, f v • u v)
    (M_sup : ℝ) (hf : ∀ v ∈ V_fin, ‖f v‖ ≤ M_sup)
    (R_pair : ι → ι → Prop) [DecidableRel R_pair]
    (hR_symm : ∀ v ∈ V_fin, ∀ v' ∈ V_fin, R_pair v v' → R_pair v' v)
    (hR_supp : ∀ v ∈ V_fin, ∀ v' ∈ V_fin,
      inner ℂ ((A ^ R) (u v)) ((A ^ R) (u v')) ≠ 0 → R_pair v v')
    (Deg : ℕ) (hDeg : ∀ v ∈ V_fin, (V_fin.filter (R_pair v)).card ≤ Deg) :
    physWeightedNormSq κ ((A ^ R) F) ≤
      M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, physWeightedNormSq κ ((A ^ R) (u v)) := by
  unfold physWeightedNormSq
  rw [← Finset.mul_sum]
  have hbase := endpoint_norm_AR_le V_fin f u A R F hF M_sup hf R_pair hR_symm hR_supp Deg hDeg
  calc κ * ‖(A ^ R) F‖ ^ 2
      ≤ κ * (M_sup ^ 2 * (Deg : ℝ) * ∑ v ∈ V_fin, ‖(A ^ R) (u v)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbase hκ
    _ = M_sup ^ 2 * (Deg : ℝ) * (κ * ∑ v ∈ V_fin, ‖(A ^ R) (u v)‖ ^ 2) := by ring

/-- **Endpoint `‖A_D^R F_D‖_κ²` Bound (Lemma 4.3, Concrete Physical State Space)**:
combining the unique-state decomposition (`endpointVec_eq_sum_basepointIndicator`),
`goodTransferOpD_pow_inner_support`, and `lemma43_support_degree_le` gives
`‖(A_D ^ R) f_D‖_κ² ≤ M_sup² * Deg * T_{R, D}` where `T_{R, D} = ∑ v, ‖(A_D ^ R) u_v‖_κ²`
and `Deg = 16 * (2 * ⌊1024 * C_psi * R * D * Y⌋₊ + 1)`. -/
theorem endpoint_pow_norm_sq_le {k z : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {L_val A₀ Y D M N₀ C_psi M_sup : ℝ}
    (hY : 0 < Y) (hD : 0 < D) (hM : 0 < M) (hC_psi : 0 ≤ C_psi) (hM_sup : 0 ≤ M_sup)
    (hVi_nn : ∀ i, 0 ≤ V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (isGood : PhysState h P J (D * Y * M) N₀ → Prop)
    (α β : ℕ → ℂ) (hα_rough : ∀ m, α m ≠ 0 → isRough z m)
    (hsup : ∀ m s : ℕ, ‖α m‖ * ‖β s‖ ≤ M_sup) (R : ℕ) :
    let A_box := D * Y * M
    let A_D := goodTransferOpD h P J A_box N₀ V_i L_val A₀ Y D η_Y ψ₁ isGood
    let Deg := 16 * (2 * ⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ + 1)
    let T_RD := ∑ v ∈ physVecsInBox h A_box N₀,
      physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A_box N₀ v))
    physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (endpointVec h P J A_box N₀ α β)) ≤
      M_sup ^ 2 * (Deg : ℝ) * T_RD := by
  intro A_box A_D Deg T_RD
  have hA_pos : 0 < A_box := by dsimp only [A_box]; positivity
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  exact weighted_endpoint_pow_norm_sq_le
    (physVecsInBox h A_box N₀)
    (endpointVecScalar h P J α β)
    (basepointIndicator h P J A_box N₀)
    A_D R (kappaJHetero_nonneg J hVi_nn)
    (endpointVec h P J A_box N₀ α β)
    (endpointVec_eq_sum_basepointIndicator h P J A_box N₀ hP_prime hP_disj hP_le_z α β hα_rough)
    M_sup (fun v _ => endpointVecScalar_norm_le h P J hM_sup hsup v)
    (detSlopeRel h C_psi (R : ℝ) D Y)
    (fun _ _ _ _ hr => detSlopeRel_symm hr)
    (fun v hv v' hv' hinner =>
      goodTransferOpD_pow_inner_support h P J hA_pos V_i hY hD hC_psi η_Y ψ₁ hψ_supp
        isGood R hv hv' hinner)
    Deg
    (fun v hv => lemma43_support_degree_le hh_pos hA_pos hv)

/-- **Per-Dyadic-Scale Diagonal Spectral Hölder Bound**:
for any self-adjoint `A_D` on `EuclideanSpace ℂ S`, `κ > 0`, `1 ≤ R`, and bounds
`‖f_D‖_κ² ≤ 16 * D * Y * X * E_αβ * ϖ_D` and `‖(A_D^R) f_D‖_κ² ≤ M_sup² * Deg * T_RD`,
`(1 / D) * ‖⟨f_D, A_D f_D⟩_κ‖ ≤ 16 * X * Y * ϖ_D^(1 - 1/(2R)) * E_αβ^(1 - 1/(2R)) * (M_sup² * Deg * (T_RD / (D Y X)))^(1/(2R))`. -/
theorem per_dyadic_scale_spectral_bound_diag
    {S : Type*} [Fintype S]
    {A_D : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S} (hA : A_D.IsSymmetric)
    (f_D : EuclideanSpace ℂ S) {R : ℕ} (hR : 1 ≤ R)
    {κ D Y X E_αβ ϖ_D M_sup Deg T_RD : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (hY : 0 < Y) (hX : 0 < X)
    (hE : 0 ≤ E_αβ) (hϖ : 0 ≤ ϖ_D) (hDeg : 0 ≤ Deg) (hT : 0 ≤ T_RD)
    (hL2 : physWeightedNormSq κ f_D ≤ 16 * D * Y * X * E_αβ * ϖ_D)
    (hAR : physWeightedNormSq κ ((A_D ^ R) f_D) ≤ M_sup ^ 2 * Deg * T_RD) :
    (1 / D) * ‖physWeightedInner κ f_D (A_D f_D)‖ ≤
      16 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
        (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
  have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have hexp1_nn : (0 : ℝ) ≤ 1 - 1 / (2 * (R : ℝ)) := by
    have : 1 / (2 * (R : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hexp2_nn : (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) := by positivity
  have hsh := spectral_holder_selfAdjoint_weighted hA f_D hR hκ
  have hF_rpow :
      (Real.sqrt κ * ‖f_D‖) ^ (2 - 1 / (R : ℝ)) =
        (physWeightedNormSq κ f_D) ^ (1 - 1 / (2 * (R : ℝ))) := by
    rw [← sqrt_mul_norm_sq_eq_physWeightedNormSq hκ.le f_D,
      ← Real.rpow_natCast (Real.sqrt κ * ‖f_D‖) 2,
      ← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    congr 1; push_cast; field_simp [hR_pos.ne']
  have hAR_rpow :
      (Real.sqrt κ * ‖(A_D ^ R) f_D‖) ^ (1 / (R : ℝ)) =
        (physWeightedNormSq κ ((A_D ^ R) f_D)) ^ (1 / (2 * (R : ℝ))) := by
    rw [← sqrt_mul_norm_sq_eq_physWeightedNormSq hκ.le ((A_D ^ R) f_D),
      ← Real.rpow_natCast (Real.sqrt κ * ‖(A_D ^ R) f_D‖) 2,
      ← Real.rpow_mul (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    congr 1; push_cast; field_simp [hR_pos.ne']
  rw [hF_rpow, hAR_rpow] at hsh
  have h1 : (physWeightedNormSq κ f_D) ^ (1 - 1 / (2 * (R : ℝ))) ≤
      (16 * D * Y * X * E_αβ * ϖ_D) ^ (1 - 1 / (2 * (R : ℝ))) :=
    Real.rpow_le_rpow (physWeightedNormSq_nonneg hκ.le f_D) hL2 hexp1_nn
  have h2 : (physWeightedNormSq κ ((A_D ^ R) f_D)) ^ (1 / (2 * (R : ℝ))) ≤
      (M_sup ^ 2 * Deg * T_RD) ^ (1 / (2 * (R : ℝ))) :=
    Real.rpow_le_rpow (physWeightedNormSq_nonneg hκ.le _) hAR hexp2_nn
  have hDYX_pos : 0 < D * Y * X := by positivity
  have hprod_split1 :
      (16 * D * Y * X * E_αβ * ϖ_D) ^ (1 - 1 / (2 * (R : ℝ))) =
        (16 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) * (D * Y * X) ^ (1 - 1 / (2 * (R : ℝ))) *
          E_αβ ^ (1 - 1 / (2 * (R : ℝ))) * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) := by
    rw [show 16 * D * Y * X * E_αβ * ϖ_D = ((16 * (D * Y * X)) * E_αβ) * ϖ_D by ring,
      Real.mul_rpow (by positivity) hϖ,
      Real.mul_rpow (by positivity) hE,
      Real.mul_rpow (by norm_num) hDYX_pos.le]
  have hprod_split2 :
      (M_sup ^ 2 * Deg * T_RD) ^ (1 / (2 * (R : ℝ))) =
        (D * Y * X) ^ (1 / (2 * (R : ℝ))) *
          (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
    rw [show M_sup ^ 2 * Deg * T_RD = (D * Y * X) * (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) by
      field_simp [hDYX_pos.ne']]
    exact Real.mul_rpow hDYX_pos.le (by positivity)
  have hDYX_comb :
      (D * Y * X) ^ (1 - 1 / (2 * (R : ℝ))) * (D * Y * X) ^ (1 / (2 * (R : ℝ))) = D * Y * X := by
    rw [← Real.rpow_add hDYX_pos]
    have : (1 - 1 / (2 * (R : ℝ))) + 1 / (2 * (R : ℝ)) = 1 := by ring
    rw [this, Real.rpow_one]
  have h16_le : (16 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 16 := by
    calc (16 : ℝ) ^ (1 - 1 / (2 * (R : ℝ)))
        ≤ (16 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := Real.rpow_one 16
  have hinner_le :
      ‖physWeightedInner κ f_D (A_D f_D)‖ ≤
        16 * (D * Y * X) * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
          (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
    calc ‖physWeightedInner κ f_D (A_D f_D)‖
        ≤ (physWeightedNormSq κ f_D) ^ (1 - 1 / (2 * (R : ℝ))) *
            (physWeightedNormSq κ ((A_D ^ R) f_D)) ^ (1 / (2 * (R : ℝ))) := hsh
      _ ≤ (16 * D * Y * X * E_αβ * ϖ_D) ^ (1 - 1 / (2 * (R : ℝ))) *
            (M_sup ^ 2 * Deg * T_RD) ^ (1 / (2 * (R : ℝ))) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg (physWeightedNormSq_nonneg hκ.le _) _)
            (Real.rpow_nonneg (by positivity) _)
      _ = (16 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) *
            ((D * Y * X) ^ (1 - 1 / (2 * (R : ℝ))) * (D * Y * X) ^ (1 / (2 * (R : ℝ)))) *
            ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
            (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
          rw [hprod_split1, hprod_split2]; ring
      _ = (16 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) * (D * Y * X) *
            ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
            (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
          rw [hDYX_comb]
      _ ≤ 16 * (D * Y * X) *
            ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
            (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
          have hrest_nn : 0 ≤ (D * Y * X) * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) *
              E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
              (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by positivity
          nlinarith [h16_le, hrest_nn]
  calc (1 / D) * ‖physWeightedInner κ f_D (A_D f_D)‖
      ≤ (1 / D) * (16 * (D * Y * X) * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) *
          E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
          (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = 16 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
          (M_sup ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
        field_simp [hD.ne']

/-- **Per-Dyadic-Scale Off-Diagonal Spectral Hölder + Polarization Bound (`final-paper.md` §3.1)**:
for general `f_D ≠ g_D`, combines `polarization_hermitian` (`spectral_holder_bilinear_selfAdjoint_weighted`),
the `L²` bounds `‖f_D‖_κ², ‖g_D‖_κ² ≤ 16 D Y X E_αβ ϖ_D`, and the polarized endpoint power bounds
`‖A_D^R (f_D + I^j g_D)‖_κ² ≤ (2 M_sup)² * Deg * T_RD` to obtain
`(1 / D) * ‖⟨f_D, A_D g_D⟩_κ‖ ≤ 64 * X * Y * ϖ_D^(1 - 1/(2R)) * E_αβ^(1 - 1/(2R)) * (4 M_sup² * Deg * (T_RD / (D Y X)))^(1/(2R))`. -/
theorem per_dyadic_scale_spectral_bound
    {S : Type*} [Fintype S]
    {A_D : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S} (hA : A_D.IsSymmetric)
    (f_D g_D : EuclideanSpace ℂ S) {R : ℕ} (hR : 1 ≤ R)
    {κ D Y X E_αβ ϖ_D M_sup Deg T_RD : ℝ}
    (hκ : 0 < κ) (hD : 0 < D) (hY : 0 < Y) (hX : 0 < X)
    (hE : 0 ≤ E_αβ) (hϖ : 0 ≤ ϖ_D) (hDeg : 0 ≤ Deg) (hT : 0 ≤ T_RD)
    (hL2_f : physWeightedNormSq κ f_D ≤ 16 * D * Y * X * E_αβ * ϖ_D)
    (hL2_g : physWeightedNormSq κ g_D ≤ 16 * D * Y * X * E_αβ * ϖ_D)
    (hAR_pol : ∀ j : Fin 4,
      physWeightedNormSq κ ((A_D ^ R) (f_D + Complex.I ^ (j : ℕ) • g_D)) ≤
        (2 * M_sup) ^ 2 * Deg * T_RD) :
    (1 / D) * ‖physWeightedInner κ f_D (A_D g_D)‖ ≤
      64 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
        ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
  have hpol := polarization_hermitian A_D f_D g_D
  have hrew : physWeightedInner κ f_D (A_D g_D) =
      (1 / 4 : ℂ) * ∑ j : Fin 4,
        (-Complex.I) ^ (j : ℕ) *
          physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
            (A_D (f_D + Complex.I ^ (j : ℕ) • g_D)) := by
    unfold physWeightedInner
    rw [hpol, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnorm_pol :
      ‖physWeightedInner κ f_D (A_D g_D)‖ ≤
        (1 / 4 : ℝ) * ∑ j : Fin 4,
          ‖physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
            (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖ := by
    rw [hrew, norm_mul]
    have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖∑ j : Fin 4, (-Complex.I) ^ (j : ℕ) *
            physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
              (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖
        ≤ ∑ j : Fin 4, ‖(-Complex.I) ^ (j : ℕ) *
            physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
              (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖ := norm_sum_le _ _
      _ = ∑ j : Fin 4,
            ‖physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
              (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  have hL2_Hj : ∀ j : Fin 4,
      physWeightedNormSq κ (f_D + Complex.I ^ (j : ℕ) • g_D) ≤ 16 * D * Y * X * (4 * E_αβ) * ϖ_D := by
    intro j
    unfold physWeightedNormSq at hL2_f hL2_g ⊢
    have htri : ‖f_D + Complex.I ^ (j : ℕ) • g_D‖ ≤ ‖f_D‖ + ‖g_D‖ := by
      calc ‖f_D + Complex.I ^ (j : ℕ) • g_D‖
          ≤ ‖f_D‖ + ‖Complex.I ^ (j : ℕ) • g_D‖ := norm_add_le _ _
        _ = ‖f_D‖ + ‖g_D‖ := by rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hsq : ‖f_D + Complex.I ^ (j : ℕ) • g_D‖ ^ 2 ≤ 2 * ‖f_D‖ ^ 2 + 2 * ‖g_D‖ ^ 2 := by
      have h1 : ‖f_D + Complex.I ^ (j : ℕ) • g_D‖ ^ 2 ≤ (‖f_D‖ + ‖g_D‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖f_D‖ - ‖g_D‖)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hκ.le]
  have hper_j : ∀ j : Fin 4,
      (1 / D) * ‖physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
        (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖ ≤
        64 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
          ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
    intro j
    have hdiag := per_dyadic_scale_spectral_bound_diag hA (f_D + Complex.I ^ (j : ℕ) • g_D) hR
      hκ hD hY hX (by positivity : 0 ≤ 4 * E_αβ) hϖ hDeg hT
      (hL2_Hj j) (hAR_pol j)
    have h4_rpow : (4 * E_αβ) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 4 * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) := by
      rw [Real.mul_rpow (by norm_num) hE]
      have hR_ge : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have h4_le : (4 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 4 := by
        calc (4 : ℝ) ^ (1 - 1 / (2 * (R : ℝ)))
            ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (0 : ℝ) < 1 / (2 * (R : ℝ)) := by positivity
              linarith)
          _ = 4 := Real.rpow_one 4
      exact mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hE _)
    calc (1 / D) * ‖physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
            (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖
        ≤ 16 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * (4 * E_αβ) ^ (1 - 1 / (2 * (R : ℝ))) *
            ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := hdiag
      _ ≤ 16 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * (4 * E_αβ ^ (1 - 1 / (2 * (R : ℝ)))) *
            ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
          exact mul_le_mul_of_nonneg_left h4_rpow (by positivity)
      _ = 64 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
            ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by ring
  calc (1 / D) * ‖physWeightedInner κ f_D (A_D g_D)‖
      ≤ (1 / D) * ((1 / 4 : ℝ) * ∑ j : Fin 4,
          ‖physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
            (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖) :=
        mul_le_mul_of_nonneg_left hnorm_pol (by positivity)
    _ = (1 / 4 : ℝ) * ∑ j : Fin 4,
          (1 / D) * ‖physWeightedInner κ (f_D + Complex.I ^ (j : ℕ) • g_D)
            (A_D (f_D + Complex.I ^ (j : ℕ) • g_D))‖ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (1 / 4 : ℝ) * ∑ _j : Fin 4,
          64 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
            ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (by norm_num)
    _ = 64 * X * Y * ϖ_D ^ (1 - 1 / (2 * (R : ℝ))) * E_αβ ^ (1 - 1 / (2 * (R : ℝ))) *
          ((2 * M_sup) ^ 2 * Deg * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) := by
        simp [Finset.sum_const]

end EndpointAndSpectralBounds

/-! ## Section 4: Lemma 2.1(3) Anisotropic Grid Averaging Error Bound -/

section RootAverageBridge

/-- Elementary logarithm-vs-power bound (`ε > 0`, `1 ≤ x`): `log x ≤ x ^ ε / ε`. -/
private lemma transfer_log_le_rpow_div {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.log x ≤ x ^ ε / ε := by
  have hx_pos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx_pos ε
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀' hε]
  linarith

/-- **`s`-Graph Lipschitz Boundary-Cell Count Bound**: on the `M₁ × M₁ × M₂` anisotropic grid
(`h₁ = 15 / M₁`, `h₂ = 1 / M₂`), a graph `s = γ(t₀, r̃)` satisfying
`|γ(t₁, r₁) - γ(t₂, r₂)| ≤ G_lip * (|t₁ - t₂| + |r₁ - r₂|)` on `[1, 2] × [0, 1]` intersects at most
`30 * M₁ * M₂ * (1 + G_lip * (h₁ + h₂) / h₁)` cells (mirroring `RootAverage.boundary_cells_lipschitz_le`). -/
theorem boundary_cells_s_lipschitz_le {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    {G_lip : ℝ} (hG : 0 ≤ G_lip) {γ : ℝ → ℝ → ℝ}
    (hγ : ∀ t₁ ∈ Set.Icc (1 : ℝ) 2, ∀ t₂ ∈ Set.Icc (1 : ℝ) 2,
      ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |γ t₁ r₁ - γ t₂ r₂| ≤ G_lip * (|t₁ - t₂| + |r₁ - r₂|)) :
    let h₁ : ℝ := 15 / (M₁ : ℝ)
    let h₂ : ℝ := 1 / (M₂ : ℝ)
    let B_graph : Finset (Fin M₁ × Fin M₁ × Fin M₂) :=
      Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.1 = γ p.2.1 p.2.2
    (B_graph.card : ℝ) ≤ 30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) := by
  dsimp only
  let h₁ : ℝ := 15 / (M₁ : ℝ)
  let h₂ : ℝ := 1 / (M₂ : ℝ)
  let B_graph : Finset (Fin M₁ × Fin M₁ × Fin M₂) :=
    Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.1 = γ p.2.1 p.2.2
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh1_pos : 0 < h₁ := div_pos (by norm_num) hM1_pos
  have hh2_pos : 0 < h₂ := div_pos one_pos hM2_pos
  let Δ : ℝ := G_lip * (h₁ + h₂)
  have hΔ_nn : 0 ≤ Δ := mul_nonneg hG (by linarith)
  -- For each `(j, k) : Fin M₁ × Fin M₂`, bound the number of `i : Fin M₁` with `(i, j, k) ∈ B_graph`.
  have hfib_le : ∀ jk : Fin M₁ × Fin M₂,
      (((Finset.univ : Finset (Fin M₁)).filter fun i => (i, jk.1, jk.2) ∈ B_graph).card : ℝ) ≤
      30 * (1 + Δ / h₁) := by
    rintro ⟨j, k⟩
    let y₀ : ℝ := gridYLo M₁ j
    let r₀ : ℝ := gridZLo M₂ k
    let x₀ : ℝ := γ y₀ r₀
    have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast j.isLt
    have hk_le : ((k.val + 1 : ℕ) : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast k.isLt
    have hy0_mem : y₀ ∈ Set.Icc (1 : ℝ) 2 := by
      dsimp only [y₀]; unfold gridYLo
      refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg j.val) (div_nonneg zero_le_one hM1_pos.le)], ?_⟩
      have h1 : (j.val : ℝ) * (1 / (M₁ : ℝ)) ≤ (M₁ : ℝ) * (1 / (M₁ : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one hM1_pos.le)
        push_cast at hj_le; linarith
      have h2 : (M₁ : ℝ) * (1 / (M₁ : ℝ)) = 1 := mul_div_cancel₀ 1 hM1_pos.ne'
      linarith
    have hr0_mem : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [r₀]; unfold gridZLo
      refine ⟨mul_nonneg (Nat.cast_nonneg k.val) (div_nonneg zero_le_one hM2_pos.le), ?_⟩
      have h1 : (k.val : ℝ) * (1 / (M₂ : ℝ)) ≤ (M₂ : ℝ) * (1 / (M₂ : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one hM2_pos.le)
        push_cast at hk_le; linarith
      have h2 : (M₂ : ℝ) * (1 / (M₂ : ℝ)) = 1 := mul_div_cancel₀ 1 hM2_pos.ne'
      linarith
    let L_int : ℤ := Int.ceil ((x₀ - 1 - Δ) / h₁ - 1)
    let U_int : ℤ := Int.floor ((x₀ - 1 + Δ) / h₁)
    have hinj : (((Finset.univ : Finset (Fin M₁)).filter fun i => (i, j, k) ∈ B_graph).card : ℕ) ≤
        (Finset.Icc L_int U_int).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin M₁ => (i.val : ℤ)) ?_
        (fun i₁ _ i₂ _ heq => Fin.ext (Int.ofNat.inj heq))
      intro i hi
      have hiB : (i, j, k) ∈ B_graph := (Finset.mem_filter.mp hi).2
      rcases (Finset.mem_filter.mp hiB).2 with ⟨⟨x, y, z⟩, ⟨hx, hy, hz⟩, hx_eq⟩
      dsimp only at hx hy hz hx_eq
      have hx_sub : x ∈ Set.Icc (gridXLo M₁ i) (gridXHi M₁ i) := by
        unfold gridCellX at hx; split_ifs at hx
        · exact hx
        · exact Set.Ico_subset_Icc_self hx
      have hy_sub : y ∈ Set.Icc (gridYLo M₁ j) (gridYHi M₁ j) := by
        unfold gridCellY at hy; split_ifs at hy
        · exact hy
        · exact Set.Ico_subset_Icc_self hy
      have hz_sub : z ∈ Set.Icc (gridZLo M₂ k) (gridZHi M₂ k) := Set.Ico_subset_Icc_self hz
      have hy_full : y ∈ Set.Icc (1 : ℝ) 2 := by
        refine ⟨le_trans hy0_mem.1 hy_sub.1, le_trans hy_sub.2 ?_⟩
        unfold gridYHi
        have h1 : ((j.val + 1 : ℕ) : ℝ) * (1 / (M₁ : ℝ)) ≤ (M₁ : ℝ) * (1 / (M₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hj_le (div_nonneg zero_le_one hM1_pos.le)
        have h2 : (M₁ : ℝ) * (1 / (M₁ : ℝ)) = 1 := mul_div_cancel₀ 1 hM1_pos.ne'
        linarith
      have hz_full : z ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans hr0_mem.1 hz_sub.1, le_trans hz_sub.2 ?_⟩
        unfold gridZHi
        have h1 : ((k.val + 1 : ℕ) : ℝ) * (1 / (M₂ : ℝ)) ≤ (M₂ : ℝ) * (1 / (M₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_le (div_nonneg zero_le_one hM2_pos.le)
        have h2 : (M₂ : ℝ) * (1 / (M₂ : ℝ)) = 1 := mul_div_cancel₀ 1 hM2_pos.ne'
        linarith
      have hy_dist : |y - y₀| ≤ h₁ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hy_sub.1)]
        have hlen : gridYHi M₁ j - gridYLo M₁ j = 1 / (M₁ : ℝ) := by
          unfold gridYHi gridYLo; push_cast; ring
        have h1le15 : 1 / (M₁ : ℝ) ≤ h₁ := by
          dsimp only [h₁]; exact div_le_div_of_nonneg_right (by norm_num) hM1_pos.le
        linarith [hy_sub.2]
      have hz_dist : |z - r₀| ≤ h₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hz_sub.1)]
        have hlen : gridZHi M₂ k - gridZLo M₂ k = h₂ := by
          unfold gridZHi gridZLo; dsimp only [h₂]; push_cast; ring
        linarith [hz_sub.2]
      have hx_dist : |x - x₀| ≤ Δ := by
        rw [hx_eq]
        calc |γ y z - γ y₀ r₀|
            ≤ G_lip * (|y - y₀| + |z - r₀|) := hγ y hy_full y₀ hy0_mem z hz_full r₀ hr0_mem
          _ ≤ G_lip * (h₁ + h₂) := mul_le_mul_of_nonneg_left (add_le_add hy_dist hz_dist) hG
      have hx_lo_bd : x₀ - Δ ≤ x := by linarith [(abs_le.mp hx_dist).1]
      have hx_hi_bd : x ≤ x₀ + Δ := by linarith [(abs_le.mp hx_dist).2]
      have hi_lo : (x₀ - 1 - Δ) / h₁ - 1 ≤ (i.val : ℝ) := by
        have h1 : x ≤ 1 + ((i.val : ℝ) + 1) * h₁ := by
          have := hx_sub.2; unfold gridXHi at this; push_cast at this; exact this
        have h2 : (x₀ - 1 - Δ) / h₁ ≤ (i.val : ℝ) + 1 := by
          rw [div_le_iff₀ hh1_pos]; linarith
        linarith
      have hi_hi : (i.val : ℝ) ≤ (x₀ - 1 + Δ) / h₁ := by
        have h1 : 1 + (i.val : ℝ) * h₁ ≤ x := hx_sub.1
        rw [le_div_iff₀ hh1_pos]; linarith
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast hi_lo),
        Int.le_floor.mpr (by exact_mod_cast hi_hi)⟩)
    have hIcc_le : ((Finset.Icc L_int U_int).card : ℝ) ≤ 2 + 2 * (Δ / h₁) := by
      by_cases hLU : L_int ≤ U_int
      · have hcard : ((Finset.Icc L_int U_int).card : ℝ) = (U_int : ℝ) - (L_int : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ U_int + 1 - L_int := by omega
          have hcast : ((U_int + 1 - L_int).toNat : ℤ) = U_int + 1 - L_int := Int.toNat_of_nonneg hnn
          have hR : (((U_int + 1 - L_int).toNat : ℕ) : ℝ) = ((U_int + 1 - L_int : ℤ) : ℝ) := by
            exact_mod_cast hcast
          rw [hR]; push_cast; ring
        rw [hcard]
        have hU_le : (U_int : ℝ) ≤ (x₀ - 1 + Δ) / h₁ := Int.floor_le _
        have hL_ge : (x₀ - 1 - Δ) / h₁ - 1 ≤ (L_int : ℝ) := Int.le_ceil _
        have hgap : (x₀ - 1 + Δ) / h₁ - ((x₀ - 1 - Δ) / h₁ - 1) + 1 = 2 + 2 * (Δ / h₁) := by
          field_simp [hh1_pos.ne']; ring
        linarith
      · rw [Finset.Icc_eq_empty hLU, Finset.card_empty, Nat.cast_zero]
        positivity
    have hcast : (((Finset.univ : Finset (Fin M₁)).filter fun i => (i, j, k) ∈ B_graph).card : ℝ) ≤
        ((Finset.Icc L_int U_int).card : ℝ) := by exact_mod_cast hinj
    linarith [hIcc_le, div_nonneg hΔ_nn hh1_pos.le]
  -- Sum the fiber bound over `(j, k) : Fin M₁ × Fin M₂`.
  have hB_eq : B_graph.card =
      ∑ jk : Fin M₁ × Fin M₂,
        ((Finset.univ : Finset (Fin M₁)).filter fun i => (i, jk.1, jk.2) ∈ B_graph).card := by
    have hbi : B_graph =
        (Finset.univ : Finset (Fin M₁ × Fin M₂)).biUnion fun jk =>
          ((Finset.univ : Finset (Fin M₁)).filter fun i => (i, jk.1, jk.2) ∈ B_graph).image
            fun i => (i, jk.1, jk.2) := by
      ext ⟨i, j, k⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨(j, k), i, h, rfl, rfl, rfl⟩
      · rintro ⟨⟨j', k'⟩, i', hi', rfl, rfl, rfl⟩; exact hi'
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun jk _ => Finset.card_image_of_injective _
        (fun i₁ i₂ heq => congrArg Prod.fst heq)
    · intro jk₁ _ jk₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨i₂, _, heq⟩
      have h1 : jk₂.1 = jk₁.1 := congrArg (fun p : Fin M₁ × Fin M₁ × Fin M₂ => p.2.1) heq
      have h2 : jk₂.2 = jk₁.2 := congrArg (fun p : Fin M₁ × Fin M₁ × Fin M₂ => p.2.2) heq
      exact hne (Prod.ext h1.symm h2.symm)
  rw [hB_eq, Nat.cast_sum]
  calc ∑ jk : Fin M₁ × Fin M₂,
          (((Finset.univ : Finset (Fin M₁)).filter fun i => (i, jk.1, jk.2) ∈ B_graph).card : ℝ)
      ≤ ∑ _jk : Fin M₁ × Fin M₂, (30 * (1 + Δ / h₁)) := Finset.sum_le_sum fun jk _ => hfib_le jk
    _ = ((Finset.univ : Finset (Fin M₁ × Fin M₂)).card : ℝ) * (30 * (1 + Δ / h₁)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        dsimp only [Δ]; ring

/-- **Vertical Slice Boundary-Cell Count Bound**: a vertical hyperplane `r̃ = ξ` (`p.2.2 = ξ`)
intersects at most `M₁ ^ 2` cells of the `M₁ × M₁ × M₂` anisotropic grid (at most one `k : Fin M₂`). -/
theorem boundary_cells_vertical_le {M₁ M₂ : ℕ} (hM₂ : 1 ≤ M₂) (ξ : ℝ) :
    let B_vert : Finset (Fin M₁ × Fin M₁ × Fin M₂) :=
      Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.2.2 = ξ
    B_vert.card ≤ M₁ ^ 2 := by
  intro B_vert
  by_cases hE : B_vert = ∅
  · rw [hE, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨⟨i₀, j₀, k₀⟩, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    rcases (Finset.mem_filter.mp hc₀).2 with ⟨p₀, ⟨_, _, hp₀z⟩, hξ₀⟩
    have hξ_k₀ : ξ ∈ gridCellZ M₂ k₀ := hξ₀ ▸ hp₀z
    have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 0 < 1 / (M₂ : ℝ) := div_pos one_pos hM2_pos
    have hk_eq : ∀ c ∈ B_vert, c.2.2 = k₀ := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨p, ⟨_, _, hpz⟩, hξ⟩
      have hξ_k : ξ ∈ gridCellZ M₂ c.2.2 := hξ ▸ hpz
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : ((c.2.2.val + 1 : ℕ) : ℝ) ≤ (k₀.val : ℝ) := by exact_mod_cast hlt
        have hb : gridZHi M₂ c.2.2 ≤ gridZLo M₂ k₀ := by
          unfold gridZHi gridZLo; exact mul_le_mul_of_nonneg_right hle hstep.le
        linarith [hξ_k.2, hξ_k₀.1]
      · have hle : ((k₀.val + 1 : ℕ) : ℝ) ≤ (c.2.2.val : ℝ) := by exact_mod_cast hgt
        have hb : gridZHi M₂ k₀ ≤ gridZLo M₂ c.2.2 := by
          unfold gridZHi gridZLo; exact mul_le_mul_of_nonneg_right hle hstep.le
        linarith [hξ_k₀.2, hξ_k.1]
    have hsub : B_vert ⊆ (Finset.univ : Finset (Fin M₁ × Fin M₁)).image
        (fun ij => (ij.1, ij.2, k₀)) := by
      intro c hc
      rw [Finset.mem_image]
      refine ⟨(c.1, c.2.1), Finset.mem_univ _, ?_⟩
      exact Prod.ext rfl (Prod.ext rfl (hk_eq c hc).symm)
    calc B_vert.card
        ≤ ((Finset.univ : Finset (Fin M₁ × Fin M₁)).image (fun ij => (ij.1, ij.2, k₀))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin M₁ × Fin M₁)).card := Finset.card_image_le
      _ = M₁ ^ 2 := by simp [sq]

/-- **Combined Lipschitz + Vertical Boundary-Cell Volume Budget**:
on the anisotropic grid `M₁ = ⌈h^(2 c₁)⌉₊`, `M₂ = ⌈h^(c₁)⌉₊` (`h ≥ 1`, `c₁ > 0`),
any boundary cell set `B_cells` covered by `N_t` `t₀`-Lipschitz graphs, `N_s` `s`-Lipschitz graphs
(both with Lipschitz constant `≤ G_lip`), and `N_v` vertical slices satisfies
`B_cells.card / (M₁^2 * M₂) ≤ (32 * (N_t + N_s) * (1 + G_lip) + N_v) * h ^ (-c₁)`. -/
theorem boundary_cells_budget_from_lipschitz
    {h N_t N_s N_v : ℕ} (hh : 1 ≤ h) {c₁ G_lip : ℝ} (hc₁ : 0 < c₁) (hG : 0 ≤ G_lip)
    (Γ_t : Fin N_t → ℝ → ℝ → ℝ)
    (hΓ_t : ∀ m, ∀ s₁ ∈ Set.Icc (1 : ℝ) 16, ∀ s₂ ∈ Set.Icc (1 : ℝ) 16,
      ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |Γ_t m s₁ r₁ - Γ_t m s₂ r₂| ≤ G_lip * (|s₁ - s₂| + |r₁ - r₂|))
    (Γ_s : Fin N_s → ℝ → ℝ → ℝ)
    (hΓ_s : ∀ m, ∀ t₁ ∈ Set.Icc (1 : ℝ) 2, ∀ t₂ ∈ Set.Icc (1 : ℝ) 2,
      ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
      |Γ_s m t₁ r₁ - Γ_s m t₂ r₂| ≤ G_lip * (|t₁ - t₂| + |r₁ - r₂|))
    (Ξ : Fin N_v → ℝ)
    (B_cells : Finset (Fin ⌈(h : ℝ) ^ (2 * c₁)⌉₊ × Fin ⌈(h : ℝ) ^ (2 * c₁)⌉₊ × Fin ⌈(h : ℝ) ^ c₁⌉₊))
    (hcover : ∀ c ∈ B_cells,
      (∃ m : Fin N_t, ∃ p ∈ gridCell ⌈(h : ℝ) ^ (2 * c₁)⌉₊ ⌈(h : ℝ) ^ c₁⌉₊ c, p.2.1 = Γ_t m p.1 p.2.2) ∨
      (∃ m : Fin N_s, ∃ p ∈ gridCell ⌈(h : ℝ) ^ (2 * c₁)⌉₊ ⌈(h : ℝ) ^ c₁⌉₊ c, p.1 = Γ_s m p.2.1 p.2.2) ∨
      (∃ m : Fin N_v, ∃ p ∈ gridCell ⌈(h : ℝ) ^ (2 * c₁)⌉₊ ⌈(h : ℝ) ^ c₁⌉₊ c, p.2.2 = Ξ m)) :
    let M₁ := ⌈(h : ℝ) ^ (2 * c₁)⌉₊
    let M₂ := ⌈(h : ℝ) ^ c₁⌉₊
    (B_cells.card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
      (32 * ((N_t : ℝ) + (N_s : ℝ)) * (1 + G_lip) + (N_v : ℝ)) * (h : ℝ) ^ (-c₁) := by
  intro M₁ M₂
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hM1_ge : (h : ℝ) ^ (2 * c₁) ≤ (M₁ : ℝ) := Nat.le_ceil _
  have hM2_ge : (h : ℝ) ^ c₁ ≤ (M₂ : ℝ) := Nat.le_ceil _
  have hM1_ge1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := le_trans (Real.one_le_rpow hh_ge1 (by linarith)) hM1_ge
    exact_mod_cast this
  have hM2_ge1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := le_trans (Real.one_le_rpow hh_ge1 hc₁.le) hM2_ge
    exact_mod_cast this
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let h₁ : ℝ := 15 / (M₁ : ℝ)
  let h₂ : ℝ := 1 / (M₂ : ℝ)
  let Bt : Fin N_t → Finset (Fin M₁ × Fin M₁ × Fin M₂) := fun m =>
    Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.2.1 = Γ_t m p.1 p.2.2
  let Bs : Fin N_s → Finset (Fin M₁ × Fin M₁ × Fin M₂) := fun m =>
    Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.1 = Γ_s m p.2.1 p.2.2
  let Bv : Fin N_v → Finset (Fin M₁ × Fin M₁ × Fin M₂) := fun m =>
    Finset.univ.filter fun c => ∃ p ∈ gridCell M₁ M₂ c, p.2.2 = Ξ m
  have hsub : B_cells ⊆ (Finset.univ.biUnion Bt) ∪ (Finset.univ.biUnion Bs) ∪ (Finset.univ.biUnion Bv) := by
    intro c hc
    rcases hcover c hc with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
  have hcard_le : B_cells.card ≤
      (∑ m : Fin N_t, (Bt m).card) + (∑ m : Fin N_s, (Bs m).card) + (∑ m : Fin N_v, (Bv m).card) := by
    calc B_cells.card
        ≤ ((Finset.univ.biUnion Bt) ∪ (Finset.univ.biUnion Bs) ∪ (Finset.univ.biUnion Bv)).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ.biUnion Bt) ∪ (Finset.univ.biUnion Bs)).card + (Finset.univ.biUnion Bv).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ.biUnion Bt).card + (Finset.univ.biUnion Bs).card + (Finset.univ.biUnion Bv).card :=
          add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ (∑ m : Fin N_t, (Bt m).card) + (∑ m : Fin N_s, (Bs m).card) + (∑ m : Fin N_v, (Bv m).card) :=
          add_le_add (add_le_add Finset.card_biUnion_le Finset.card_biUnion_le) Finset.card_biUnion_le
  have hh1_le : h₁ ≤ 15 * (h : ℝ) ^ (-c₁) := by
    have hpow : (h : ℝ) ^ c₁ ≤ (h : ℝ) ^ (2 * c₁) :=
      Real.rpow_le_rpow_of_exponent_le hh_ge1 (by linarith)
    have hinv : 1 / (M₁ : ℝ) ≤ (h : ℝ) ^ (-c₁) := by
      rw [Real.rpow_neg hh_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hh_pos c₁) (le_trans hpow hM1_ge)
    dsimp only [h₁]
    rw [show (15 : ℝ) / (M₁ : ℝ) = 15 * (1 / (M₁ : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hh2_le : h₂ ≤ (h : ℝ) ^ (-c₁) := by
    dsimp only [h₂]
    rw [Real.rpow_neg hh_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hh_pos c₁) hM2_ge
  have hgraph_frac :
      30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
        32 * (1 + G_lip) * (h : ℝ) ^ (-c₁) := by
    have hrew :
        30 * (M₁ : ℝ) * (M₂ : ℝ) * (1 + G_lip * (h₁ + h₂) / h₁) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) =
          2 * h₁ + 2 * G_lip * (h₁ + h₂) := by
      dsimp only [h₁]; field_simp [hM1_pos.ne', hM2_pos.ne']; ring
    rw [hrew]
    have hpow_nn : 0 ≤ (h : ℝ) ^ (-c₁) := Real.rpow_nonneg hh_pos.le _
    nlinarith [hh1_le, hh2_le, hG, hpow_nn]
  have hBt_sum : (∑ m : Fin N_t, ((Bt m).card : ℝ)) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
      (N_t : ℝ) * (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) := by
    rw [Finset.sum_div]
    calc ∑ m : Fin N_t, ((Bt m).card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
        ≤ ∑ _m : Fin N_t, (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 := (boundary_cells_lipschitz_le hM1_ge1 hM2_ge1 hG (hΓ_t m)).1
          exact le_trans (div_le_div_of_nonneg_right h1 (by positivity)) hgraph_frac
      _ = (N_t : ℝ) * (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) := by simp [Finset.sum_const]
  have hBs_sum : (∑ m : Fin N_s, ((Bs m).card : ℝ)) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
      (N_s : ℝ) * (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) := by
    rw [Finset.sum_div]
    calc ∑ m : Fin N_s, ((Bs m).card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
        ≤ ∑ _m : Fin N_s, (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 := boundary_cells_s_lipschitz_le hM1_ge1 hM2_ge1 hG (hΓ_s m)
          exact le_trans (div_le_div_of_nonneg_right h1 (by positivity)) hgraph_frac
      _ = (N_s : ℝ) * (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) := by simp [Finset.sum_const]
  have hBv_sum : (∑ m : Fin N_v, ((Bv m).card : ℝ)) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
      (N_v : ℝ) * (h : ℝ) ^ (-c₁) := by
    rw [Finset.sum_div]
    calc ∑ m : Fin N_v, ((Bv m).card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
        ≤ ∑ _m : Fin N_v, (h : ℝ) ^ (-c₁) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 : ((Bv m).card : ℝ) ≤ (M₁ : ℝ) ^ 2 := by
            exact_mod_cast boundary_cells_vertical_le (M₁ := M₁) hM2_ge1 (Ξ m)
          calc ((Bv m).card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
              ≤ (M₁ : ℝ) ^ 2 / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ = h₂ := by dsimp only [h₂]; field_simp [hM1_pos.ne', hM2_pos.ne']
            _ ≤ (h : ℝ) ^ (-c₁) := hh2_le
      _ = (N_v : ℝ) * (h : ℝ) ^ (-c₁) := by simp [Finset.sum_const]
  have hcardR : (B_cells.card : ℝ) ≤
      (∑ m : Fin N_t, ((Bt m).card : ℝ)) + (∑ m : Fin N_s, ((Bs m).card : ℝ)) +
        (∑ m : Fin N_v, ((Bv m).card : ℝ)) := by exact_mod_cast hcard_le
  calc (B_cells.card : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
      ≤ ((∑ m : Fin N_t, ((Bt m).card : ℝ)) + (∑ m : Fin N_s, ((Bs m).card : ℝ)) +
          (∑ m : Fin N_v, ((Bv m).card : ℝ))) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) :=
        div_le_div_of_nonneg_right hcardR (by positivity)
    _ = (∑ m : Fin N_t, ((Bt m).card : ℝ)) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) +
        (∑ m : Fin N_s, ((Bs m).card : ℝ)) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) +
        (∑ m : Fin N_v, ((Bv m).card : ℝ)) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) := by ring
    _ ≤ (N_t : ℝ) * (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) +
        (N_s : ℝ) * (32 * (1 + G_lip) * (h : ℝ) ^ (-c₁)) +
        (N_v : ℝ) * (h : ℝ) ^ (-c₁) := add_le_add (add_le_add hBt_sum hBs_sum) hBv_sum
    _ = (32 * ((N_t : ℝ) + (N_s : ℝ)) * (1 + G_lip) + (N_v : ℝ)) * (h : ℝ) ^ (-c₁) := by ring

/-- **Subexponential-vs-Power Asymptotic Comparison**:
for any `c₁ > 0`, `C_tot > 0`, `C_sub ≥ 0`, `γ < 1`, `ρ < 1`, `C_R ≥ 0`, `E ≥ 0`,
there exists an explicit threshold `h₀ ≥ 3` such that for all `h ≥ h₀` and all `0 ≤ R ≤ C_R * (log h)^ρ`,
`C_tot * exp(C_sub * (log h)^γ) * h^(-c₁) ≤ (log h)^(-(2 * E * R))`. -/
theorem subexp_mul_rpow_neg_le_log_rpow_neg
    {c₁ C_tot C_sub γ ρ C_R E : ℝ}
    (hc₁ : 0 < c₁) (hC_tot : 0 < C_tot) (hC_sub : 0 ≤ C_sub)
    (hγ : γ < 1) (hρ : ρ < 1) (hC_R : 0 ≤ C_R) (hE : 0 ≤ E) :
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧
      ∀ h : ℕ, h₀ ≤ h → ∀ R : ℝ, 0 ≤ R → R ≤ C_R * (Real.log (h : ℝ)) ^ ρ →
        C_tot * Real.exp (C_sub * (Real.log (h : ℝ)) ^ γ) * (h : ℝ) ^ (-c₁) ≤
          (Real.log (h : ℝ)) ^ (-(2 * E * R)) := by
  set γ' : ℝ := max γ 0
  set ρ' : ℝ := max ρ 0
  have hγ'_lt : γ' < 1 := max_lt hγ zero_lt_one
  have hρ'_lt : ρ' < 1 := max_lt hρ zero_lt_one
  have h1γ_pos : 0 < 1 - γ' := by linarith
  set η : ℝ := (1 - ρ') / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let L₁ : ℝ := max 1 ((3 / c₁) * max (Real.log C_tot) 0)
  let L₂ : ℝ := (3 * C_sub / c₁ + 1) ^ (1 / (1 - γ'))
  let L₃ : ℝ := (6 * E * C_R / (η * c₁) + 1) ^ (1 / η)
  let L₀ : ℝ := max L₁ (max L₂ L₃)
  refine ⟨max 3 ⌈Real.exp L₀⌉₊, le_max_left _ _, ?_⟩
  intro h hh R hR_nn hR_le
  have hh_ge3 : 3 ≤ h := le_trans (le_max_left _ _) hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hhexp : Real.exp L₀ ≤ (h : ℝ) := by
    have h1 : (⌈Real.exp L₀⌉₊ : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hh
    exact le_trans (Nat.le_ceil _) h1
  set L : ℝ := Real.log (h : ℝ)
  have hL_ge_L0 : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos L₀) hhexp
    rwa [Real.log_exp] at this
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_L0)
  have hL_pos : 0 < L := by linarith
  have hL_ge_L1 : L₁ ≤ L := le_trans (le_max_left _ _) hL_ge_L0
  have hL_ge_L2 : L₂ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_L0)
  have hL_ge_L3 : L₃ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge_L0)
  -- Term 1: `log C_tot ≤ (c₁ / 3) * L`.
  have ht1 : Real.log C_tot ≤ (c₁ / 3) * L := by
    have h1 : (3 / c₁) * max (Real.log C_tot) 0 ≤ L := le_trans (le_max_right _ _) hL_ge_L1
    have h2 : max (Real.log C_tot) 0 ≤ (c₁ / 3) * L := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c₁ / 3)
      have hsimp : (c₁ / 3) * ((3 / c₁) * max (Real.log C_tot) 0) = max (Real.log C_tot) 0 := by
        field_simp [hc₁.ne']
      linarith
    exact le_trans (le_max_left _ _) h2
  -- Term 2: `C_sub * L ^ γ ≤ (c₁ / 3) * L`.
  have ht2 : C_sub * L ^ γ ≤ (c₁ / 3) * L := by
    have hL_pow_ge : 3 * C_sub / c₁ + 1 ≤ L ^ (1 - γ') := by
      have hbase_nn : 0 ≤ 3 * C_sub / c₁ + 1 := by positivity
      calc 3 * C_sub / c₁ + 1
          = ((3 * C_sub / c₁ + 1) ^ (1 / (1 - γ'))) ^ (1 - γ') := by
              rw [← Real.rpow_mul hbase_nn]
              have : 1 / (1 - γ') * (1 - γ') = 1 := one_div_mul_cancel h1γ_pos.ne'
              rw [this, Real.rpow_one]
        _ ≤ L ^ (1 - γ') := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hL_ge_L2 h1γ_pos.le
    have hC_le : C_sub ≤ (c₁ / 3) * L ^ (1 - γ') := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 3 * C_sub / c₁ ≤ L ^ (1 - γ'))
        (by positivity : (0 : ℝ) ≤ c₁ / 3)
      have hsimp : (c₁ / 3) * (3 * C_sub / c₁) = C_sub := by field_simp [hc₁.ne']
      linarith
    have hγ_le : L ^ γ ≤ L ^ γ' := Real.rpow_le_rpow_of_exponent_le hL_ge1 (le_max_left _ _)
    calc C_sub * L ^ γ
        ≤ C_sub * L ^ γ' := mul_le_mul_of_nonneg_left hγ_le hC_sub
      _ ≤ ((c₁ / 3) * L ^ (1 - γ')) * L ^ γ' :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hL_pos.le _)
      _ = (c₁ / 3) * (L ^ (1 - γ') * L ^ γ') := by ring
      _ = (c₁ / 3) * L := by
          rw [← Real.rpow_add hL_pos]; congr 1; simp
  -- Term 3: `2 * E * R * log L ≤ (c₁ / 3) * L`.
  have ht3 : 2 * E * R * Real.log L ≤ (c₁ / 3) * L := by
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
    have hlogL_le : Real.log L ≤ L ^ η / η := transfer_log_le_rpow_div hη_pos hL_ge1
    have hρ_le : L ^ ρ ≤ L ^ ρ' := Real.rpow_le_rpow_of_exponent_le hL_ge1 (le_max_left _ _)
    have hR_le' : R ≤ C_R * L ^ ρ' := le_trans hR_le (mul_le_mul_of_nonneg_left hρ_le hC_R)
    have hL_pow_ge : 6 * E * C_R / (η * c₁) + 1 ≤ L ^ η := by
      have hbase_nn : 0 ≤ 6 * E * C_R / (η * c₁) + 1 := by positivity
      calc 6 * E * C_R / (η * c₁) + 1
          = ((6 * E * C_R / (η * c₁) + 1) ^ (1 / η)) ^ η := by
              rw [← Real.rpow_mul hbase_nn]
              have : 1 / η * η = 1 := one_div_mul_cancel hη_pos.ne'
              rw [this, Real.rpow_one]
        _ ≤ L ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hL_ge_L3 hη_pos.le
    have hcoef_le : 2 * E * C_R / η ≤ (c₁ / 3) * L ^ η := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 6 * E * C_R / (η * c₁) ≤ L ^ η)
        (by positivity : (0 : ℝ) ≤ c₁ / 3)
      have hsimp : (c₁ / 3) * (6 * E * C_R / (η * c₁)) = 2 * E * C_R / η := by
        field_simp [hc₁.ne', hη_pos.ne']; ring
      linarith
    have hexp_sum : ρ' + η + η = 1 := by dsimp only [η]; ring
    calc 2 * E * R * Real.log L
        ≤ 2 * E * (C_R * L ^ ρ') * (L ^ η / η) := by
          have h1 : 2 * E * R ≤ 2 * E * (C_R * L ^ ρ') :=
            mul_le_mul_of_nonneg_left hR_le' (by positivity)
          exact mul_le_mul h1 hlogL_le hlogL_nn (by positivity)
      _ = (2 * E * C_R / η) * (L ^ ρ' * L ^ η) := by ring
      _ ≤ ((c₁ / 3) * L ^ η) * (L ^ ρ' * L ^ η) :=
          mul_le_mul_of_nonneg_right hcoef_le (by positivity)
      _ = (c₁ / 3) * ((L ^ ρ' * L ^ η) * L ^ η) := by ring
      _ = (c₁ / 3) * L := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, hexp_sum, Real.rpow_one]
  -- Combine via `exp`.
  have hLHS_eq :
      C_tot * Real.exp (C_sub * L ^ γ) * (h : ℝ) ^ (-c₁) =
        Real.exp (Real.log C_tot + C_sub * L ^ γ - c₁ * L) := by
    conv_lhs => rw [Real.rpow_def_of_pos hh_pos, ← Real.exp_log hC_tot, ← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp only [L]; ring
  have hRHS_eq : L ^ (-(2 * E * R)) = Real.exp (-(2 * E * R) * Real.log L) := by
    rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
  rw [hLHS_eq, hRHS_eq]
  exact Real.exp_le_exp.mpr (by linarith [ht1, ht2, ht3])

/-- **Lemma 2.1(3) Anisotropic Grid Averaging Error Bound (Direct Boundary-Budget Form)**:
plugs `RootAverage.prop48_anisotropic_grid_average` with `c₁ = δ₁ / 100`, `M₁ = ⌈h^(2 c₁)⌉₊`,
`M₂ = ⌈h^c₁⌉₊`, subexponential `S_max`, total active path mass `∑ ‖w_path‖`, and boundary fraction
`N_bdry / (M₁^2 * M₂) ≤ C_B * exp(C_G * L^(ρ + β)) * h^(-c₁)` (`ρ + β < 1`, `ρ < 1`, `R ≤ C_R L^ρ`)
to prove the entire basepoint-averaging error is `≤ (log h)^(-(2 * E * R))` for all `h ≥ h₀`. -/
theorem lemma21_root_average_error_of_bdry_count
    {δ₁ ρ β C_R C_S C_W C_B C_G E : ℝ}
    (hδ₁ : 0 < δ₁) (hρ : ρ < 1) (hρβ : ρ + β < 1)
    (hC_R : 0 ≤ C_R) (hC_S : 0 ≤ C_S) (hC_W : 0 ≤ C_W)
    (hC_B : 0 ≤ C_B) (hE : 0 ≤ E) :
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧
      ∀ {ι : Type*} (P_set : Finset ι)
        {h S_max N_bdry : ℕ} {A B₀ R_val : ℝ}
        (w_path : ι → ℂ) (S_path S₀ S₂ : ι → ℕ) (l_crt : ι → ℤ)
        (ind : ι → ℝ × ℝ × ℝ → ℝ)
        (B_cells : ι → Finset
          (Fin ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊ ×
            Fin ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊ ×
            Fin ⌈(h : ℝ) ^ (δ₁ / 100)⌉₊)),
        let c₁ : ℝ := δ₁ / 100
        let L : ℝ := Real.log (h : ℝ)
        let M₁ : ℕ := ⌈(h : ℝ) ^ (2 * c₁)⌉₊
        let M₂ : ℕ := ⌈(h : ℝ) ^ c₁⌉₊
        h₀ ≤ h →
        2 ≤ A → 2 ≤ B₀ → A ≤ (h : ℝ) → B₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * B₀ →
        (h : ℝ) ^ δ₁ ≤ min A B₀ →
        S_max ≤ h →
        (S_max : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) →
        (∑ q ∈ P_set, ‖w_path q‖) ≤ Real.exp (C_W * L ^ (ρ + β)) →
        (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤ C_B * Real.exp (C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) →
        0 ≤ R_val → R_val ≤ C_R * L ^ ρ →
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
        L ^ (-(2 * E * R_val)) := by
  set c₁ : ℝ := δ₁ / 100
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨C_err, hC_err, h48⟩ := prop48_anisotropic_grid_average hc₁
  let C_tot : ℝ := C_err * (10 + C_B)
  have hC_tot : 0 < C_tot := mul_pos hC_err (by linarith)
  let C_sub : ℝ := C_W + max C_S C_G
  have hC_sub : 0 ≤ C_sub := add_nonneg hC_W (le_trans hC_S (le_max_left _ _))
  obtain ⟨h₀, hh₀, hasymp⟩ :=
    subexp_mul_rpow_neg_le_log_rpow_neg hc₁ hC_tot hC_sub hρβ hρ hC_R hE
  refine ⟨h₀, hh₀, ?_⟩
  intro ι P_set h S_max N_bdry A B₀ R_val w_path S_path S₀ S₂ l_crt ind B_cells
  dsimp only
  intro hh hA_lo hB_lo hA_le hB_le hh_le hmin_ge hSmax_le hSmax_exp hW_exp hB_bd
    hR_nn hR_le hS_data hind_data hB_data
  set L : ℝ := Real.log (h : ℝ)
  let M₁ : ℕ := ⌈(h : ℝ) ^ (2 * c₁)⌉₊
  let M₂ : ℕ := ⌈(h : ℝ) ^ c₁⌉₊
  have hh_ge3 : 3 ≤ h := le_trans hh₀ hh
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hL_ge1 : 1 ≤ L := by
    have h3 : Real.exp 1 ≤ (h : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge3
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hLγ_nn : 0 ≤ L ^ (ρ + β) := Real.rpow_nonneg hL_pos.le _
  have hM1_ge : (h : ℝ) ^ (2 * c₁) ≤ (M₁ : ℝ) := Nat.le_ceil _
  have hM2_ge : (h : ℝ) ^ c₁ ≤ (M₂ : ℝ) := Nat.le_ceil _
  have hM1_ge1 : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := le_trans (Real.one_le_rpow hh_ge1 (by linarith)) hM1_ge
    exact_mod_cast this
  have hM2_ge1 : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := le_trans (Real.one_le_rpow hh_ge1 hc₁.le) hM2_ge
    exact_mod_cast this
  have hM1_le : (M₁ : ℝ) ≤ 2 * (h : ℝ) ^ (2 * c₁) := by
    have h1 : (M₁ : ℝ) < (h : ℝ) ^ (2 * c₁) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hh_pos.le _)
    have h2 : (1 : ℝ) ≤ (h : ℝ) ^ (2 * c₁) := Real.one_le_rpow hh_ge1 (by linarith)
    linarith
  have hM2_le : (M₂ : ℝ) ≤ 2 * (h : ℝ) ^ c₁ := by
    have h1 : (M₂ : ℝ) < (h : ℝ) ^ c₁ + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg hh_pos.le _)
    have h2 : (1 : ℝ) ≤ (h : ℝ) ^ c₁ := Real.one_le_rpow hh_ge1 hc₁.le
    linarith
  have hbase := h48 P_set w_path S_path S₀ S₂ l_crt ind B_cells
    hA_lo hB_lo hA_le hB_le hh_le hM1_ge1 hM2_ge1 hSmax_le hS_data hind_data hB_data
  -- Bound each of the three error terms inside `h48`.
  have hmin_pos : 0 < min A B₀ := lt_min (by linarith) (by linarith)
  have hterm1 :
      C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁ * (S_max : ℝ) ^ (3 / 4 : ℝ) /
          (min A B₀) ^ (1 / 4 : ℝ) ≤
        8 * C_err * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
    have hnum_M : (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁ ≤ 8 * (h : ℝ) ^ (6 * c₁) := by
      have hM1_sq : (M₁ : ℝ) ^ 2 ≤ 4 * (h : ℝ) ^ (4 * c₁) := by
        calc (M₁ : ℝ) ^ 2
            ≤ (2 * (h : ℝ) ^ (2 * c₁)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM1_le 2
          _ = 4 * ((h : ℝ) ^ (2 * c₁) * (h : ℝ) ^ (2 * c₁)) := by ring
          _ = 4 * (h : ℝ) ^ (4 * c₁) := by rw [← Real.rpow_add hh_pos]; ring_nf
      calc (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁
          ≤ (4 * (h : ℝ) ^ (4 * c₁)) * (2 * (h : ℝ) ^ c₁) * (h : ℝ) ^ c₁ := by
            have h1 := mul_le_mul hM1_sq hM2_le (Nat.cast_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh_pos.le _)
        _ = 8 * (((h : ℝ) ^ (4 * c₁) * (h : ℝ) ^ c₁) * (h : ℝ) ^ c₁) := by ring
        _ = 8 * (h : ℝ) ^ (6 * c₁) := by
            rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]; ring_nf
    have hS_pow : (S_max : ℝ) ^ (3 / 4 : ℝ) ≤ Real.exp (max C_S C_G * L ^ (ρ + β)) := by
      calc (S_max : ℝ) ^ (3 / 4 : ℝ)
          ≤ (Real.exp (C_S * L ^ (ρ + β))) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hSmax_exp (by norm_num)
        _ = Real.exp ((3 / 4 : ℝ) * (C_S * L ^ (ρ + β))) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
        _ ≤ Real.exp (max C_S C_G * L ^ (ρ + β)) := by
            refine Real.exp_le_exp.mpr ?_
            have hCS_le : C_S ≤ max C_S C_G := le_max_left _ _
            have h1 : (3 / 4 : ℝ) * C_S ≤ max C_S C_G := by linarith
            nlinarith [hLγ_nn]
    have hden_ge : (h : ℝ) ^ (25 * c₁) ≤ (min A B₀) ^ (1 / 4 : ℝ) := by
      calc (h : ℝ) ^ (25 * c₁)
          = ((h : ℝ) ^ δ₁) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul hh_pos.le]; congr 1; dsimp only [c₁]; ring
        _ ≤ (min A B₀) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hh_pos.le _) hmin_ge (by norm_num)
    have hdiv_pow : (h : ℝ) ^ (6 * c₁) / (h : ℝ) ^ (25 * c₁) ≤ (h : ℝ) ^ (-c₁) := by
      rw [← Real.rpow_sub hh_pos]
      exact Real.rpow_le_rpow_of_exponent_le hh_ge1 (by linarith)
    calc C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁ * (S_max : ℝ) ^ (3 / 4 : ℝ) /
            (min A B₀) ^ (1 / 4 : ℝ)
        = C_err * (((M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁) * (S_max : ℝ) ^ (3 / 4 : ℝ)) /
            (min A B₀) ^ (1 / 4 : ℝ) := by ring
      _ ≤ C_err * ((8 * (h : ℝ) ^ (6 * c₁)) * Real.exp (max C_S C_G * L ^ (ρ + β))) /
            (h : ℝ) ^ (25 * c₁) := by
          refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hh_pos _) hden_ge
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hnum_M hS_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
            hC_err.le
      _ = 8 * C_err * Real.exp (max C_S C_G * L ^ (ρ + β)) *
            ((h : ℝ) ^ (6 * c₁) / (h : ℝ) ^ (25 * c₁)) := by ring
      _ ≤ 8 * C_err * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) :=
          mul_le_mul_of_nonneg_left hdiv_pow (by positivity)
  have hterm2 :
      C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) ≤
        2 * C_err * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
    have hAB_pos : 0 < A * B₀ := by nlinarith
    have hh_div : (h : ℝ) / (A * B₀) ≤ 1 := (div_le_one hAB_pos).mpr hh_le
    have hM_ratio : (M₂ : ℝ) / (M₁ : ℝ) ≤ 2 * (h : ℝ) ^ (-c₁) := by
      calc (M₂ : ℝ) / (M₁ : ℝ)
          ≤ (2 * (h : ℝ) ^ c₁) / (h : ℝ) ^ (2 * c₁) :=
            div_le_div₀ (by positivity) hM2_le (Real.rpow_pos_of_pos hh_pos _) hM1_ge
        _ = 2 * ((h : ℝ) ^ c₁ / (h : ℝ) ^ (2 * c₁)) := by ring
        _ = 2 * (h : ℝ) ^ (-c₁) := by rw [← Real.rpow_sub hh_pos]; ring_nf
    have hexp_ge1 : 1 ≤ Real.exp (max C_S C_G * L ^ (ρ + β)) :=
      Real.one_le_exp (mul_nonneg (le_trans hC_S (le_max_left _ _)) hLγ_nn)
    calc C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀)
        = C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * ((h : ℝ) / (A * B₀)) := by ring
      _ ≤ C_err * (2 * (h : ℝ) ^ (-c₁)) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hM_ratio hC_err.le) hh_div
            (div_nonneg hh_pos.le hAB_pos.le) (by positivity)
      _ = 2 * C_err * 1 * (h : ℝ) ^ (-c₁) := by ring
      _ ≤ 2 * C_err * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh_pos.le _)
          exact mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
  have hterm3 :
      C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
        C_err * C_B * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
    have hexp_le : Real.exp (C_G * L ^ (ρ + β)) ≤ Real.exp (max C_S C_G * L ^ (ρ + β)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hLγ_nn)
    calc C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))
        = C_err * ((N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))) := by ring
      _ ≤ C_err * (C_B * Real.exp (C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁)) :=
          mul_le_mul_of_nonneg_left hB_bd hC_err.le
      _ ≤ C_err * (C_B * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_err.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC_B)
            (Real.rpow_nonneg hh_pos.le _)
      _ = C_err * C_B * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by ring
  have hbracket :
      C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁ * (S_max : ℝ) ^ (3 / 4 : ℝ) /
          (min A B₀) ^ (1 / 4 : ℝ) +
        C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) +
        C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
      C_tot * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
    dsimp only [C_tot]; linarith [hterm1, hterm2, hterm3]
  have hsum_nn : 0 ≤ ∑ q ∈ P_set, ‖w_path q‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖_‖
      ≤ (∑ q ∈ P_set, ‖w_path q‖) *
          (C_err * (M₁ : ℝ) ^ 2 * (M₂ : ℝ) * (h : ℝ) ^ c₁ * (S_max : ℝ) ^ (3 / 4 : ℝ) /
              (min A B₀) ^ (1 / 4 : ℝ) +
            C_err * ((M₂ : ℝ) / (M₁ : ℝ)) * (h : ℝ) / (A * B₀) +
            C_err * (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ))) := hbase
    _ ≤ Real.exp (C_W * L ^ (ρ + β)) *
          (C_tot * Real.exp (max C_S C_G * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁)) :=
        mul_le_mul hW_exp hbracket (by positivity) (Real.exp_pos _).le
    _ = C_tot * (Real.exp (C_W * L ^ (ρ + β)) * Real.exp (max C_S C_G * L ^ (ρ + β))) *
          (h : ℝ) ^ (-c₁) := by ring
    _ = C_tot * Real.exp (C_sub * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
        rw [← Real.exp_add]; congr 2; dsimp only [C_sub]; ring
    _ ≤ L ^ (-(2 * E * R_val)) := hasymp h hh R_val hR_nn hR_le

/-- **Lemma 2.1(3) Anisotropic Grid Averaging Error Bound (Lipschitz + Vertical Curve Form)**:
combines `RootAverage.prop48_anisotropic_grid_average`, `RootAverage.boundary_cells_lipschitz_le`,
`boundary_cells_s_lipschitz_le`, and `boundary_cells_vertical_le` with the subexponential active path
budgets (`S_max`, `∑ ‖w_path‖`, `G_lip`, `O(R) + |Ξ(π)|` curves) to prove the full basepoint-averaging
error is `≤ (Real.log h) ^ (-(2 * E * R))` for all sufficiently large `h`. -/
theorem lemma21_root_average_error
    {δ₁ ρ β C_R C_S C_W C_G C_N C_N_exp E : ℝ}
    (hδ₁ : 0 < δ₁) (hρ : ρ < 1) (hρβ : ρ + β < 1)
    (hC_R : 0 ≤ C_R) (hC_S : 0 ≤ C_S) (hC_W : 0 ≤ C_W)
    (hC_G : 0 ≤ C_G) (hC_N : 0 ≤ C_N) (hE : 0 ≤ E) :
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧
      ∀ {ι : Type*} (P_set : Finset ι)
        {h S_max : ℕ} {A B₀ R_val G_lip : ℝ}
        (w_path : ι → ℂ) (S_path S₀ S₂ : ι → ℕ) (l_crt : ι → ℤ)
        (ind : ι → ℝ × ℝ × ℝ → ℝ)
        (B_cells : ι → Finset
          (Fin ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊ ×
            Fin ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊ ×
            Fin ⌈(h : ℝ) ^ (δ₁ / 100)⌉₊))
        (N_t N_s N_v : ι → ℕ)
        (Γ_t : ∀ q, Fin (N_t q) → ℝ → ℝ → ℝ)
        (Γ_s : ∀ q, Fin (N_s q) → ℝ → ℝ → ℝ)
        (Ξ : ∀ q, Fin (N_v q) → ℝ),
        let c₁ : ℝ := δ₁ / 100
        let L : ℝ := Real.log (h : ℝ)
        let M₁ : ℕ := ⌈(h : ℝ) ^ (2 * c₁)⌉₊
        let M₂ : ℕ := ⌈(h : ℝ) ^ c₁⌉₊
        h₀ ≤ h →
        2 ≤ A → 2 ≤ B₀ → A ≤ (h : ℝ) → B₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * B₀ →
        (h : ℝ) ^ δ₁ ≤ min A B₀ →
        S_max ≤ h →
        (S_max : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) →
        (∑ q ∈ P_set, ‖w_path q‖) ≤ Real.exp (C_W * L ^ (ρ + β)) →
        0 ≤ G_lip → G_lip ≤ Real.exp (C_G * L ^ (ρ + β)) →
        0 ≤ R_val → R_val ≤ C_R * L ^ ρ →
        (∀ q ∈ P_set,
          Squarefree (S_path q) ∧ S_path q ≤ S_max ∧ Nat.Coprime (S_path q) h ∧
          S_path q = S₀ q * S₂ q ∧ Nat.Coprime (S₀ q) (S₂ q)) →
        (∀ q ∈ P_set, Measurable (ind q) ∧ ∀ p, 0 ≤ ind q p ∧ ind q p ≤ 1) →
        (∀ q ∈ P_set,
          ((N_t q : ℝ) + (N_s q : ℝ) + (N_v q : ℝ)) ≤ C_N * Real.exp (C_N_exp * L ^ (ρ + β)) ∧
          (∀ m, ∀ s₁ ∈ Set.Icc (1 : ℝ) 16, ∀ s₂ ∈ Set.Icc (1 : ℝ) 16,
            ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
            |Γ_t q m s₁ r₁ - Γ_t q m s₂ r₂| ≤ G_lip * (|s₁ - s₂| + |r₁ - r₂|)) ∧
          (∀ m, ∀ t₁ ∈ Set.Icc (1 : ℝ) 2, ∀ t₂ ∈ Set.Icc (1 : ℝ) 2,
            ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
            |Γ_s q m t₁ r₁ - Γ_s q m t₂ r₂| ≤ G_lip * (|t₁ - t₂| + |r₁ - r₂|)) ∧
          (∀ c ∈ B_cells q,
            (∃ m : Fin (N_t q), ∃ p ∈ gridCell M₁ M₂ c, p.2.1 = Γ_t q m p.1 p.2.2) ∨
            (∃ m : Fin (N_s q), ∃ p ∈ gridCell M₁ M₂ c, p.1 = Γ_s q m p.2.1 p.2.2) ∨
            (∃ m : Fin (N_v q), ∃ p ∈ gridCell M₁ M₂ c, p.2.2 = Ξ q m)) ∧
          (∀ c : Fin M₁ × Fin M₁ × Fin M₂, c ∉ B_cells q →
            ∃ v : ℝ, ∀ p ∈ gridCell M₁ M₂ c, ind q p = v)) →
        let T_sum : ℂ := ∑ q ∈ P_set, w_path q *
          ((∑ uv ∈ pathBasepoints h (S₀ q) (S₂ q) (l_crt q) A B₀,
              ind q ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ)
        ‖T_sum / ((A * B₀ : ℝ) : ℂ) -
          ((kappaH h * zeta2Inv : ℝ) : ℂ) *
            ∑ q ∈ P_set, w_path q *
              ((∏ p ∈ (S_path q).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind q (x, y, z) : ℝ) : ℂ)‖ ≤
        L ^ (-(2 * E * R_val)) := by
  set c₁ : ℝ := δ₁ / 100
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  obtain ⟨h₀, hh₀, hmain⟩ :=
    lemma21_root_average_error_of_bdry_count (C_B := 64 * C_N) (C_G := C_N_exp + C_G)
      hδ₁ hρ hρβ hC_R hC_S hC_W (by positivity) hE
  refine ⟨h₀, hh₀, ?_⟩
  intro ι P_set h S_max A B₀ R_val G_lip w_path S_path S₀ S₂ l_crt ind B_cells N_t N_s N_v Γ_t Γ_s Ξ
  dsimp only
  intro hh hA_lo hB_lo hA_le hB_le hh_le hmin_ge hSmax_le hSmax_exp hW_exp hG_nn hG_exp
    hR_nn hR_le hS_data hind_data hB_data
  set L : ℝ := Real.log (h : ℝ)
  let M₁ : ℕ := ⌈(h : ℝ) ^ (2 * c₁)⌉₊
  let M₂ : ℕ := ⌈(h : ℝ) ^ c₁⌉₊
  have hh_ge1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : 1 ≤ L := by
    have h3 : Real.exp 1 ≤ (h : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_trans hh₀ hh
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hLγ_nn : 0 ≤ L ^ (ρ + β) := Real.rpow_nonneg (by linarith) _
  let N_bdry : ℕ := P_set.sup (fun q => (B_cells q).card)
  have hB_card_le : ∀ q ∈ P_set, (B_cells q).card ≤ N_bdry := fun q hq =>
    Finset.le_sup (f := fun q => (B_cells q).card) hq
  have hN_bdry_frac :
      (N_bdry : ℝ) / ((M₁ : ℝ) ^ 2 * (M₂ : ℝ)) ≤
        64 * C_N * Real.exp ((C_N_exp + C_G) * L ^ (ρ + β)) * (h : ℝ) ^ (-c₁) := by
    by_cases hPe : P_set = ∅
    · have h0 : N_bdry = 0 := by simp [N_bdry, hPe]
      rw [h0, Nat.cast_zero, zero_div]; positivity
    · obtain ⟨q₀, hq₀, hmax⟩ := Finset.exists_mem_eq_sup P_set
        (Finset.nonempty_iff_ne_empty.mpr hPe) (fun q => (B_cells q).card)
      have hEq : N_bdry = (B_cells q₀).card := hmax
      rw [hEq]
      rcases hB_data q₀ hq₀ with ⟨hN_le, hΓt, hΓs, hcov, _⟩
      have hbud := boundary_cells_budget_from_lipschitz hh_ge1 hc₁ hG_nn
        (Γ_t q₀) hΓt (Γ_s q₀) hΓs (Ξ q₀) (B_cells q₀) hcov
      have hexpG_ge1 : 1 ≤ Real.exp (C_G * L ^ (ρ + β)) :=
        Real.one_le_exp (mul_nonneg hC_G hLγ_nn)
      have h1G : 1 + G_lip ≤ 2 * Real.exp (C_G * L ^ (ρ + β)) := by linarith
      have hcoef :
          32 * ((N_t q₀ : ℝ) + (N_s q₀ : ℝ)) * (1 + G_lip) + (N_v q₀ : ℝ) ≤
            64 * C_N * Real.exp ((C_N_exp + C_G) * L ^ (ρ + β)) := by
        have hsum_bd : (N_t q₀ : ℝ) + (N_s q₀ : ℝ) + (N_v q₀ : ℝ) ≤
            C_N * Real.exp (C_N_exp * L ^ (ρ + β)) := hN_le
        have hNv_nn : (0 : ℝ) ≤ (N_v q₀ : ℝ) := Nat.cast_nonneg _
        have hNtNs_nn : (0 : ℝ) ≤ (N_t q₀ : ℝ) + (N_s q₀ : ℝ) := by positivity
        calc 32 * ((N_t q₀ : ℝ) + (N_s q₀ : ℝ)) * (1 + G_lip) + (N_v q₀ : ℝ)
            ≤ 32 * ((N_t q₀ : ℝ) + (N_s q₀ : ℝ) + (N_v q₀ : ℝ)) * (1 + G_lip) := by nlinarith
          _ ≤ 32 * (C_N * Real.exp (C_N_exp * L ^ (ρ + β))) * (2 * Real.exp (C_G * L ^ (ρ + β))) := by
              have h1 := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 32)
              exact mul_le_mul h1 h1G (by linarith) (by positivity)
          _ = 64 * C_N * (Real.exp (C_N_exp * L ^ (ρ + β)) * Real.exp (C_G * L ^ (ρ + β))) := by ring
          _ = 64 * C_N * Real.exp ((C_N_exp + C_G) * L ^ (ρ + β)) := by
              rw [← Real.exp_add]; congr 2; ring
      exact le_trans hbud (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hh_pos.le _))
  exact hmain P_set w_path S_path S₀ S₂ l_crt ind B_cells hh hA_lo hB_lo hA_le hB_le hh_le
    hmin_ge hSmax_le hSmax_exp hW_exp hN_bdry_frac hR_nn hR_le hS_data hind_data
    (fun q hq => ⟨hB_card_le q hq, (hB_data q hq).2.2.2.2⟩)

/-- **One-Sided (`R = 1`) Anisotropic Grid Averaging Error Bound (`≤ (log h) ^ (-E)`)**:
specializes `lemma21_root_average_error` to `R = 1` (`ρ = 0`, `C_R = 1`, `E' = E / 2`) for
good-state truncation / Lemma 4.10 absolute-sum basepoint averaging. -/
theorem lemma21_root_average_error_one_sided
    {δ₁ β C_S C_W C_G C_N C_N_exp E : ℝ}
    (hδ₁ : 0 < δ₁) (hβ : β < 1)
    (hC_S : 0 ≤ C_S) (hC_W : 0 ≤ C_W)
    (hC_G : 0 ≤ C_G) (hC_N : 0 ≤ C_N) (hE : 0 ≤ E) :
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧
      ∀ {ι : Type*} (P_set : Finset ι)
        {h S_max : ℕ} {A B₀ G_lip : ℝ}
        (w_path : ι → ℂ) (S_path S₀ S₂ : ι → ℕ) (l_crt : ι → ℤ)
        (ind : ι → ℝ × ℝ × ℝ → ℝ)
        (B_cells : ι → Finset
          (Fin ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊ ×
            Fin ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊ ×
            Fin ⌈(h : ℝ) ^ (δ₁ / 100)⌉₊))
        (N_t N_s N_v : ι → ℕ)
        (Γ_t : ∀ q, Fin (N_t q) → ℝ → ℝ → ℝ)
        (Γ_s : ∀ q, Fin (N_s q) → ℝ → ℝ → ℝ)
        (Ξ : ∀ q, Fin (N_v q) → ℝ),
        let c₁ : ℝ := δ₁ / 100
        let L : ℝ := Real.log (h : ℝ)
        let M₁ : ℕ := ⌈(h : ℝ) ^ (2 * c₁)⌉₊
        let M₂ : ℕ := ⌈(h : ℝ) ^ c₁⌉₊
        h₀ ≤ h →
        2 ≤ A → 2 ≤ B₀ → A ≤ (h : ℝ) → B₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * B₀ →
        (h : ℝ) ^ δ₁ ≤ min A B₀ →
        S_max ≤ h →
        (S_max : ℝ) ≤ Real.exp (C_S * L ^ β) →
        (∑ q ∈ P_set, ‖w_path q‖) ≤ Real.exp (C_W * L ^ β) →
        0 ≤ G_lip → G_lip ≤ Real.exp (C_G * L ^ β) →
        (∀ q ∈ P_set,
          Squarefree (S_path q) ∧ S_path q ≤ S_max ∧ Nat.Coprime (S_path q) h ∧
          S_path q = S₀ q * S₂ q ∧ Nat.Coprime (S₀ q) (S₂ q)) →
        (∀ q ∈ P_set, Measurable (ind q) ∧ ∀ p, 0 ≤ ind q p ∧ ind q p ≤ 1) →
        (∀ q ∈ P_set,
          ((N_t q : ℝ) + (N_s q : ℝ) + (N_v q : ℝ)) ≤ C_N * Real.exp (C_N_exp * L ^ β) ∧
          (∀ m, ∀ s₁ ∈ Set.Icc (1 : ℝ) 16, ∀ s₂ ∈ Set.Icc (1 : ℝ) 16,
            ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
            |Γ_t q m s₁ r₁ - Γ_t q m s₂ r₂| ≤ G_lip * (|s₁ - s₂| + |r₁ - r₂|)) ∧
          (∀ m, ∀ t₁ ∈ Set.Icc (1 : ℝ) 2, ∀ t₂ ∈ Set.Icc (1 : ℝ) 2,
            ∀ r₁ ∈ Set.Icc (0 : ℝ) 1, ∀ r₂ ∈ Set.Icc (0 : ℝ) 1,
            |Γ_s q m t₁ r₁ - Γ_s q m t₂ r₂| ≤ G_lip * (|t₁ - t₂| + |r₁ - r₂|)) ∧
          (∀ c ∈ B_cells q,
            (∃ m : Fin (N_t q), ∃ p ∈ gridCell M₁ M₂ c, p.2.1 = Γ_t q m p.1 p.2.2) ∨
            (∃ m : Fin (N_s q), ∃ p ∈ gridCell M₁ M₂ c, p.1 = Γ_s q m p.2.1 p.2.2) ∨
            (∃ m : Fin (N_v q), ∃ p ∈ gridCell M₁ M₂ c, p.2.2 = Ξ q m)) ∧
          (∀ c : Fin M₁ × Fin M₁ × Fin M₂, c ∉ B_cells q →
            ∃ v : ℝ, ∀ p ∈ gridCell M₁ M₂ c, ind q p = v)) →
        let T_sum : ℂ := ∑ q ∈ P_set, w_path q *
          ((∑ uv ∈ pathBasepoints h (S₀ q) (S₂ q) (l_crt q) A B₀,
              ind q ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ)
        ‖T_sum / ((A * B₀ : ℝ) : ℂ) -
          ((kappaH h * zeta2Inv : ℝ) : ℂ) *
            ∑ q ∈ P_set, w_path q *
              ((∏ p ∈ (S_path q).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
              ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind q (x, y, z) : ℝ) : ℂ)‖ ≤
        L ^ (-E) := by
  obtain ⟨h₀, hh₀, hmain⟩ := lemma21_root_average_error (ρ := 0) (β := β) (C_R := 1) (E := E / 2)
    (C_N_exp := C_N_exp) hδ₁ zero_lt_one (by simpa using hβ) zero_le_one hC_S hC_W hC_G hC_N (by positivity)
  refine ⟨h₀, hh₀, ?_⟩
  intro ι P_set h S_max A B₀ G_lip w_path S_path S₀ S₂ l_crt ind B_cells N_t N_s N_v Γ_t Γ_s Ξ
  dsimp only
  intro hh hA_lo hB_lo hA_le hB_le hh_le hmin_ge hSmax_le hSmax_exp hW_exp hG_nn hG_exp
    hS_data hind_data hB_data
  have hres := hmain P_set (R_val := 1) w_path S_path S₀ S₂ l_crt ind B_cells N_t N_s N_v Γ_t Γ_s Ξ
    hh hA_lo hB_lo hA_le hB_le hh_le hmin_ge hSmax_le
    (by simpa using hSmax_exp) (by simpa using hW_exp) hG_nn (by simpa using hG_exp)
    zero_le_one (by simp) hS_data hind_data (by simpa using hB_data)
  have hexp : -(2 * (E / 2) * (1 : ℝ)) = -E := by ring
  simpa only [hexp] using hres

end RootAverageBridge

/-! ## Section 5: Good-State Truncation & Dyadic Collapse Bridge -/

section GoodStateTruncationAndCollapse

/-- Pointwise norm bound on `endpointVec`: if `0 ≤ M_sup` and `‖α m‖ * ‖β s‖ ≤ M_sup` everywhere,
then `‖endpointVec h P J A B₀ α β s‖ ≤ M_sup` for every physical state `s`. -/
lemma endpointVec_norm_le {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    {M_sup : ℝ} (hM_sup : 0 ≤ M_sup)
    {α β : ℕ → ℂ} (hsup : ∀ m s : ℕ, ‖α m‖ * ‖β s‖ ≤ M_sup)
    (s : PhysState h P J A B₀) :
    ‖endpointVec h P J A B₀ α β s‖ ≤ M_sup := by
  rw [endpointVec_apply]
  split_ifs
  · rw [norm_mul, RCLike.norm_conj]
    exact hsup _ _
  · simpa using hM_sup
  · simpa using hM_sup

/-- **Polarized Endpoint Power-Norm Bound (`f_D + I^q • g_D`, `q : Fin 4`)**:
for `z`-rough `α₁, α₂` with `‖α₁ m‖ * ‖β₂ s‖ ≤ M_sup` and `‖α₂ r‖ * ‖β₁ n‖ ≤ M_sup`,
the polarized combination `f_D + I^q • g_D` satisfies the exact Lemma 4.3 power bound with
supremum `2 * M_sup`:
`‖(A_D ^ R) (f_D + I^q • g_D)‖_κ² ≤ (2 * M_sup)² * Deg * T_{R, D}`. -/
theorem endpoint_polarized_pow_norm_sq_le {k z : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    {L_val A₀ Y D M N₀ C_psi M_sup : ℝ}
    (hY : 0 < Y) (hD : 0 < D) (hM : 0 < M) (hC_psi : 0 ≤ C_psi) (hM_sup : 0 ≤ M_sup)
    (hVi_nn : ∀ i, 0 ≤ V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (isGood : PhysState h P J (D * Y * M) N₀ → Prop)
    (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (hα₁_rough : ∀ m, α₁ m ≠ 0 → isRough z m)
    (hα₂_rough : ∀ r, α₂ r ≠ 0 → isRough z r)
    (hsup₁ : ∀ m s : ℕ, ‖α₁ m‖ * ‖β₂ s‖ ≤ M_sup)
    (hsup₂ : ∀ r n : ℕ, ‖α₂ r‖ * ‖β₁ n‖ ≤ M_sup)
    (R : ℕ) (q : Fin 4) :
    let A_box := D * Y * M
    let A_D := goodTransferOpD h P J A_box N₀ V_i L_val A₀ Y D η_Y ψ₁ isGood
    let Deg := 16 * (2 * ⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ + 1)
    let T_RD := ∑ v ∈ physVecsInBox h A_box N₀,
      physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A_box N₀ v))
    physWeightedNormSq (kappaJHetero J V_i)
      ((A_D ^ R) (endpointVec h P J A_box N₀ α₁ β₂ +
        Complex.I ^ (q : ℕ) • endpointVec h P J A_box N₀ α₂ β₁)) ≤
      (2 * M_sup) ^ 2 * (Deg : ℝ) * T_RD := by
  intro A_box A_D Deg T_RD
  have hA_pos : 0 < A_box := by dsimp only [A_box]; positivity
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hf_sum := endpointVec_eq_sum_basepointIndicator h P J A_box N₀ hP_prime hP_disj hP_le_z
    α₁ β₂ hα₁_rough
  have hg_sum := endpointVec_eq_sum_basepointIndicator h P J A_box N₀ hP_prime hP_disj hP_le_z
    α₂ β₁ hα₂_rough
  let c_pol : Vec2 → ℂ := fun v =>
    endpointVecScalar h P J α₁ β₂ v + Complex.I ^ (q : ℕ) * endpointVecScalar h P J α₂ β₁ v
  have hpol_eq :
      endpointVec h P J A_box N₀ α₁ β₂ + Complex.I ^ (q : ℕ) • endpointVec h P J A_box N₀ α₂ β₁ =
        ∑ v ∈ physVecsInBox h A_box N₀, c_pol v • basepointIndicator h P J A_box N₀ v := by
    rw [hf_sum, hg_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [c_pol]
    rw [smul_smul, add_smul]
  have hc_pol_le : ∀ v ∈ physVecsInBox h A_box N₀, ‖c_pol v‖ ≤ 2 * M_sup := by
    intro v _
    dsimp only [c_pol]
    calc ‖endpointVecScalar h P J α₁ β₂ v + Complex.I ^ (q : ℕ) * endpointVecScalar h P J α₂ β₁ v‖
        ≤ ‖endpointVecScalar h P J α₁ β₂ v‖ +
            ‖Complex.I ^ (q : ℕ) * endpointVecScalar h P J α₂ β₁ v‖ := norm_add_le _ _
      _ = ‖endpointVecScalar h P J α₁ β₂ v‖ + ‖endpointVecScalar h P J α₂ β₁ v‖ := by
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      _ ≤ M_sup + M_sup := add_le_add (endpointVecScalar_norm_le h P J hM_sup hsup₁ v)
          (endpointVecScalar_norm_le h P J hM_sup hsup₂ v)
      _ = 2 * M_sup := by ring
  exact weighted_endpoint_pow_norm_sq_le
    (physVecsInBox h A_box N₀) c_pol (basepointIndicator h P J A_box N₀)
    A_D R (kappaJHetero_nonneg J hVi_nn) _ hpol_eq (2 * M_sup) hc_pol_le
    (detSlopeRel h C_psi (R : ℝ) D Y)
    (fun _ _ _ _ hr => detSlopeRel_symm hr)
    (fun v hv v' hv' hinner =>
      goodTransferOpD_pow_inner_support h P J hA_pos V_i hY hD hC_psi η_Y ψ₁ hψ_supp
        isGood R hv hv' hinner)
    Deg (fun v hv => lemma43_support_degree_le hh_pos hA_pos hv)

/-- Complementary bad-state diagonal projection `1 - G` on `EuclideanSpace ℂ S`. -/
noncomputable def badDiagOp {S : Type*} [Fintype S] (isGood : S → Prop) :
    EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S :=
  realDiagOp fun s => if isGood s then 0 else 1

lemma badDiagOp_apply {S : Type*} [Fintype S] (isGood : S → Prop)
    (f : EuclideanSpace ℂ S) (s : S) :
    badDiagOp isGood f s = if isGood s then 0 else f s := by
  unfold badDiagOp
  rw [realDiagOp_apply]
  split_ifs <;> simp

lemma goodDiagOp_add_badDiagOp {S : Type*} [Fintype S] (isGood : S → Prop)
    (f : EuclideanSpace ℂ S) :
    goodDiagOp isGood f + badDiagOp isGood f = f := by
  ext s
  change goodDiagOp isGood f s + badDiagOp isGood f s = f s
  rw [goodDiagOp_apply, badDiagOp_apply]
  split_ifs <;> simp

/-- Bad-state weighted edge mass `κ * ∑_{¬ isGood s} ∑_{s'} ‖K s s'‖` (Lemma 4.10). -/
noncomputable def badEdgeMass {S : Type*} [Fintype S] (κ : ℝ) (K : S → S → ℂ)
    (isGood : S → Prop) : ℝ :=
  κ * ∑ s : S, if ¬ isGood s then ∑ s' : S, ‖K s s'‖ else 0

lemma badEdgeMass_nonneg {S : Type*} [Fintype S] {κ : ℝ} (hκ : 0 ≤ κ)
    (K : S → S → ℂ) (isGood : S → Prop) :
    0 ≤ badEdgeMass κ K isGood := by
  unfold badEdgeMass
  refine mul_nonneg hκ (Finset.sum_nonneg fun s _ => ?_)
  by_cases hs : isGood s
  · simp only [hs, not_true_eq_false, ↓reduceIte, le_rfl]
  · simp only [hs, not_false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Exact algebraic decomposition of good-state operator truncation:
`⟨f, T g⟩_κ - ⟨f, (G T G) g⟩_κ = ⟨(1 - G) f, T g⟩_κ + ⟨G f, T ((1 - G) g)⟩_κ`. -/
lemma transfer_sub_goodTransfer_eq {S : Type*} [Fintype S] (κ : ℝ)
    (T : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S)
    (isGood : S → Prop) (f g : EuclideanSpace ℂ S) :
    let G := goodDiagOp isGood
    let B := badDiagOp isGood
    physWeightedInner κ f (T g) - physWeightedInner κ f ((G ∘ₗ T ∘ₗ G) g) =
      physWeightedInner κ (B f) (T g) + physWeightedInner κ (G f) (T (B g)) := by
  intro G B
  unfold physWeightedInner
  have hG_symm : G.IsSymmetric := goodDiagOp_isSymmetric isGood
  have hGTG : inner ℂ f ((G ∘ₗ T ∘ₗ G) g) = inner ℂ (G f) (T (G g)) := by
    simp only [LinearMap.comp_apply]
    exact (hG_symm f (T (G g))).symm
  have hf_split : inner ℂ f (T g) = inner ℂ (B f) (T g) + inner ℂ (G f) (T g) := by
    conv_lhs => rw [← goodDiagOp_add_badDiagOp isGood f]
    rw [inner_add_left, add_comm]
  have hg_split : inner ℂ (G f) (T g) = inner ℂ (G f) (T (G g)) + inner ℂ (G f) (T (B g)) := by
    conv_lhs => rw [← goodDiagOp_add_badDiagOp isGood g]
    rw [map_add, inner_add_right]
  rw [hGTG, hf_split, hg_split]
  ring

/-- **Good-State Truncation Error Bound (Lemma 4.10)**:
for any Hermitian kernel `K` (`star (K s' s) = K s s'`), `κ ≥ 0`, and sup-bounded vectors
`‖f s‖ ≤ M_sup`, `‖g s‖ ≤ M_sup`, truncating `T = kernelLinearMap K` to `G ∘ₗ T ∘ₗ G` incurs error
at most `2 * M_sup ^ 2 * badEdgeMass κ K isGood`. -/
theorem transfer_sub_goodTransfer_norm_le {S : Type*} [Fintype S] {κ M_sup : ℝ}
    (hκ : 0 ≤ κ) (hM_sup : 0 ≤ M_sup)
    {K : S → S → ℂ} (hK : ∀ s s' : S, starRingEnd ℂ (K s' s) = K s s')
    (isGood : S → Prop) (f g : EuclideanSpace ℂ S)
    (hf : ∀ s, ‖f s‖ ≤ M_sup) (hg : ∀ s, ‖g s‖ ≤ M_sup) :
    let T := kernelLinearMap K
    let G := goodDiagOp isGood
    ‖physWeightedInner κ f (T g) - physWeightedInner κ f ((G ∘ₗ T ∘ₗ G) g)‖ ≤
      2 * M_sup ^ 2 * badEdgeMass κ K isGood := by
  intro T G
  let B := badDiagOp isGood
  rw [transfer_sub_goodTransfer_eq κ T isGood f g]
  have h1 : ‖physWeightedInner κ (B f) (T g)‖ ≤ M_sup ^ 2 * badEdgeMass κ K isGood := by
    rw [physWeightedInner_eq_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    unfold badEdgeMass
    have hsum_le :
        ‖∑ s : S, starRingEnd ℂ (B f s) * T g s‖ ≤
          M_sup ^ 2 * ∑ s : S, if ¬ isGood s then ∑ s' : S, ‖K s s'‖ else 0 := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
      dsimp only [B, T]
      rw [badDiagOp_apply, kernelLinearMap_apply]
      by_cases hs : isGood s
      · simp only [hs, ↓reduceIte, not_true_eq_false, map_zero, zero_mul, norm_zero, mul_zero, le_refl]
      · simp only [hs, ↓reduceIte, not_false_eq_true]
        rw [norm_mul, RCLike.norm_conj]
        have hTg : ‖∑ s' : S, K s s' * g s'‖ ≤ M_sup * ∑ s' : S, ‖K s s'‖ := by
          rw [Finset.mul_sum]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s' _ => ?_)
          rw [norm_mul, mul_comm M_sup]
          exact mul_le_mul_of_nonneg_left (hg s') (norm_nonneg _)
        calc ‖f s‖ * ‖∑ s' : S, K s s' * g s'‖
            ≤ M_sup * (M_sup * ∑ s' : S, ‖K s s'‖) :=
              mul_le_mul (hf s) hTg (norm_nonneg _) hM_sup
          _ = M_sup ^ 2 * ∑ s' : S, ‖K s s'‖ := by ring
    calc κ * ‖∑ s : S, starRingEnd ℂ (B f s) * T g s‖
        ≤ κ * (M_sup ^ 2 * ∑ s : S, if ¬ isGood s then ∑ s' : S, ‖K s s'‖ else 0) :=
          mul_le_mul_of_nonneg_left hsum_le hκ
      _ = M_sup ^ 2 * (κ * ∑ s : S, if ¬ isGood s then ∑ s' : S, ‖K s s'‖ else 0) := by ring
  have h2 : ‖physWeightedInner κ (G f) (T (B g))‖ ≤ M_sup ^ 2 * badEdgeMass κ K isGood := by
    rw [physWeightedInner_eq_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    unfold badEdgeMass
    have hrew :
        (∑ s : S, starRingEnd ℂ (G f s) * T (B g) s) =
          ∑ s' : S, B g s' * ∑ s : S, starRingEnd ℂ (G f s) * K s s' := by
      calc ∑ s : S, starRingEnd ℂ (G f s) * T (B g) s
          = ∑ s : S, ∑ s' : S, starRingEnd ℂ (G f s) * (K s s' * B g s') := by
              refine Finset.sum_congr rfl fun s _ => ?_
              dsimp only [T]; rw [kernelLinearMap_apply, Finset.mul_sum]
        _ = ∑ s' : S, ∑ s : S, B g s' * (starRingEnd ℂ (G f s) * K s s') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s' : S, B g s' * ∑ s : S, starRingEnd ℂ (G f s) * K s s' := by
              refine Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    have hsum_le :
        ‖∑ s' : S, B g s' * ∑ s : S, starRingEnd ℂ (G f s) * K s s'‖ ≤
          M_sup ^ 2 * ∑ s' : S, if ¬ isGood s' then ∑ s : S, ‖K s' s‖ else 0 := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s' _ => ?_)
      dsimp only [B, G]
      rw [badDiagOp_apply]
      by_cases hs' : isGood s'
      · simp only [hs', ↓reduceIte, not_true_eq_false, zero_mul, norm_zero, mul_zero, le_refl]
      · simp only [hs', ↓reduceIte, not_false_eq_true]
        rw [norm_mul]
        have hGf : ‖∑ s : S, starRingEnd ℂ (goodDiagOp isGood f s) * K s s'‖ ≤
            M_sup * ∑ s : S, ‖K s' s‖ := by
          rw [Finset.mul_sum]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
          rw [norm_mul, RCLike.norm_conj, goodDiagOp_apply]
          have hnormK : ‖K s s'‖ = ‖K s' s‖ := by
            rw [← hK s s', RCLike.norm_conj]
          rw [hnormK]
          have hGf_s : ‖if isGood s then f s else 0‖ ≤ M_sup := by
            split_ifs
            · exact hf s
            · simpa using hM_sup
          exact mul_le_mul_of_nonneg_right hGf_s (norm_nonneg _)
        calc ‖g s'‖ * ‖∑ s : S, starRingEnd ℂ (goodDiagOp isGood f s) * K s s'‖
            ≤ M_sup * (M_sup * ∑ s : S, ‖K s' s‖) :=
              mul_le_mul (hg s') hGf (norm_nonneg _) hM_sup
          _ = M_sup ^ 2 * ∑ s : S, ‖K s' s‖ := by ring
    calc κ * ‖∑ s' : S, B g s' * ∑ s : S, starRingEnd ℂ (G f s) * K s s'‖
        ≤ κ * (M_sup ^ 2 * ∑ s' : S, if ¬ isGood s' then ∑ s : S, ‖K s' s‖ else 0) :=
          mul_le_mul_of_nonneg_left hsum_le hκ
      _ = M_sup ^ 2 * (κ * ∑ s' : S, if ¬ isGood s' then ∑ s : S, ‖K s' s‖ else 0) := by ring
  calc ‖physWeightedInner κ (B f) (T g) + physWeightedInner κ (G f) (T (B g))‖
      ≤ ‖physWeightedInner κ (B f) (T g)‖ + ‖physWeightedInner κ (G f) (T (B g))‖ := norm_add_le _ _
    _ ≤ M_sup ^ 2 * badEdgeMass κ K isGood + M_sup ^ 2 * badEdgeMass κ K isGood := add_le_add h1 h2
    _ = 2 * M_sup ^ 2 * badEdgeMass κ K isGood := by ring

/-- Concrete specialization of `transfer_sub_goodTransfer_norm_le` to `transferOpD` and
`goodTransferOpD`. -/
theorem transferOpD_sub_goodTransferOpD_norm_le {k : ℕ} (h : ℕ) [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (hVi_nn : ∀ i, 0 ≤ V_i i)
    (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (isGood : PhysState h P J A B₀ → Prop)
    {M_sup : ℝ} (hM_sup : 0 ≤ M_sup)
    (f g : EuclideanSpace ℂ (PhysState h P J A B₀))
    (hf : ∀ s, ‖f s‖ ≤ M_sup) (hg : ∀ s, ‖g s‖ ≤ M_sup) :
    ‖physWeightedInner (kappaJHetero J V_i) f
        (transferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ g) -
      physWeightedInner (kappaJHetero J V_i) f
        (goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood g)‖ ≤
      2 * M_sup ^ 2 *
        badEdgeMass (kappaJHetero J V_i)
          (transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁) isGood :=
  transfer_sub_goodTransfer_norm_le (kappaJHetero_nonneg J hVi_nn) hM_sup
    (fun s s' => transferKernelD_conj_symm h P J A B₀ V_i L_val A₀ Y D η_Y hψ_even s s')
    isGood f g hf hg

/-- Elementary power cap: for `0 < a` and `0 ≤ e ≤ 1`, `a ^ e ≤ max a 1`. -/
private lemma transfer_rpow_le_max_one {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    a ^ e ≤ max a 1 := by
  by_cases ha1 : 1 ≤ a
  · calc a ^ e ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 he1
      _ = a := Real.rpow_one a
      _ ≤ max a 1 := le_max_left _ _
  · push Not at ha1
    calc a ^ e ≤ (1 : ℝ) ^ e := Real.rpow_le_rpow ha.le ha1.le he0
      _ = 1 := Real.one_rpow e
      _ ≤ max a 1 := le_max_right _ _

/-- Elementary asymptotic bound: for any `a : ℝ`, `ρ > 0`, `c_R > 0`,
for all sufficiently large `L ≥ 2` and all `R ≥ c_R * L ^ ρ`, `L ^ (a / (2 * R)) ≤ Real.exp 1`.
Works uniformly for positive, zero, AND negative `a : ℝ`! -/
private lemma transfer_rpow_div_le_exp_one {a ρ c_R : ℝ} (hρ : 0 < ρ) (hc_R : 0 < c_R) :
    ∃ L₁ : ℝ, 2 ≤ L₁ ∧ ∀ L R : ℝ, L₁ ≤ L → c_R * L ^ ρ ≤ R → L ^ (a / (2 * R)) ≤ Real.exp 1 := by
  set η : ℝ := ρ / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let L₁ : ℝ := max 2 ((|a| / (2 * c_R * η) + 1) ^ (1 / η))
  refine ⟨L₁, le_max_left _ _, fun L R hL hR => ?_⟩
  have hL_ge2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos hc_R (Real.rpow_pos_of_pos hL_pos ρ)) hR
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
  have hlogL_le : Real.log L ≤ L ^ η / η := transfer_log_le_rpow_div hη_pos hL_ge1
  have hL_pow_ge : |a| / (2 * c_R * η) + 1 ≤ L ^ η := by
    have hbase_nn : 0 ≤ |a| / (2 * c_R * η) + 1 := by positivity
    calc |a| / (2 * c_R * η) + 1
        = ((|a| / (2 * c_R * η) + 1) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hη_pos.ne', Real.rpow_one]
      _ ≤ L ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
            (le_trans (le_max_right _ _) hL) hη_pos.le
  have hnum_le : a / (2 * R) * Real.log L ≤ 1 := by
    have h1 : a / (2 * R) * Real.log L ≤ |a| / (2 * R) * Real.log L :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_abs_self a) (by positivity)) hlogL_nn
    have h2 : |a| / (2 * R) ≤ |a| / (2 * (c_R * L ^ ρ)) :=
      div_le_div_of_nonneg_left (abs_nonneg a) (by positivity) (by linarith)
    have h3 : |a| / (2 * (c_R * L ^ ρ)) * Real.log L ≤
        |a| / (2 * (c_R * L ^ ρ)) * (L ^ η / η) :=
      mul_le_mul_of_nonneg_left hlogL_le (by positivity)
    have hLρ_eq : L ^ ρ = L ^ η * L ^ η := by
      rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [η]; ring
    have h4 : |a| / (2 * (c_R * L ^ ρ)) * (L ^ η / η) = (|a| / (2 * c_R * η)) / L ^ η := by
      rw [hLρ_eq]
      have hLη_ne : L ^ η ≠ 0 := (Real.rpow_pos_of_pos hL_pos η).ne'
      field_simp [hc_R.ne', hη_pos.ne', hLη_ne]
    have h5 : (|a| / (2 * c_R * η)) / L ^ η ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hL_pos η)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right h2 hlogL_nn]
  rw [Real.rpow_def_of_pos hL_pos]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Elementary subexponential-over-`R` bound: for `C_DY ≥ 0`, `γ_DY < ρ`, `c_R > 0`,
for all sufficiently large `L ≥ 2` and all `R ≥ c_R * L ^ ρ`, `exp (C_DY * L ^ γ_DY / (2 * R)) ≤ exp 1`. -/
private lemma transfer_exp_subexp_div_le_exp_one {C_DY γ_DY ρ c_R : ℝ}
    (hC_DY : 0 ≤ C_DY) (hγρ : γ_DY < ρ) (hc_R : 0 < c_R) :
    ∃ L₁ : ℝ, 2 ≤ L₁ ∧ ∀ L R : ℝ, L₁ ≤ L → c_R * L ^ ρ ≤ R →
      Real.exp (C_DY * L ^ γ_DY / (2 * R)) ≤ Real.exp 1 := by
  have hdiff : 0 < ρ - γ_DY := by linarith
  let L₁ : ℝ := max 2 ((C_DY / (2 * c_R) + 1) ^ (1 / (ρ - γ_DY)))
  refine ⟨L₁, le_max_left _ _, fun L R hL hR => ?_⟩
  have hL_ge2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL_pow_ge : C_DY / (2 * c_R) + 1 ≤ L ^ (ρ - γ_DY) := by
    have hbase_nn : 0 ≤ C_DY / (2 * c_R) + 1 := by positivity
    calc C_DY / (2 * c_R) + 1
        = ((C_DY / (2 * c_R) + 1) ^ (1 / (ρ - γ_DY))) ^ (ρ - γ_DY) := by
            rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hdiff.ne', Real.rpow_one]
      _ ≤ L ^ (ρ - γ_DY) := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
            (le_trans (le_max_right _ _) hL) hdiff.le
  refine Real.exp_le_exp.mpr ?_
  calc C_DY * L ^ γ_DY / (2 * R)
      ≤ C_DY * L ^ γ_DY / (2 * (c_R * L ^ ρ)) :=
        div_le_div_of_nonneg_left (mul_nonneg hC_DY (Real.rpow_nonneg hL_pos.le _))
          (by positivity) (by linarith)
    _ = (C_DY / (2 * c_R)) / L ^ (ρ - γ_DY) := by
        rw [Real.rpow_sub hL_pos]
        have h1 : L ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hL_pos ρ).ne'
        have h2 : L ^ γ_DY ≠ 0 := (Real.rpow_pos_of_pos hL_pos γ_DY).ne'
        field_simp [hc_R.ne', h1, h2]
    _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hL_pos _)).mpr (by linarith)

/-- Stretched exponential beats any polynomial power: for `C_coef ≥ 0`, `p_exp : ℝ`, `c_dec > 0`,
`α_dec > 0`, and ANY `target : ℝ`, for all sufficiently large `L ≥ 2`,
`C_coef * L ^ p_exp * exp (-c_dec * L ^ α_dec) ≤ L ^ target`. -/
private lemma transfer_poly_mul_exp_neg_le_rpow {C_coef p_exp c_dec α_dec target : ℝ}
    (hC : 0 ≤ C_coef) (hc : 0 < c_dec) (hα : 0 < α_dec) :
    ∃ L₁ : ℝ, 2 ≤ L₁ ∧ ∀ L : ℝ, L₁ ≤ L →
      C_coef * L ^ p_exp * Real.exp (-c_dec * L ^ α_dec) ≤ L ^ target := by
  by_cases hC0 : C_coef = 0
  · refine ⟨2, le_rfl, fun L hL => ?_⟩
    rw [hC0, zero_mul, zero_mul]
    exact Real.rpow_nonneg (by linarith) target
  · have hC_pos : 0 < C_coef := lt_of_le_of_ne hC (Ne.symm hC0)
    set η : ℝ := α_dec / 2
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    let L_a : ℝ := (2 * max (Real.log C_coef) 0 / c_dec + 1) ^ (1 / α_dec)
    let L_b : ℝ := (2 * |p_exp - target| / (c_dec * η) + 1) ^ (1 / η)
    let L₁ : ℝ := max 2 (max L_a L_b)
    refine ⟨L₁, le_max_left _ _, fun L hL => ?_⟩
    have hL_ge2 : 2 ≤ L := le_trans (le_max_left _ _) hL
    have hL_ge1 : 1 ≤ L := by linarith
    have hL_pos : 0 < L := by linarith
    have hL_ge_a : L_a ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
    have hL_ge_b : L_b ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
    have ht1 : Real.log C_coef ≤ (c_dec / 2) * L ^ α_dec := by
      have hbase_nn : 0 ≤ 2 * max (Real.log C_coef) 0 / c_dec + 1 := by positivity
      have hpow : 2 * max (Real.log C_coef) 0 / c_dec + 1 ≤ L ^ α_dec := by
        calc 2 * max (Real.log C_coef) 0 / c_dec + 1
            = ((2 * max (Real.log C_coef) 0 / c_dec + 1) ^ (1 / α_dec)) ^ α_dec := by
                rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
          _ ≤ L ^ α_dec := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hL_ge_a hα.le
      have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * max (Real.log C_coef) 0 / c_dec ≤ L ^ α_dec)
        (by positivity : (0 : ℝ) ≤ c_dec / 2)
      have hsimp : (c_dec / 2) * (2 * max (Real.log C_coef) 0 / c_dec) = max (Real.log C_coef) 0 := by
        field_simp [hc.ne']
      exact le_trans (le_max_left (Real.log C_coef) 0) (by linarith)
    have ht2 : (p_exp - target) * Real.log L ≤ (c_dec / 2) * L ^ α_dec := by
      have hbase_nn : 0 ≤ 2 * |p_exp - target| / (c_dec * η) + 1 := by positivity
      have hpow : 2 * |p_exp - target| / (c_dec * η) + 1 ≤ L ^ η := by
        calc 2 * |p_exp - target| / (c_dec * η) + 1
            = ((2 * |p_exp - target| / (c_dec * η) + 1) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hη_pos.ne', Real.rpow_one]
          _ ≤ L ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hL_ge_b hη_pos.le
      have hcoef : |p_exp - target| / η ≤ (c_dec / 2) * L ^ η := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 * |p_exp - target| / (c_dec * η) ≤ L ^ η)
          (by positivity : (0 : ℝ) ≤ c_dec / 2)
        have hsimp : (c_dec / 2) * (2 * |p_exp - target| / (c_dec * η)) = |p_exp - target| / η := by
          field_simp [hc.ne', hη_pos.ne']
        linarith
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have hlogL_le : Real.log L ≤ L ^ η / η := transfer_log_le_rpow_div hη_pos hL_ge1
      have hLα : L ^ η * L ^ η = L ^ α_dec := by
        rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [η]; ring
      calc (p_exp - target) * Real.log L
          ≤ |p_exp - target| * Real.log L :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hlogL_nn
        _ ≤ |p_exp - target| * (L ^ η / η) := mul_le_mul_of_nonneg_left hlogL_le (abs_nonneg _)
        _ = (|p_exp - target| / η) * L ^ η := by ring
        _ ≤ ((c_dec / 2) * L ^ η) * L ^ η :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL_pos.le _)
        _ = (c_dec / 2) * L ^ α_dec := by rw [mul_assoc, hLα]
    have hLHS :
        C_coef * L ^ p_exp * Real.exp (-c_dec * L ^ α_dec) =
          Real.exp (Real.log C_coef + p_exp * Real.log L - c_dec * L ^ α_dec) := by
      conv_lhs =>
        rw [← Real.exp_log hC_pos, Real.rpow_def_of_pos hL_pos p_exp, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hLHS]
    conv_rhs => rw [Real.rpow_def_of_pos hL_pos]
    exact Real.exp_le_exp.mpr (by linarith [ht1, ht2])

/-- Helper isolating Piece 3 (per-scale spectral Hölder + dyadic collapse) of
`minor_arc_collapse_from_moment` to keep elaboration fast and modular. -/
private lemma minor_arc_collapse_spectral_piece
    {k z h : ℕ} [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    {L_val A₀ Y M N₀ L M_sup C_psi C₀ C_M C_T C_R C_DY C_J θ₀ E₀ ρ γ_DY c_M c_J : ℝ}
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
    (J_scales : Finset ℤ)
    (isGood : (j : ℤ) → PhysState h P J ((2 : ℝ) ^ j * Y * M) N₀ → Prop)
    {R : ℕ}
    (hR : 1 ≤ R) (hR_hi : (R : ℝ) ≤ C_R * L ^ ρ)
    (hY : 0 < Y) (hM_pos : 0 < M) (hN₀ : 0 < N₀) (hL_ge1 : 1 ≤ L)
    (hC_psi : 0 ≤ C_psi) (hC₀ : 0 < C₀) (hC_M : 0 < C_M) (hC_T : 0 < C_T)
    (hC_R : 0 < C_R) (hC_DY : 0 ≤ C_DY) (hC_J : 0 < C_J) (hρ : 0 < ρ)
    (hM_sup : 0 ≤ M_sup) (hM_sup_le : M_sup ≤ C_M * L ^ c_M)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hVi_pos : ∀ i, 0 < ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_le_z : ∀ i, ∀ p ∈ P i, p ≤ z)
    (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (hIM : ∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ isRough z m)
    (hα₁_supp : ∀ m, α₁ m ≠ 0 → m ∈ I_M) (hα₂_supp : ∀ r, α₂ r ≠ 0 → r ∈ I_M)
    (hβ₁_supp : ∀ n, β₁ n ≠ 0 → n ∈ I_N₀) (hβ₂_supp : ∀ s, β₂ s ≠ 0 → s ∈ I_N₀)
    (hJcard_le : (J_scales.card : ℝ) ≤ C_J * L ^ c_J)
    (hDY_le : ∀ j ∈ J_scales, (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ γ_DY))
    (hE₁_le : bilinearEnergy M N₀ I_M I_N₀ α₁ β₂ ≤ C₀ * L ^ θ₀)
    (hE₂_le : bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ ≤ C₀ * L ^ θ₀)
    (hsup₁ : ∀ m s : ℕ, ‖α₁ m‖ * ‖β₂ s‖ ≤ M_sup)
    (hsup₂ : ∀ r n : ℕ, ‖α₂ r‖ * ‖β₁ n‖ ≤ M_sup)
    (hT_bd : ∀ j ∈ J_scales,
      let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
      let D : ℝ := (2 : ℝ) ^ j
      let A_D := goodTransferOpD h P J (D * Y * M) N₀ V_i L_val A₀ Y D η_Y ψ₁ (isGood j)
      (∑ v ∈ physVecsInBox h (D * Y * M) N₀,
        physWeightedNormSq (kappaJHetero J V_i)
          ((A_D ^ R) (basepointIndicator h P J (D * Y * M) N₀ v))) / (D * Y * (M * N₀)) ≤
        C_T * L ^ (-(2 * (R : ℝ) * E₀)))
    (hθ_le : L ^ (-θ₀ / (2 * (R : ℝ))) ≤ Real.exp 1)
    (hcJ_le : L ^ (c_J / (2 * (R : ℝ))) ≤ Real.exp 1)
    (hdeg_le : L ^ ((2 * c_M + ρ) / (2 * (R : ℝ))) ≤ Real.exp 1)
    (hDY_exp_le : Real.exp (C_DY * L ^ γ_DY / (2 * (R : ℝ))) ≤ Real.exp 1) :
    let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    let C_fac : ℝ := 4 * C_M ^ 2 * (32768 * C_psi * C_R + 16) * C_T
    let C_spec : ℝ := 384 * max C_J 1 * max C₀ 1 * max C_fac 1 * Real.exp 4
    ‖∑ j ∈ J_scales,
      (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
        physWeightedInner (kappaJHetero J V_i)
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
          (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
            (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))‖ ≤
      C_spec * (M * N₀) * Y * L ^ (θ₀ - E₀) := by
  intro V_i C_fac C_spec
  set X : ℝ := M * N₀
  have hX_pos : 0 < X := mul_pos hM_pos hN₀
  have hL_pos : 0 < L := by linarith
  have hVi_nn : ∀ i, 0 ≤ V_i i := fun i => (hVi_pos i).le
  have hκ_pos : 0 < kappaJHetero J V_i := by
    unfold kappaJHetero
    exact Finset.prod_pos fun i _ => div_pos (by exact_mod_cast Nat.factorial_pos _)
      (pow_pos (hVi_pos i) _)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h2R_ge2 : (2 : ℝ) ≤ 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have hexp_inv_pos : 0 < 1 / (2 * (R : ℝ)) := by positivity
  have hexp_inv_le1 : 1 / (2 * (R : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hexp_c_nn : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by linarith
  have hexp_c_le1 : 1 - 1 / (2 * (R : ℝ)) ≤ 1 := by linarith
  have hC_fac_pos : 0 < C_fac := by dsimp only [C_fac]; positivity
  let B : ℤ → ℝ := fun j =>
    (1 / (2 : ℝ) ^ j) *
      ‖physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))‖
  let ϖ : ℤ → ℝ := fun j => tildeVarpiHetero P J V_i Y ((2 : ℝ) ^ j)
  let E_max : ℝ := max (bilinearEnergy M N₀ I_M I_N₀ α₁ β₂) (bilinearEnergy M N₀ I_M I_N₀ α₂ β₁)
  have hE_nn : 0 ≤ E_max :=
    le_trans (bilinearEnergy_nonneg hM_pos.le hN₀.le I_M I_N₀ α₁ β₂) (le_max_left _ _)
  have hE_le : E_max ≤ C₀ * L ^ θ₀ := max_le hE₁_le hE₂_le
  let F_fac : ℝ :=
    (C_fac * L ^ (2 * c_M + ρ) * Real.exp (C_DY * L ^ γ_DY) * L ^ (-(2 * (R : ℝ) * E₀))) ^
      (1 / (2 * (R : ℝ)))
  have hF_nn : 0 ≤ F_fac := Real.rpow_nonneg (by positivity) _
  let S_A : ℂ := ∑ j ∈ J_scales,
    (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
      physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))
  change ‖S_A‖ ≤ C_spec * (M * N₀) * Y * L ^ (θ₀ - E₀)
  have hSA_le : ‖S_A‖ ≤ ∑ j ∈ J_scales, B j := by
    dsimp only [S_A, B]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    have hD_pos : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 : ℝ) ^ j)]
  have h2M_sq : (2 * M_sup) ^ 2 ≤ 4 * C_M ^ 2 * L ^ (2 * c_M) := by
    calc (2 * M_sup) ^ 2
        ≤ (2 * (C_M * L ^ c_M)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * C_M ^ 2 * (L ^ c_M * L ^ c_M) := by ring
      _ = 4 * C_M ^ 2 * L ^ (2 * c_M) := by rw [← Real.rpow_add hL_pos]; ring_nf
  have hB_bound : ∀ j ∈ J_scales,
      B j ≤ 64 * X * Y * (ϖ j) ^ (1 - 1 / (2 * (R : ℝ))) *
        E_max ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := by
    intro j hj
    set D : ℝ := (2 : ℝ) ^ j
    have hD_pos : 0 < D := zpow_pos (by norm_num) j
    set A_box : ℝ := D * Y * M
    set A_D := goodTransferOpD h P J A_box N₀ V_i L_val A₀ Y D η_Y ψ₁ (isGood j)
    set Deg : ℕ := 16 * (2 * ⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ + 1)
    set T_RD : ℝ := ∑ v ∈ physVecsInBox h A_box N₀,
      physWeightedNormSq (kappaJHetero J V_i) ((A_D ^ R) (basepointIndicator h P J A_box N₀ v))
    have hT_nn : 0 ≤ T_RD := Finset.sum_nonneg fun _ _ => physWeightedNormSq_nonneg hκ_pos.le _
    have hϖ_nn : 0 ≤ ϖ j := tildeVarpiHetero_nonneg P J hVi_nn Y D
    have hL2_f : physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J A_box N₀ α₁ β₂) ≤
        16 * D * Y * X * E_max * ϖ j := by
      have h1 := endpoint_L2_norm_sq_le h P J V_i hD_pos hY hM_pos hN₀ hVi_nn
        hP_prime I_M I_N₀ α₁ β₂ (fun m hm => ⟨(hIM m hm).1, (hIM m hm).2.1⟩) hα₁_supp hβ₂_supp
      calc physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J A_box N₀ α₁ β₂)
          ≤ 16 * D * Y * M * N₀ * bilinearEnergy M N₀ I_M I_N₀ α₁ β₂ * ϖ j := h1
        _ = 16 * D * Y * X * bilinearEnergy M N₀ I_M I_N₀ α₁ β₂ * ϖ j := by dsimp only [X]; ring
        _ ≤ 16 * D * Y * X * E_max * ϖ j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hϖ_nn
    have hL2_g : physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J A_box N₀ α₂ β₁) ≤
        16 * D * Y * X * E_max * ϖ j := by
      have h1 := endpoint_L2_norm_sq_le h P J V_i hD_pos hY hM_pos hN₀ hVi_nn
        hP_prime I_M I_N₀ α₂ β₁ (fun r hr => ⟨(hIM r hr).1, (hIM r hr).2.1⟩) hα₂_supp hβ₁_supp
      calc physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J A_box N₀ α₂ β₁)
          ≤ 16 * D * Y * M * N₀ * bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ * ϖ j := h1
        _ = 16 * D * Y * X * bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ * ϖ j := by dsimp only [X]; ring
        _ ≤ 16 * D * Y * X * E_max * ϖ j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hϖ_nn
    have hAR_pol : ∀ q : Fin 4,
        physWeightedNormSq (kappaJHetero J V_i)
          ((A_D ^ R) (endpointVec h P J A_box N₀ α₁ β₂ +
            Complex.I ^ (q : ℕ) • endpointVec h P J A_box N₀ α₂ β₁)) ≤
          (2 * M_sup) ^ 2 * (Deg : ℝ) * T_RD := fun q =>
      endpoint_polarized_pow_norm_sq_le h P J V_i hY hD_pos hM_pos hC_psi hM_sup hVi_nn
        hP_prime hP_disj hP_le_z η_Y ψ₁ hψ_supp (isGood j)
        α₁ α₂ β₁ β₂ (fun m hm => (hIM m (hα₁_supp m hm)).2.2)
        (fun r hr => (hIM r (hα₂_supp r hr)).2.2) hsup₁ hsup₂ R q
    have hspec := per_dyadic_scale_spectral_bound
      (goodTransferOpD_isSymmetric h P J A_box N₀ V_i L_val A₀ Y D η_Y hψ_even (isGood j))
      (endpointVec h P J A_box N₀ α₁ β₂) (endpointVec h P J A_box N₀ α₂ β₁)
      hR hκ_pos hD_pos hY hX_pos hE_nn hϖ_nn (Nat.cast_nonneg Deg) hT_nn hL2_f hL2_g hAR_pol
    have hDeg_le : (Deg : ℝ) ≤ (32768 * C_psi * C_R + 16) * L ^ ρ * Real.exp (C_DY * L ^ γ_DY) := by
      have hfl : (⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ : ℝ) ≤ 1024 * C_psi * (R : ℝ) * D * Y :=
        Nat.floor_le (by positivity)
      have hDYj : D * Y ≤ Real.exp (C_DY * L ^ γ_DY) := hDY_le j hj
      have hLρ_ge1 : 1 ≤ L ^ ρ := Real.one_le_rpow hL_ge1 hρ.le
      have hexp_ge1 : 1 ≤ Real.exp (C_DY * L ^ γ_DY) :=
        Real.one_le_exp (mul_nonneg hC_DY (Real.rpow_nonneg hL_pos.le _))
      have hRDY : (R : ℝ) * (D * Y) ≤ C_R * L ^ ρ * Real.exp (C_DY * L ^ γ_DY) :=
        mul_le_mul hR_hi hDYj (by positivity) (by positivity)
      have hcast : (Deg : ℝ) = 32 * (⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ : ℝ) + 16 := by
        dsimp only [Deg]; push_cast; ring
      rw [hcast]
      have h1 : 32 * (⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ : ℝ) ≤
          32768 * C_psi * ((R : ℝ) * (D * Y)) := by linarith
      have h2 : 32768 * C_psi * ((R : ℝ) * (D * Y)) ≤
          32768 * C_psi * (C_R * L ^ ρ * Real.exp (C_DY * L ^ γ_DY)) :=
        mul_le_mul_of_nonneg_left hRDY (by positivity)
      have h3 : (16 : ℝ) ≤ 16 * (L ^ ρ * Real.exp (C_DY * L ^ γ_DY)) := by
        have hprod1 : (1 : ℝ) ≤ L ^ ρ * Real.exp (C_DY * L ^ γ_DY) :=
          one_le_mul_of_one_le_of_one_le hLρ_ge1 hexp_ge1
        linarith
      linarith
    have hF_le :
        ((2 * M_sup) ^ 2 * (Deg : ℝ) * (T_RD / (D * Y * X))) ^ (1 / (2 * (R : ℝ))) ≤ F_fac := by
      refine Real.rpow_le_rpow (by positivity) ?_ hexp_inv_pos.le
      have h1 := mul_le_mul h2M_sq hDeg_le (Nat.cast_nonneg Deg) (by positivity)
      have h2 := mul_le_mul h1 (hT_bd j hj) (div_nonneg hT_nn (by positivity)) (by positivity)
      calc (2 * M_sup) ^ 2 * (Deg : ℝ) * (T_RD / (D * Y * X))
          ≤ (4 * C_M ^ 2 * L ^ (2 * c_M)) *
              ((32768 * C_psi * C_R + 16) * L ^ ρ * Real.exp (C_DY * L ^ γ_DY)) *
              (C_T * L ^ (-(2 * (R : ℝ) * E₀))) := h2
        _ = C_fac * (L ^ (2 * c_M) * L ^ ρ) * Real.exp (C_DY * L ^ γ_DY) *
              L ^ (-(2 * (R : ℝ) * E₀)) := by dsimp only [C_fac]; ring
        _ = C_fac * L ^ (2 * c_M + ρ) * Real.exp (C_DY * L ^ γ_DY) *
              L ^ (-(2 * (R : ℝ) * E₀)) := by rw [← Real.rpow_add hL_pos]
    have hpref_nn : 0 ≤ 64 * X * Y * (ϖ j) ^ (1 - 1 / (2 * (R : ℝ))) *
        E_max ^ (1 - 1 / (2 * (R : ℝ))) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hϖ_nn _)) (Real.rpow_nonneg hE_nn _)
    exact le_trans hspec (mul_le_mul_of_nonneg_left hF_le hpref_nn)
  have hϖ_sum : ∑ j ∈ J_scales, ϖ j ≤ 6 := sum_tildeVarpiHetero_le_six k J P J_scales hY hVi_pos
  have hcoll := dyadic_holder_collapse_of_theta0 J_scales B ϖ (C_main := 64) hR
    (by norm_num) hX_pos.le hY.le hF_nn hC₀ hL_pos hE_nn hE_le
    (fun j _ => tildeVarpiHetero_nonneg P J hVi_nn Y ((2 : ℝ) ^ j)) hϖ_sum hB_bound
  have hCard_rpow : (J_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ max C_J 1 * Real.exp 1 := by
    calc (J_scales.card : ℝ) ^ (1 / (2 * (R : ℝ)))
        ≤ (C_J * L ^ c_J) ^ (1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hJcard_le hexp_inv_pos.le
      _ = C_J ^ (1 / (2 * (R : ℝ))) * (L ^ c_J) ^ (1 / (2 * (R : ℝ))) :=
          Real.mul_rpow hC_J.le (Real.rpow_nonneg hL_pos.le _)
      _ = C_J ^ (1 / (2 * (R : ℝ))) * L ^ (c_J / (2 * (R : ℝ))) := by
          rw [← Real.rpow_mul hL_pos.le]; congr 2; ring
      _ ≤ max C_J 1 * Real.exp 1 :=
          mul_le_mul (transfer_rpow_le_max_one hC_J hexp_inv_pos.le hexp_inv_le1)
            hcJ_le (Real.rpow_nonneg hL_pos.le _) (le_trans zero_le_one (le_max_right _ _))
  have hE_rpow : (C₀ * L ^ θ₀) ^ (1 - 1 / (2 * (R : ℝ))) ≤ max C₀ 1 * Real.exp 1 * L ^ θ₀ := by
    rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hL_pos.le _),
      ← Real.rpow_mul hL_pos.le,
      show θ₀ * (1 - 1 / (2 * (R : ℝ))) = θ₀ + (-θ₀) / (2 * (R : ℝ)) by ring,
      Real.rpow_add hL_pos]
    have h1 := transfer_rpow_le_max_one hC₀ hexp_c_nn hexp_c_le1
    calc C₀ ^ (1 - 1 / (2 * (R : ℝ))) * (L ^ θ₀ * L ^ (-θ₀ / (2 * (R : ℝ))))
        = (C₀ ^ (1 - 1 / (2 * (R : ℝ))) * L ^ (-θ₀ / (2 * (R : ℝ)))) * L ^ θ₀ := by ring
      _ ≤ (max C₀ 1 * Real.exp 1) * L ^ θ₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hθ_le (Real.rpow_nonneg hL_pos.le _) (le_trans zero_le_one (le_max_right _ _)))
            (Real.rpow_nonneg hL_pos.le _)
  have hF_bound : F_fac ≤ max C_fac 1 * Real.exp 2 * L ^ (-E₀) := by
    dsimp only [F_fac]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_pos.le _),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow hC_fac_pos.le (Real.rpow_nonneg hL_pos.le _),
      ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hL_pos.le]
    have hE0_simp : -(2 * (R : ℝ) * E₀) * (1 / (2 * (R : ℝ))) = -E₀ := by
      field_simp [hR_pos.ne']
    have hdeg_simp : (2 * c_M + ρ) * (1 / (2 * (R : ℝ))) = (2 * c_M + ρ) / (2 * (R : ℝ)) := by ring
    have hDY_rew : (Real.exp (C_DY * L ^ γ_DY)) ^ (1 / (2 * (R : ℝ))) =
        Real.exp (C_DY * L ^ γ_DY / (2 * (R : ℝ))) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
    rw [hE0_simp, hdeg_simp, hDY_rew]
    have h1 := transfer_rpow_le_max_one hC_fac_pos hexp_inv_pos.le hexp_inv_le1
    have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc C_fac ^ (1 / (2 * (R : ℝ))) * L ^ ((2 * c_M + ρ) / (2 * (R : ℝ))) *
            Real.exp (C_DY * L ^ γ_DY / (2 * (R : ℝ))) * L ^ (-E₀)
        ≤ (max C_fac 1 * Real.exp 1 * Real.exp 1) * L ^ (-E₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
          have h12 := mul_le_mul h1 hdeg_le (Real.rpow_nonneg hL_pos.le _)
            (le_trans zero_le_one (le_max_right _ _))
          exact mul_le_mul h12 hDY_exp_le (Real.exp_pos _).le (by positivity)
      _ = max C_fac 1 * Real.exp 2 * L ^ (-E₀) := by rw [mul_assoc (max C_fac 1), hexp2]
  have hexp4 : Real.exp 1 * Real.exp 1 * Real.exp 2 = Real.exp 4 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  calc ‖S_A‖
      ≤ ∑ j ∈ J_scales, B j := hSA_le
    _ ≤ 6 * 64 * X * Y * (J_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
          (C₀ * L ^ θ₀) ^ (1 - 1 / (2 * (R : ℝ))) * F_fac := hcoll
    _ ≤ 6 * 64 * X * Y * (max C_J 1 * Real.exp 1) * (max C₀ 1 * Real.exp 1 * L ^ θ₀) *
          (max C_fac 1 * Real.exp 2 * L ^ (-E₀)) := by
        have h12 : (J_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) *
            (C₀ * L ^ θ₀) ^ (1 - 1 / (2 * (R : ℝ))) ≤
            (max C_J 1 * Real.exp 1) * (max C₀ 1 * Real.exp 1 * L ^ θ₀) :=
          mul_le_mul hCard_rpow hE_rpow (Real.rpow_nonneg (by positivity) _) (by positivity)
        have h123 := mul_le_mul h12 hF_bound hF_nn (by positivity)
        have hmul := mul_le_mul_of_nonneg_left h123 (by positivity : 0 ≤ 6 * 64 * X * Y)
        linarith
    _ = 384 * max C_J 1 * max C₀ 1 * max C_fac 1 * (Real.exp 1 * Real.exp 1 * Real.exp 2) *
          X * Y * (L ^ θ₀ * L ^ (-E₀)) := by ring
    _ = C_spec * (M * N₀) * Y * L ^ (θ₀ - E₀) := by
        rw [hexp4, ← Real.rpow_add hL_pos, sub_eq_add_neg]

/-- **Section 5 Bridge Theorem (`minor_arc_collapse_from_moment`)**:
combines Lemma 4.6 (`lemma46_transfer_identity`), good-state truncation (`transferOpD_sub_goodTransferOpD_norm_le`),
the `L²` bound (`endpoint_L2_norm_sq_le`), the polarized `2R`-step power bound (`endpoint_polarized_pow_norm_sq_le`),
per-dyadic-scale spectral Hölder (`per_dyadic_scale_spectral_bound`), `Interpolation.sum_tildeVarpiHetero_le_six`,
and `Interpolation.dyadic_holder_collapse_of_theta0`:

For ANY abstract real energy exponent `θ₀ : ℝ` (`0 ≤ E_αβ ≤ C₀ * L^θ₀`, allowing `E_αβ = 0`),
heterogeneous shims `J : Fin k → ℕ`, general shift `h : ℕ`, uniform `2R`-step basepoint moment
trace bound `T_{R, D} / (D * Y * X) ≤ C_T * L ^ (-2 * R * E₀)`, and good-state bad-edge budget
`≤ X * Y * L^p_bad * (C_bad * exp(-c_bad * L^α_bad) + C_one * L^(-E_one))`,
there exist `L₀ ≥ 2` and `C_out > 0` (independent of `L, R, h, z, P, J, α, β`) such that
for all `L ≥ L₀`,
`‖Q_Y_min_restricted‖ ≤ C_out * (M * N₀) * Y * L ^ (θ₀ - E₀)`. -/
theorem minor_arc_collapse_from_moment
    (k : ℕ) (hk : 1 ≤ k)
    {V_min C_psi C_pf C₀ C_M C_T c_R C_R C_DY C_J C_Jpad C_Q C_bad c_bad C_one c_lam : ℝ}
    {θ₀ E₀ ρ γ_DY c_M c_J p_pad p_Q p_bad α_pad α_bad E_one : ℝ}
    (hV_min : 0 < V_min) (hC_psi : 0 ≤ C_psi) (hC₀ : 0 < C₀) (hC_M : 0 < C_M)
    (hC_T : 0 < C_T) (hc_R : 0 < c_R) (hC_R : 0 < C_R) (hC_DY : 0 ≤ C_DY)
    (hC_J : 0 < C_J) (hC_Jpad : 0 ≤ C_Jpad) (hC_Q : 0 ≤ C_Q)
    (hC_bad : 0 ≤ C_bad) (hc_bad : 0 < c_bad) (hC_one : 0 ≤ C_one) (hc_lam : 0 < c_lam)
    (hρ : 0 < ρ) (hγρ : γ_DY < ρ)
    (hα_pad : 0 < α_pad) (hα_bad : 0 < α_bad)
    (hE_one : p_bad + 2 * c_M + c_J - E_one ≤ θ₀ - E₀) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∃ C_out : ℝ, 0 < C_out ∧
      ∀ {z h : ℕ} [NeZero h]
        (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
        {L_val A₀ Y M N₀ lam₁ L M_sup : ℝ}
        (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
        (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
        (J_scales : Finset ℤ)
        (isGood : (j : ℤ) → PhysState h P J ((2 : ℝ) ^ j * Y * M) N₀ → Prop)
        (R : ℕ),
        let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        L₀ ≤ L →
        1 ≤ R → c_R * L ^ ρ ≤ (R : ℝ) → (R : ℝ) ≤ C_R * L ^ ρ →
        0 < Y → 1 ≤ M → 0 < N₀ → C_psi * Y ≤ (z : ℝ) →
        0 ≤ M_sup → M_sup ≤ C_M * L ^ c_M →
        (∀ i, ∀ p ∈ P i, p.Prime ∧ Real.exp lam₁ < (p : ℝ)) →
        (∀ i, V_min ≤ V_i i) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        (∀ i, ∀ p ∈ P i, Nat.Coprime p h) →
        (∀ i, ∀ p ∈ P i, p ≤ z) →
        (∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
        (∀ x, ψ₁ (-x) = ψ₁ x) →
        (∀ x, C_psi < |x| → ψ₁ x = 0) →
        (∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ isRough z m ∧ Nat.Coprime m h) →
        (∀ n ∈ I_N₀, N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₀ ∧ Nat.Coprime n h) →
        (∀ m, α₁ m ≠ 0 → m ∈ I_M) → (∀ r, α₂ r ≠ 0 → r ∈ I_M) →
        (∀ n, β₁ n ≠ 0 → n ∈ I_N₀) → (∀ s, β₂ s ≠ 0 → s ∈ I_N₀) →
        (∀ a_vec ∈ Fintype.piFinset P, ∀ b_vec ∈ Fintype.piFinset P,
          ∀ n ∈ I_N₀, ∀ s ∈ I_N₀,
            ((((∏ i, a_vec i) * (∏ i, b_vec i) * n * s).primeFactors.card : ℕ) : ℝ) ≤ C_pf * L) →
        (∀ d_t ∈ padTuples P J, ∃ j ∈ J_scales,
          (2 : ℝ) ^ j ≤ (tupleProd d_t : ℝ) ∧ (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ j) →
        c_lam * L ^ α_pad ≤ lam₁ →
        (∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ))) ≤
          C_Jpad * L ^ p_pad →
        Q_Y_min_abs h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ ≤
          C_Q * (M * N₀) * Y * L ^ p_Q →
        (J_scales.card : ℝ) ≤ C_J * L ^ c_J →
        (∀ j ∈ J_scales, (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ γ_DY)) →
        bilinearEnergy M N₀ I_M I_N₀ α₁ β₂ ≤ C₀ * L ^ θ₀ →
        bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ ≤ C₀ * L ^ θ₀ →
        (∀ m s : ℕ, ‖α₁ m‖ * ‖β₂ s‖ ≤ M_sup) →
        (∀ r n : ℕ, ‖α₂ r‖ * ‖β₁ n‖ ≤ M_sup) →
        (∀ j ∈ J_scales,
          let D : ℝ := (2 : ℝ) ^ j
          let A_D := goodTransferOpD h P J (D * Y * M) N₀ V_i L_val A₀ Y D η_Y ψ₁ (isGood j)
          (∑ v ∈ physVecsInBox h (D * Y * M) N₀,
            physWeightedNormSq (kappaJHetero J V_i)
              ((A_D ^ R) (basepointIndicator h P J (D * Y * M) N₀ v))) / (D * Y * (M * N₀)) ≤
            C_T * L ^ (-(2 * (R : ℝ) * E₀))) →
        (∀ j ∈ J_scales,
          let D : ℝ := (2 : ℝ) ^ j
          (1 / D) * badEdgeMass (kappaJHetero J V_i)
              (transferKernelD h P J (D * Y * M) N₀ V_i L_val A₀ Y D η_Y ψ₁) (isGood j) ≤
            (M * N₀) * Y * L ^ p_bad *
              (C_bad * Real.exp (-c_bad * L ^ α_bad) + C_one * L ^ (-E_one))) →
        ‖Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂‖ ≤
          C_out * (M * N₀) * Y * L ^ (θ₀ - E₀) := by
  -- Precompute all asymptotic thresholds depending ONLY on the fixed constants/exponents.
  let C_pad_coef : ℝ := (2 / V_min ^ 2 + 1 / V_min) * C_Jpad * C_Q
  have hC_pad_nn : 0 ≤ C_pad_coef := by dsimp only [C_pad_coef]; positivity
  obtain ⟨L_pad, hL_pad2, hpad_asymp⟩ :=
    transfer_poly_mul_exp_neg_le_rpow (p_exp := p_pad + p_Q) (target := θ₀ - E₀)
      hC_pad_nn hc_lam hα_pad
  let C_bad_coef : ℝ := 2 * C_J * C_M ^ 2 * C_bad
  have hC_bad_nn : 0 ≤ C_bad_coef := by dsimp only [C_bad_coef]; positivity
  obtain ⟨L_bad, hL_bad2, hbad_asymp⟩ :=
    transfer_poly_mul_exp_neg_le_rpow (p_exp := p_bad + 2 * c_M + c_J) (target := θ₀ - E₀)
      hC_bad_nn hc_bad hα_bad
  obtain ⟨L_θ, hL_θ2, hθ_asymp⟩ := transfer_rpow_div_le_exp_one (a := -θ₀) hρ hc_R
  obtain ⟨L_cJ, hL_cJ2, hcJ_asymp⟩ := transfer_rpow_div_le_exp_one (a := c_J) hρ hc_R
  obtain ⟨L_deg, hL_deg2, hdeg_asymp⟩ := transfer_rpow_div_le_exp_one (a := 2 * c_M + ρ) hρ hc_R
  obtain ⟨L_DY, hL_DY2, hDY_asymp⟩ := transfer_exp_subexp_div_le_exp_one hC_DY hγρ hc_R
  let L₀ : ℝ := max (max L_pad L_bad) (max (max L_θ L_cJ) (max L_deg L_DY))
  have hL₀_ge2 : 2 ≤ L₀ :=
    le_trans hL_pad2 (le_trans (le_max_left _ _) (le_max_left _ _))
  let C_fac : ℝ := 4 * C_M ^ 2 * (32768 * C_psi * C_R + 16) * C_T
  have hC_fac_pos : 0 < C_fac := by dsimp only [C_fac]; positivity
  let C_spec : ℝ := 384 * max C_J 1 * max C₀ 1 * max C_fac 1 * Real.exp 4
  let C_out : ℝ := 2 + 2 * C_J * C_M ^ 2 * C_one + C_spec
  have hC_out_pos : 0 < C_out := by dsimp only [C_out, C_spec]; positivity
  refine ⟨L₀, hL₀_ge2, C_out, hC_out_pos, ?_⟩
  intro z h _ P J L_val A₀ Y M N₀ lam₁ L M_sup η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ J_scales isGood R
  dsimp only
  intro hL hR hR_lo hR_hi hY hM hN₀ hC_psi_Y hM_sup hM_sup_le
    hP_prime hVi_ge hP_disj hP_cop_h hP_le_z hη_supp hψ_even hψ_supp
    hIM hIN₀ hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp hpf_bound hJ_cover
    hlam_ge hJpad_le hQabs_le hJcard_le hDY_le hE₁_le hE₂_le hsup₁ hsup₂ hT_bd hbad_bd
  set V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  set X : ℝ := M * N₀
  have hM_pos : 0 < M := by linarith
  have hX_pos : 0 < X := mul_pos hM_pos hN₀
  have hL_ge2 : 2 ≤ L := le_trans hL₀_ge2 hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hVi_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hVi_ge i)
  have hVi_nn : ∀ i, 0 ≤ V_i i := fun i => (hVi_pos i).le
  have hκ_pos : 0 < kappaJHetero J V_i := by
    unfold kappaJHetero
    exact Finset.prod_pos fun i _ => div_pos (by exact_mod_cast Nat.factorial_pos _)
      (pow_pos (hVi_pos i) _)
  -- Threshold extractions from `L₀ ≤ L`.
  have hL_pad : L_pad ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_bad : L_bad ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_θ : L_θ ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_cJ : L_cJ ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_deg : L_deg ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_DY : L_DY ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  -- Define the dyadic operator sums `S_T` (full `transferOpD`) and `S_A` (good-truncated `goodTransferOpD`).
  let S_T : ℂ := ∑ j ∈ J_scales,
    (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
      physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))
  let S_A : ℂ := ∑ j ∈ J_scales,
    (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
      physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))
  -- Piece 1: Lemma 4.6 padding transfer tail error `≤ X * Y * L ^ (θ₀ - E₀)`.
  have hP1 : ‖Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T‖ ≤
      X * Y * L ^ (θ₀ - E₀) := by
    have h46 := lemma46_transfer_identity (L_val := L_val) (A₀ := A₀) hk h P J hY hM hN₀ hV_min
      hC_psi_Y hP_prime hVi_ge hP_disj hP_cop_h hP_le_z η_Y hη_supp ψ₁ hψ_supp I_M I_N₀
      α₁ α₂ β₁ β₂ hIM hIN₀ hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp hpf_bound J_scales hJ_cover
    have hexp_lam : Real.exp (-lam₁) ≤ Real.exp (-c_lam * L ^ α_pad) :=
      Real.exp_le_exp.mpr (by linarith)
    have hQabs_nn : 0 ≤ Q_Y_min_abs h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ := by
      unfold Q_Y_min_abs
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
      dsimp only
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> positivity
      · exact le_rfl
    have hpref_le :
        (2 / V_min ^ 2 + 1 / V_min) *
          ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) *
          Real.exp (-lam₁) ≤
        (2 / V_min ^ 2 + 1 / V_min) * (C_Jpad * L ^ p_pad) * Real.exp (-c_lam * L ^ α_pad) := by
      have h1 : (2 / V_min ^ 2 + 1 / V_min) *
            ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) ≤
          (2 / V_min ^ 2 + 1 / V_min) * (C_Jpad * L ^ p_pad) :=
        mul_le_mul_of_nonneg_left hJpad_le (by positivity)
      exact mul_le_mul h1 hexp_lam (Real.exp_pos _).le (by positivity)
    calc ‖Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T‖
        ≤ (2 / V_min ^ 2 + 1 / V_min) *
            ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) *
            Real.exp (-lam₁) *
            Q_Y_min_abs h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ := h46
      _ ≤ ((2 / V_min ^ 2 + 1 / V_min) * (C_Jpad * L ^ p_pad) * Real.exp (-c_lam * L ^ α_pad)) *
            (C_Q * X * Y * L ^ p_Q) :=
          mul_le_mul hpref_le hQabs_le hQabs_nn (by positivity)
      _ = X * Y * (C_pad_coef * (L ^ p_pad * L ^ p_Q) * Real.exp (-c_lam * L ^ α_pad)) := by
          dsimp only [C_pad_coef]; ring
      _ = X * Y * (C_pad_coef * L ^ (p_pad + p_Q) * Real.exp (-c_lam * L ^ α_pad)) := by
          rw [← Real.rpow_add hL_pos]
      _ ≤ X * Y * L ^ (θ₀ - E₀) :=
          mul_le_mul_of_nonneg_left (hpad_asymp L hL_pad) (by positivity)
  -- Piece 2: Good-state truncation error `‖S_T - S_A‖ ≤ (1 + 2 * C_J * C_M^2 * C_one) * X * Y * L^(θ₀ - E₀)`.
  have hP2 : ‖S_T - S_A‖ ≤ (1 + 2 * C_J * C_M ^ 2 * C_one) * X * Y * L ^ (θ₀ - E₀) := by
    have hdiff_sum : S_T - S_A =
        ∑ j ∈ J_scales,
          (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
            (physWeightedInner (kappaJHetero J V_i)
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
                (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
                  (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) -
              physWeightedInner (kappaJHetero J V_i)
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
                (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
                  (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))) := by
      dsimp only [S_T, S_A]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_sum]
    have hM_sq : M_sup ^ 2 ≤ C_M ^ 2 * L ^ (2 * c_M) := by
      calc M_sup ^ 2
          ≤ (C_M * L ^ c_M) ^ 2 := pow_le_pow_left₀ hM_sup hM_sup_le 2
        _ = C_M ^ 2 * (L ^ c_M * L ^ c_M) := by ring
        _ = C_M ^ 2 * L ^ (2 * c_M) := by rw [← Real.rpow_add hL_pos]; ring_nf
    have hper_j : ∀ j ∈ J_scales,
        ‖(((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
          (physWeightedInner (kappaJHetero J V_i)
              (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
              (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) -
            physWeightedInner (kappaJHetero J V_i)
              (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
              (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L_val A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)))‖ ≤
          2 * (C_M ^ 2 * L ^ (2 * c_M)) *
            (X * Y * L ^ p_bad * (C_bad * Real.exp (-c_bad * L ^ α_bad) + C_one * L ^ (-E_one))) := by
      intro j hj
      set D : ℝ := (2 : ℝ) ^ j
      have hD_pos : 0 < D := zpow_pos (by norm_num) j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / D)]
      have htr := transferOpD_sub_goodTransferOpD_norm_le h P J (D * Y * M) N₀ V_i hVi_nn
        L_val A₀ Y D η_Y ψ₁ hψ_even (isGood j) hM_sup
        (endpointVec h P J (D * Y * M) N₀ α₁ β₂)
        (endpointVec h P J (D * Y * M) N₀ α₂ β₁)
        (endpointVec_norm_le h P J (D * Y * M) N₀ hM_sup hsup₁)
        (endpointVec_norm_le h P J (D * Y * M) N₀ hM_sup hsup₂)
      calc (1 / D) * ‖_‖
          ≤ (1 / D) * (2 * M_sup ^ 2 *
              badEdgeMass (kappaJHetero J V_i)
                (transferKernelD h P J (D * Y * M) N₀ V_i L_val A₀ Y D η_Y ψ₁) (isGood j)) :=
            mul_le_mul_of_nonneg_left htr (by positivity)
        _ = 2 * M_sup ^ 2 *
              ((1 / D) * badEdgeMass (kappaJHetero J V_i)
                (transferKernelD h P J (D * Y * M) N₀ V_i L_val A₀ Y D η_Y ψ₁) (isGood j)) := by ring
        _ ≤ 2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ p_bad * (C_bad * Real.exp (-c_bad * L ^ α_bad) + C_one * L ^ (-E_one))) :=
            mul_le_mul (by linarith) (hbad_bd j hj)
              (mul_nonneg (by positivity) (badEdgeMass_nonneg hκ_pos.le _ _)) (by positivity)
    have hpart_one :
        2 * C_J * C_M ^ 2 * C_one * (L ^ c_J * L ^ (2 * c_M) * L ^ p_bad * L ^ (-E_one)) ≤
          2 * C_J * C_M ^ 2 * C_one * L ^ (θ₀ - E₀) := by
      have hpow_comb : L ^ c_J * L ^ (2 * c_M) * L ^ p_bad * L ^ (-E_one) =
          L ^ (p_bad + 2 * c_M + c_J - E_one) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        congr 1; ring
      rw [hpow_comb]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL_ge1 hE_one) (by positivity)
    have hpart_bad :
        C_bad_coef * (L ^ c_J * L ^ (2 * c_M) * L ^ p_bad) * Real.exp (-c_bad * L ^ α_bad) ≤
          L ^ (θ₀ - E₀) := by
      have hpow_comb : L ^ c_J * L ^ (2 * c_M) * L ^ p_bad = L ^ (p_bad + 2 * c_M + c_J) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
      rw [hpow_comb]
      exact hbad_asymp L hL_bad
    calc ‖∑ j ∈ J_scales, _‖
        ≤ ∑ j ∈ J_scales, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J_scales,
            (2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ p_bad * (C_bad * Real.exp (-c_bad * L ^ α_bad) + C_one * L ^ (-E_one)))) :=
          Finset.sum_le_sum hper_j
      _ = (J_scales.card : ℝ) *
            (2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ p_bad * (C_bad * Real.exp (-c_bad * L ^ α_bad) + C_one * L ^ (-E_one)))) := by
          simp [Finset.sum_const]
      _ ≤ (C_J * L ^ c_J) *
            (2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ p_bad * (C_bad * Real.exp (-c_bad * L ^ α_bad) + C_one * L ^ (-E_one)))) :=
          mul_le_mul_of_nonneg_right hJcard_le (by positivity)
      _ = X * Y *
            (C_bad_coef * (L ^ c_J * L ^ (2 * c_M) * L ^ p_bad) * Real.exp (-c_bad * L ^ α_bad) +
              2 * C_J * C_M ^ 2 * C_one * (L ^ c_J * L ^ (2 * c_M) * L ^ p_bad * L ^ (-E_one))) := by
          dsimp only [C_bad_coef]; ring
      _ ≤ X * Y * (L ^ (θ₀ - E₀) + 2 * C_J * C_M ^ 2 * C_one * L ^ (θ₀ - E₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart_bad hpart_one) (by positivity)
      _ = (1 + 2 * C_J * C_M ^ 2 * C_one) * X * Y * L ^ (θ₀ - E₀) := by ring
  -- Piece 3: Spectral Hölder + dyadic collapse `‖S_A‖ ≤ C_spec * X * Y * L ^ (θ₀ - E₀)`.
  have hP3 : ‖S_A‖ ≤ C_spec * X * Y * L ^ (θ₀ - E₀) :=
    minor_arc_collapse_spectral_piece P J η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ J_scales isGood
      hR hR_hi hY hM_pos hN₀ hL_ge1 hC_psi hC₀ hC_M hC_T hC_R hC_DY hC_J hρ hM_sup hM_sup_le
      (fun i p hp => (hP_prime i p hp).1) hVi_pos hP_disj hP_le_z hψ_even hψ_supp
      (fun m hm => ⟨(hIM m hm).1, (hIM m hm).2.1, (hIM m hm).2.2.1⟩)
      hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp hJcard_le hDY_le hE₁_le hE₂_le hsup₁ hsup₂ hT_bd
      (hθ_asymp L (R : ℝ) hL_θ hR_lo) (hcJ_asymp L (R : ℝ) hL_cJ hR_lo)
      (hdeg_asymp L (R : ℝ) hL_deg hR_lo) (hDY_asymp L (R : ℝ) hL_DY hR_lo)
  -- Combine Pieces 1, 2, and 3 by the triangle inequality.
  have hsplit : Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ =
      (Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T) + (S_T - S_A) + S_A := by
    ring
  rw [hsplit]
  calc ‖(Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T) + (S_T - S_A) + S_A‖
      ≤ ‖(Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T) + (S_T - S_A)‖ + ‖S_A‖ :=
        norm_add_le _ _
    _ ≤ ‖Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T‖ + ‖S_T - S_A‖ + ‖S_A‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ X * Y * L ^ (θ₀ - E₀) + (1 + 2 * C_J * C_M ^ 2 * C_one) * X * Y * L ^ (θ₀ - E₀) +
          C_spec * X * Y * L ^ (θ₀ - E₀) := add_le_add (add_le_add hP1 hP2) hP3
    _ = C_out * (M * N₀) * Y * L ^ (θ₀ - E₀) := by dsimp only [C_out, X]; ring

end GoodStateTruncationAndCollapse

end GoldbachE9
