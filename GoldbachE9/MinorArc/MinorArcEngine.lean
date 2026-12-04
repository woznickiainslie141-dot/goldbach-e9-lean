import GoldbachE9.MinorArc.PhysicalMoment

/-!
# Complete Minor-Arc Per-Box Engine (inal-paper.md §§2–3, Proposition 3.3, Lemma 4.10 & Lemma 3.2(3))

Public entry point re-exporting GoldbachE9.MinorArc.PhysicalMoment (Sections 1 & 3C:
Q_Y_min_coprime, Q_Y_min_coprime_eq_restricted, Q_Y_min_abs_le,
eventually_window_harmonic_bounds, proposition_3_3_physical_moment_bound) together with:
- Section 4: Good-State Bad-Edge Mass Bound (physBadEdgeMass,
  	ransferOpD_sub_goodTransferOpD_norm_le_phys, lemma410_bad_edge_mass_bound)
- Section 5: Complete Minor-Arc Per-Box Engine (minor_arc_per_box_bound_general for arbitrary
  k ≥ 1, heterogeneous J : Fin k → ℕ, abstract real θ₀ : ℝ, general shift h; and
  minor_arc_per_box_bound directly callable from Main.lean).
-/

set_option Elab.async false

open scoped BigOperators Classical ArithmeticFunction ArithmeticFunction.Moebius ENNReal FourierTransform
open Finset Filter Topology MeasureTheory

namespace GoldbachE9

/-! ## Section 4: Good-State Bad-Edge Mass Bound (Lemma 4.10) -/

section GoodStateBadEdgeMass

/-- If a state `s ∈ PhysState` has physical vector `s.val.2.1`, its class `s.val.1` is uniquely
forced to equal `(vecClass_isUnit hv).unit`. -/
lemma physState_class_eq_of_isPhysical {k h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {A B₀ : ℝ}
    (s : PhysState h P J A B₀) (hv : IsPhysical h s.val.2.1) :
    s.val.1 = (vecClass_isUnit hv).unit := by
  have hlat : ((s.val.2.1.2 : ℤ) : ZMod h) = (s.val.1 : ZMod h) * ((s.val.2.1.1 : ℤ) : ZMod h) :=
    (Finset.mem_filter.mp s.property).2.1.1
  have hu : IsUnit ((s.val.2.1.1 : ℤ) : ZMod h) :=
    (ZMod.coe_int_isUnit_iff_isCoprime s.val.2.1.1 h).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hv.2.1))
  apply Units.ext
  simp only [IsUnit.unit_spec]
  unfold vecClass
  calc (s.val.1 : ZMod h)
      = (s.val.1 : ZMod h) * (((s.val.2.1.1 : ℤ) : ZMod h) * ((s.val.2.1.1 : ℤ) : ZMod h)⁻¹) := by
          rw [ZMod.mul_inv_of_unit _ hu, mul_one]
    _ = ((s.val.1 : ZMod h) * ((s.val.2.1.1 : ℤ) : ZMod h)) * ((s.val.2.1.1 : ℤ) : ZMod h)⁻¹ := by ring
    _ = ((s.val.2.1.2 : ℤ) : ZMod h) * ((s.val.2.1.1 : ℤ) : ZMod h)⁻¹ := by rw [← hlat]

/-- Physical bad-state weighted edge mass `κ * ∑_{IsPhysical s ∧ ¬ isGood s} ∑_{s'} ‖K s s'‖`. -/
noncomputable def physBadEdgeMass {k h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {A B₀ : ℝ}
    (κ : ℝ) (K : PhysState h P J A B₀ → PhysState h P J A B₀ → ℂ)
    (isGood : PhysState h P J A B₀ → Prop) : ℝ :=
  κ * ∑ s : PhysState h P J A B₀,
    if IsPhysical h s.val.2.1 ∧ ¬ isGood s then ∑ s' : PhysState h P J A B₀, ‖K s s'‖ else 0

lemma physBadEdgeMass_nonneg {k h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {A B₀ : ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ)
    (K : PhysState h P J A B₀ → PhysState h P J A B₀ → ℂ)
    (isGood : PhysState h P J A B₀ → Prop) :
    0 ≤ physBadEdgeMass κ K isGood := by
  unfold physBadEdgeMass
  refine mul_nonneg hκ (Finset.sum_nonneg fun s _ => ?_)
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact le_rfl

/-- Physical-support good-state truncation error bound for `transferOpD` vs `goodTransferOpD`:
when `f, g` vanish off physical states (such as `endpointVec`), the truncation error is controlled
solely by `physBadEdgeMass`! -/
theorem transferOpD_sub_goodTransferOpD_norm_le_phys {k h : ℕ} [NeZero h]
    (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (A B₀ : ℝ)
    (V_i : Fin k → ℝ) (hVi_nn : ∀ i, 0 ≤ V_i i)
    (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (isGood : PhysState h P J A B₀ → Prop)
    {M_sup : ℝ} (hM_sup : 0 ≤ M_sup)
    (f g : EuclideanSpace ℂ (PhysState h P J A B₀))
    (hf : ∀ s, ‖f s‖ ≤ M_sup) (hg : ∀ s, ‖g s‖ ≤ M_sup)
    (hf_phys : ∀ s, ¬ IsPhysical h s.val.2.1 → f s = 0)
    (hg_phys : ∀ s, ¬ IsPhysical h s.val.2.1 → g s = 0) :
    ‖physWeightedInner (kappaJHetero J V_i) f
        (transferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ g) -
      physWeightedInner (kappaJHetero J V_i) f
        (goodTransferOpD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ isGood g)‖ ≤
      2 * M_sup ^ 2 *
        physBadEdgeMass (kappaJHetero J V_i)
          (transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁) isGood := by
  set κ : ℝ := kappaJHetero J V_i
  have hκ : 0 ≤ κ := kappaJHetero_nonneg J hVi_nn
  set K := transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁
  have hK : ∀ s s', starRingEnd ℂ (K s' s) = K s s' :=
    transferKernelD_conj_symm h P J A B₀ V_i L_val A₀ Y D η_Y hψ_even
  set T := kernelLinearMap K
  set G := goodDiagOp isGood
  set B := badDiagOp isGood
  change ‖physWeightedInner κ f (T g) - physWeightedInner κ f ((G ∘ₗ T ∘ₗ G) g)‖ ≤
    2 * M_sup ^ 2 * physBadEdgeMass κ K isGood
  rw [transfer_sub_goodTransfer_eq κ T isGood f g]
  have h1 : ‖physWeightedInner κ (B f) (T g)‖ ≤ M_sup ^ 2 * physBadEdgeMass κ K isGood := by
    rw [physWeightedInner_eq_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    unfold physBadEdgeMass
    have hsum_le :
        ‖∑ s, starRingEnd ℂ (B f s) * T g s‖ ≤
          M_sup ^ 2 * ∑ s, if IsPhysical h s.val.2.1 ∧ ¬ isGood s then ∑ s', ‖K s s'‖ else 0 := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      dsimp only [B, T]
      rw [badDiagOp_apply, kernelLinearMap_apply]
      by_cases hcond : IsPhysical h s.val.2.1 ∧ ¬ isGood s
      · rw [ite_eq_right hcond.2, ite_eq_left hcond, norm_mul, RCLike.norm_conj]
        have hTg : ‖∑ s', K s s' * g s'‖ ≤ M_sup * ∑ s', ‖K s s'‖ := by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
          rw [norm_mul, mul_comm M_sup]
          exact mul_le_mul_of_nonneg_left (hg s') (norm_nonneg _)
        calc ‖f s‖ * ‖∑ s', K s s' * g s'‖
            ≤ M_sup * (M_sup * ∑ s', ‖K s s'‖) := mul_le_mul (hf s) hTg (norm_nonneg _) hM_sup
          _ = M_sup ^ 2 * ∑ s', ‖K s s'‖ := by ring
      · rw [ite_eq_right hcond, mul_zero]
        by_cases hgood : isGood s
        · rw [ite_eq_left hgood, map_zero, zero_mul, norm_zero]
        · have hnp : ¬ IsPhysical h s.val.2.1 := fun hp => hcond ⟨hp, hgood⟩
          rw [ite_eq_right hgood, hf_phys s hnp, map_zero, zero_mul, norm_zero]
    calc κ * ‖∑ s, starRingEnd ℂ (B f s) * T g s‖
        ≤ κ * (M_sup ^ 2 * ∑ s, if IsPhysical h s.val.2.1 ∧ ¬ isGood s then ∑ s', ‖K s s'‖ else 0) :=
          mul_le_mul_of_nonneg_left hsum_le hκ
      _ = M_sup ^ 2 * (κ * ∑ s, if IsPhysical h s.val.2.1 ∧ ¬ isGood s then ∑ s', ‖K s s'‖ else 0) := by ring
  have h2 : ‖physWeightedInner κ (G f) (T (B g))‖ ≤ M_sup ^ 2 * physBadEdgeMass κ K isGood := by
    rw [physWeightedInner_eq_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    unfold physBadEdgeMass
    have hrew :
        (∑ s, starRingEnd ℂ (G f s) * T (B g) s) =
          ∑ s', B g s' * ∑ s, starRingEnd ℂ (G f s) * K s s' := by
      calc ∑ s, starRingEnd ℂ (G f s) * T (B g) s
          = ∑ s, ∑ s', starRingEnd ℂ (G f s) * (K s s' * B g s') :=
              Finset.sum_congr rfl fun s _ => by dsimp only [T]; rw [kernelLinearMap_apply, Finset.mul_sum]
        _ = ∑ s', ∑ s, B g s' * (starRingEnd ℂ (G f s) * K s s') := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s', B g s' * ∑ s, starRingEnd ℂ (G f s) * K s s' :=
              Finset.sum_congr rfl fun s' _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    have hsum_le :
        ‖∑ s', B g s' * ∑ s, starRingEnd ℂ (G f s) * K s s'‖ ≤
          M_sup ^ 2 * ∑ s', if IsPhysical h s'.val.2.1 ∧ ¬ isGood s' then ∑ s, ‖K s' s‖ else 0 := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
      dsimp only [B, G]
      rw [badDiagOp_apply]
      by_cases hcond : IsPhysical h s'.val.2.1 ∧ ¬ isGood s'
      · rw [ite_eq_right hcond.2, ite_eq_left hcond, norm_mul]
        have hGf : ‖∑ s, starRingEnd ℂ (goodDiagOp isGood f s) * K s s'‖ ≤ M_sup * ∑ s, ‖K s' s‖ := by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [norm_mul, RCLike.norm_conj, goodDiagOp_apply, ← hK s s', RCLike.norm_conj]
          have hGf_s : ‖if isGood s then f s else 0‖ ≤ M_sup := by
            split_ifs
            · exact hf s
            · simpa using hM_sup
          exact mul_le_mul_of_nonneg_right hGf_s (norm_nonneg _)
        calc ‖g s'‖ * ‖∑ s, starRingEnd ℂ (goodDiagOp isGood f s) * K s s'‖
            ≤ M_sup * (M_sup * ∑ s, ‖K s' s‖) := mul_le_mul (hg s') hGf (norm_nonneg _) hM_sup
          _ = M_sup ^ 2 * ∑ s, ‖K s' s‖ := by ring
      · rw [ite_eq_right hcond, mul_zero]
        by_cases hgood : isGood s'
        · rw [ite_eq_left hgood, zero_mul, norm_zero]
        · have hnp : ¬ IsPhysical h s'.val.2.1 := fun hp => hcond ⟨hp, hgood⟩
          rw [ite_eq_right hgood, hg_phys s' hnp, zero_mul, norm_zero]
    calc κ * ‖∑ s', B g s' * ∑ s, starRingEnd ℂ (G f s) * K s s'‖
        ≤ κ * (M_sup ^ 2 * ∑ s', if IsPhysical h s'.val.2.1 ∧ ¬ isGood s' then ∑ s, ‖K s' s‖ else 0) :=
          mul_le_mul_of_nonneg_left hsum_le hκ
      _ = M_sup ^ 2 * (κ * ∑ s', if IsPhysical h s'.val.2.1 ∧ ¬ isGood s' then ∑ s, ‖K s' s‖ else 0) := by ring
  calc ‖physWeightedInner κ (B f) (T g) + physWeightedInner κ (G f) (T (B g))‖
      ≤ ‖physWeightedInner κ (B f) (T g)‖ + ‖physWeightedInner κ (G f) (T (B g))‖ := norm_add_le _ _
    _ ≤ M_sup ^ 2 * physBadEdgeMass κ K isGood + M_sup ^ 2 * physBadEdgeMass κ K isGood := add_le_add h1 h2
    _ = 2 * M_sup ^ 2 * physBadEdgeMass κ K isGood := by ring

/-- Exact equivalence `isGoodPhase (rhoRatio (1, 0) (bezoutComp (1, 0)) r) ↔ isGoodPhase (1 - r)`. -/
lemma isGoodPhase_rhoRatio_e1_iff {k : ℕ} (P : Fin k → Finset ℕ) (V_i lam : Fin k → ℝ) (Y : ℝ)
    (c : Fin k → Finset ℕ) (r : ℝ) :
    isGoodPhase P V_i lam Y c (rhoRatio (1, 0) (bezoutComp (1, 0)) r) ↔
      isGoodPhase P V_i lam Y c (1 - r) := by
  have he1 : IsPrimitive ((1 : ℤ), (0 : ℤ)) := by unfold IsPrimitive; decide
  have hbez := det2_bezoutComp he1
  unfold det2 at hbez
  have h2 : (bezoutComp (1, 0)).2 = 1 := by linarith
  have hrho : rhoRatio (1, 0) (bezoutComp (1, 0)) r =
      (1 - r) + ((bezoutComp (1, 0)).1 : ℝ) := by
    unfold rhoRatio tauPlusR
    rw [h2]
    push_cast
    ring
  rw [hrho]
  exact isGoodPhase_add_int P V_i lam Y c (1 - r) (bezoutComp (1, 0)).1

/-- Candidate 1-step relative walks for `physBadEdgeMass` (mesh-free: `w 0 = (1, 0)`, `w 1 = (w1, d * t_tilde)`). -/
noncomputable def badStepWalks {k : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (C_psi' Y D : ℝ) :
    Finset ((Fin 2 → Vec2) × (Fin 2 → Fin k → Finset ℕ)) :=
  (activeTuples P J).biUnion fun c₀ =>
    (Fintype.piFinset c₀).biUnion fun b_vec =>
      let d_t : Fin k → Finset ℕ := fun i => (c₀ i).erase (b_vec i)
      let d : ℕ := tupleProd d_t
      if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D then
        (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
          let w2 : ℤ := (d : ℤ) * t_tilde
          ((Finset.Icc (-|w2| - 16) (|w2| + 16)).filter (fun w1 => IsPrimitive (w1, w2))).biUnion fun w1 =>
            (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
              (![((1 : ℤ), (0 : ℤ)), (w1, w2)],
               ![c₀, fun i => insert (a_vec i) (d_t i)])
      else ∅

/-- Nonnegative real weight attached to a 1-step bad-start transition `(w, c)`. -/
noncomputable def badStepWeight {k : ℕ} (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (w : Fin 2 → Vec2) (c : Fin 2 → Fin k → Finset ℕ) : ℝ :=
  let b_vec : Fin k → ℕ := fun i => leftPrime (c 0 i) (c 1 i)
  let a_vec : Fin k → ℕ := fun i => enteredPrime (c 0 i) (c 1 i)
  let d : ℕ := tupleProd (fun i => (c 0 i).erase (b_vec i))
  kappaJHetero J V_i *
    ((1 / (shimProd J : ℝ)) * (1 / ∏ i : Fin k, V_i i) * (D / (d : ℝ)) *
      (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
      ‖H_min L_val A₀ Y ψ₁ (det2 (w 0) (w 1) / (d : ℤ))
        ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖)

lemma badStepWeight_nonneg {k : ℕ} {J : Fin k → ℕ} {V_i : Fin k → ℝ}
    (hV_pos : ∀ i, 0 < V_i i) (L_val A₀ Y : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (w : Fin 2 → Vec2) (c : Fin 2 → Fin k → Finset ℕ) :
    0 ≤ badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ w c := by
  have hκ : 0 ≤ kappaJHetero J V_i := kappaJHetero_nonneg J fun i => (hV_pos i).le
  have hV : 0 < ∏ i : Fin k, V_i i := Finset.prod_pos fun i _ => hV_pos i
  unfold badStepWeight
  exact mul_nonneg hκ (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (div_nonneg zero_le_one hV.le))
    (div_nonneg hD (Nat.cast_nonneg _))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_nonneg _))

/-- Structural properties of every 1-step walk `π ∈ badStepWalks P J C_psi' Y D`. -/
lemma mem_badStepWalks_props {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {C_psi' Y D : ℝ} (hY : 0 < Y) (hD : 0 < D) (hC_psi' : 0 ≤ C_psi')
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {π : (Fin 2 → Vec2) × (Fin 2 → Fin k → Finset ℕ)}
    (hπ : π ∈ badStepWalks P J C_psi' Y D) :
    π.1 0 = (1, 0) ∧
    (∀ t : Fin 2, IsPrimitive (π.1 t)) ∧
    (∀ t : Fin 2, π.2 t ∈ activeTuples P J) ∧
    isActiveStep P (π.2 0) (π.2 1) ∧
    (let d := tupleProd (fun i => (π.2 0 i).erase (leftPrime (π.2 0 i) (π.2 1 i)))
     D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 (π.1 0) (π.1 1) ∧
     |((det2 (π.1 0) (π.1 1) / (d : ℤ) : ℤ) : ℝ)| ≤ C_psi' * Y) ∧
    (∀ t : Fin 2, |((π.1 t).2 : ℝ)| ≤ 2 * C_psi' * D * Y) ∧
    (∀ i : Fin k, ∀ p : ℕ, ∀ t₁ t₂ : Fin 2, p ∈ π.2 t₁ i → p ∈ π.2 t₂ i →
      lineCode p (π.1 t₁) = lineCode p (π.1 t₂)) := by
  unfold badStepWalks at hπ
  obtain ⟨c₀, hc₀, hπ⟩ := Finset.mem_biUnion.mp hπ
  obtain ⟨b_vec, hb_vec, hπ⟩ := Finset.mem_biUnion.mp hπ
  dsimp only at hπ
  split_ifs at hπ with hd_rng
  · obtain ⟨t_tilde, ht_tilde, hπ⟩ := Finset.mem_biUnion.mp hπ
    obtain ⟨w1, hw1, hπ⟩ := Finset.mem_biUnion.mp hπ
    obtain ⟨a_vec, ha_vec, rfl⟩ := Finset.mem_image.mp hπ
    have hc₀' := Fintype.mem_piFinset.mp hc₀
    have hb' := Fintype.mem_piFinset.mp hb_vec
    have ha' := Fintype.mem_piFinset.mp ha_vec
    set d_t : Fin k → Finset ℕ := fun i => (c₀ i).erase (b_vec i)
    set d : ℕ := tupleProd d_t
    set c' : Fin k → Finset ℕ := fun i => insert (a_vec i) (d_t i)
    have hba_pt : ∀ i, leftPrime (c₀ i) (c' i) = b_vec i ∧ enteredPrime (c₀ i) (c' i) = a_vec i := by
      intro i
      have ha_not : a_vec i ∉ c₀ i := (Finset.mem_sdiff.mp (ha' i)).2
      have hne : a_vec i ≠ b_vec i := fun h => ha_not (h ▸ hb' i)
      have hs1 : c₀ i \ c' i = {b_vec i} := by
        ext q; simp only [c', d_t, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hq, hnot⟩; by_contra hqb; exact hnot (Or.inr ⟨hqb, hq⟩)
        · rintro rfl; exact ⟨hb' i, by rintro (h | ⟨h, _⟩); exact hne h.symm; exact h rfl⟩
      have hs2 : c' i \ c₀ i = {a_vec i} := by
        ext q; simp only [c', d_t, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hq⟩, hnot⟩; rfl; exact absurd hq hnot
        · rintro rfl; exact ⟨Or.inl rfl, ha_not⟩
      unfold leftPrime enteredPrime; rw [hs1, hs2]; simp
    have hact_c' : c' ∈ activeTuples P J := by
      unfold activeTuples; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_powersetCard]
      have hci := Finset.mem_powersetCard.mp (hc₀' i)
      have ha_not : a_vec i ∉ d_t i := fun h => (Finset.mem_sdiff.mp (ha' i)).2 (Finset.mem_of_mem_erase h)
      refine ⟨fun q hq => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact (Finset.mem_sdiff.mp (ha' i)).1
        · exact hci.1 (Finset.mem_of_mem_erase hq')
      · rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_of_mem (hb' i), hci.2]; omega
    have hact_step : isActiveStep P c₀ c' := fun i => by
      rw [(hba_pt i).1, (hba_pt i).2]
      exact ⟨hb' i, ha' i, rfl⟩
    have hprim0 : IsPrimitive ((1 : ℤ), (0 : ℤ)) := by unfold IsPrimitive; decide
    have hprim1 : IsPrimitive (w1, (d : ℤ) * t_tilde) := (Finset.mem_filter.mp hw1).2
    have hdet : det2 ((1 : ℤ), (0 : ℤ)) (w1, (d : ℤ) * t_tilde) = (d : ℤ) * t_tilde := by
      unfold det2; dsimp only; ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hd_rng.1
    have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have ht_abs : |(t_tilde : ℝ)| ≤ C_psi' * Y := by
      have hI := Finset.mem_Icc.mp ht_tilde
      have hfl : ((⌊C_psi' * Y⌋ : ℤ) : ℝ) ≤ C_psi' * Y := Int.floor_le _
      have hL : -((⌊C_psi' * Y⌋ : ℤ) : ℝ) ≤ (t_tilde : ℝ) := by exact_mod_cast hI.1
      have hR : (t_tilde : ℝ) ≤ ((⌊C_psi' * Y⌋ : ℤ) : ℝ) := by exact_mod_cast hI.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hw2_le : |(((d : ℤ) * t_tilde : ℤ) : ℝ)| ≤ 2 * C_psi' * D * Y := by
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hd_pos]
      calc (d : ℝ) * |(t_tilde : ℝ)| ≤ (2 * D) * (C_psi' * Y) :=
            mul_le_mul hd_rng.2.le ht_abs (abs_nonneg _) (by positivity)
        _ = 2 * C_psi' * D * Y := by ring
    refine ⟨rfl, ?_, ?_, hact_step, ?_, ?_, ?_⟩
    · intro t; fin_cases t; exact hprim0; exact hprim1
    · intro t; fin_cases t; exact hc₀; exact hact_c'
    · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hd_eq : tupleProd (fun i => (c₀ i).erase (leftPrime (c₀ i) (c' i))) = d := by
        congr 1; funext i; rw [(hba_pt i).1]
      rw [hd_eq, hdet, Int.mul_ediv_cancel_left t_tilde hdZ_ne]
      exact ⟨hd_rng.1, hd_rng.2, ⟨t_tilde, rfl⟩, ht_abs⟩
    · intro t; fin_cases t
      · simp; positivity
      · exact hw2_le
    · intro i p t₁ t₂ hp1 hp2
      fin_cases t₁ <;> fin_cases t₂
      · rfl
      · change p ∈ c₀ i at hp1
        change p ∈ c' i at hp2
        change lineCode p ((1 : ℤ), (0 : ℤ)) = lineCode p (w1, (d : ℤ) * t_tilde)
        have hp_pr : p.Prime := hP_prime i p ((Finset.mem_powersetCard.mp (hc₀' i)).1 hp1)
        have hp_dt : p ∈ d_t i := by
          rcases Finset.mem_insert.mp hp2 with rfl | hq
          · exact absurd hp1 (Finset.mem_sdiff.mp (ha' i)).2
          · exact hq
        have hp_dvd_d : p ∣ d :=
          dvd_trans (Finset.dvd_prod_of_mem id hp_dt) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        have hp_dvd_det : (p : ℤ) ∣ det2 ((1 : ℤ), (0 : ℤ)) (w1, (d : ℤ) * t_tilde) := by
          rw [hdet]; exact dvd_mul_of_dvd_left (by exact_mod_cast hp_dvd_d) t_tilde
        rw [lineCode_eq_iff_lineOfVec_eq hp_pr, lineOfVec_eq_iff_dvd_det2 hp_pr hprim0 hprim1]
        exact hp_dvd_det
      · change p ∈ c' i at hp1
        change p ∈ c₀ i at hp2
        change lineCode p (w1, (d : ℤ) * t_tilde) = lineCode p ((1 : ℤ), (0 : ℤ))
        have hp_pr : p.Prime := hP_prime i p ((Finset.mem_powersetCard.mp (hc₀' i)).1 hp2)
        have hp_dt : p ∈ d_t i := by
          rcases Finset.mem_insert.mp hp1 with rfl | hq
          · exact absurd hp2 (Finset.mem_sdiff.mp (ha' i)).2
          · exact hq
        have hp_dvd_d : p ∣ d :=
          dvd_trans (Finset.dvd_prod_of_mem id hp_dt) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        have hp_dvd_det : (p : ℤ) ∣ det2 (w1, (d : ℤ) * t_tilde) ((1 : ℤ), (0 : ℤ)) := by
          rw [det2_antisymm, hdet]; exact dvd_neg.mpr (dvd_mul_of_dvd_left (by exact_mod_cast hp_dvd_d) t_tilde)
        rw [lineCode_eq_iff_lineOfVec_eq hp_pr, lineOfVec_eq_iff_dvd_det2 hp_pr hprim1 hprim0]
        exact hp_dvd_det
      · rfl
  · simp at hπ

/-- **Exact Basepoint Expansion of `physBadEdgeMass`** into 1-step walks `π ∈ badStepWalks`:
directly compatible with `TransferOperator.lemma21_root_average_error_one_sided`! -/
lemma physBadEdgeMass_eq_sum_badStepWalks {k h : ℕ} [NeZero h]
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i lam : Fin k → ℝ}
    {L_val A₀ Y D A B₀ C_psi C_psi' : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hY : 0 < Y) (hD : 0 < D) (hA : 2 ≤ A) (hB₀ : 2 ≤ B₀)
    (_hC_psi : 0 ≤ C_psi) (hC_psi'_ge : max C_psi 4 ≤ C_psi')
    (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0)
    (hV_pos : ∀ i, 0 < V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_cop : ∀ i, ∀ p ∈ P i, Nat.Coprime p h) :
    let α_h : ℝ := (h : ℝ) / (A * B₀)
    let P_bad := badStepWalks P J C_psi' Y D
    ((physBadEdgeMass (kappaJHetero J V_i)
        (transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁)
        (isGoodPhysState P J A B₀ V_i lam Y) : ℝ) : ℂ) =
      ∑ π ∈ P_bad,
        (badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ) *
          ((∑ uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀,
              pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2
                ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ) := by
  intro α_h P_bad
  have hA_pos : 0 < A := by linarith
  have hB₀_pos : 0 < B₀ := by linarith
  have hh_pos : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hhZ_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh_pos
  have hV_pos_prod : 0 < ∏ i : Fin k, V_i i := Finset.prod_pos fun i _ => hV_pos i
  have hC_psi_le : C_psi ≤ C_psi' := le_trans (le_max_left _ _) hC_psi'_ge
  have hC_psi'_nn : 0 ≤ C_psi' := le_trans (by norm_num) (le_trans (le_max_right C_psi 4) hC_psi'_ge)
  -- Group `physBadEdgeMass` by physical basepoint `uv ∈ pathBasepoints h 1 1 0 A B₀`.
  have hgroup :
      ((physBadEdgeMass (kappaJHetero J V_i)
          (transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁)
          (isGoodPhysState P J A B₀ V_i lam Y) : ℝ) : ℂ) =
      ∑ uv ∈ pathBasepoints h 1 1 0 A B₀,
        ((kappaJHetero J V_i *
          ∑ s ∈ Finset.univ.filter (fun s : PhysState h P J A B₀ =>
              s.val.2.1 = ((uv.1 : ℤ), (uv.2 : ℤ)) ∧ ¬ isGoodPhysState P J A B₀ V_i lam Y s),
            ∑ s' : PhysState h P J A B₀,
              ‖transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s s'‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum]; congr 1
    unfold physBadEdgeMass
    rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_filter]
    have hmaps : ∀ s ∈ (Finset.univ : Finset (PhysState h P J A B₀)).filter
        (fun s => IsPhysical h s.val.2.1 ∧ ¬ isGoodPhysState P J A B₀ V_i lam Y s),
        (s.val.2.1.1.toNat, s.val.2.1.2.toNat) ∈ pathBasepoints h 1 1 0 A B₀ := by
      intro s hs
      have hv : IsPhysical h s.val.2.1 := (Finset.mem_filter.mp hs).2.1
      have hbox : s.val.2.1 ∈ physBox A B₀ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.property).1).2).1
      have hbm := mem_physBox_iff.mp hbox
      have hv1_nn : 0 ≤ s.val.2.1.1 := by exact_mod_cast (show (0 : ℝ) ≤ (s.val.2.1.1 : ℝ) by linarith)
      have hv2_nn : 0 ≤ s.val.2.1.2 := by exact_mod_cast (show (0 : ℝ) ≤ (s.val.2.1.2 : ℝ) by linarith)
      have huv_eq : ((s.val.2.1.1.toNat : ℤ), (s.val.2.1.2.toNat : ℤ)) = s.val.2.1 :=
        Prod.ext (Int.toNat_of_nonneg hv1_nn) (Int.toNat_of_nonneg hv2_nn)
      have hmem_s : s.val.2.1 ∈ physVecsInBox h A B₀ := by
        unfold physVecsInBox; exact Finset.mem_filter.mpr ⟨hbox, hv⟩
      have hbase := (mem_physVecsInBox_of_basepoint (uv := (s.val.2.1.1.toNat, s.val.2.1.2.toNat)) hA hB₀).mp
        (huv_eq.symm ▸ hmem_s)
      unfold pathBasepoints
      rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))]
      have hwr_Ico : (w_r h s.val.2.1.1.toNat s.val.2.1.2.toNat : ℝ) / (s.val.2.1.1.toNat : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        have hu_pos : (0 : ℝ) < (s.val.2.1.1.toNat : ℝ) := by exact_mod_cast (show 0 < s.val.2.1.1.toNat by linarith [hbase.1.1])
        exact ⟨by positivity, (div_lt_one hu_pos).mpr (by exact_mod_cast w_r_lt_u hbase.1.1)⟩
      exact ⟨hbase.1, hbase.2.1, hbase.2.2, hwr_Ico, one_dvd _, Subsingleton.elim _ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun uv huv => Finset.sum_congr ?_ fun _ _ => rfl
    have huv_box : ((uv.1 : ℤ), (uv.2 : ℤ)) ∈ physVecsInBox h A B₀ := by
      unfold pathBasepoints at huv
      rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))] at huv
      exact (mem_physVecsInBox_of_basepoint hA hB₀).mpr ⟨huv.1, huv.2.1, huv.2.2.1⟩
    have huv_phys : IsPhysical h ((uv.1 : ℤ), (uv.2 : ℤ)) := by
      unfold physVecsInBox at huv_box; exact (Finset.mem_filter.mp huv_box).2
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hv, hng⟩, heq⟩
      have hbox : s.val.2.1 ∈ physBox A B₀ := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.property).1).2).1
      have hbm := mem_physBox_iff.mp hbox
      have hv1_nn : 0 ≤ s.val.2.1.1 := by exact_mod_cast (show (0 : ℝ) ≤ (s.val.2.1.1 : ℝ) by linarith)
      have hv2_nn : 0 ≤ s.val.2.1.2 := by exact_mod_cast (show (0 : ℝ) ≤ (s.val.2.1.2 : ℝ) by linarith)
      have h1 : s.val.2.1.1 = (uv.1 : ℤ) := by rw [← congrArg Prod.fst heq, Int.toNat_of_nonneg hv1_nn]
      have h2 : s.val.2.1.2 = (uv.2 : ℤ) := by rw [← congrArg Prod.snd heq, Int.toNat_of_nonneg hv2_nn]
      exact ⟨Prod.ext h1 h2, hng⟩
    · rintro ⟨heq, hng⟩
      refine ⟨⟨heq ▸ huv_phys, hng⟩, ?_⟩
      rw [heq]; ext <;> simp
  rw [hgroup]
  -- Expand each basepoint `uv` term into a sum over `π ∈ P_bad`!
  have hper_uv : ∀ uv ∈ pathBasepoints h 1 1 0 A B₀,
      ((kappaJHetero J V_i *
        ∑ s ∈ Finset.univ.filter (fun s : PhysState h P J A B₀ =>
            s.val.2.1 = ((uv.1 : ℤ), (uv.2 : ℤ)) ∧ ¬ isGoodPhysState P J A B₀ V_i lam Y s),
          ∑ s' : PhysState h P J A B₀,
            ‖transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s s'‖ : ℝ) : ℂ) =
      ∑ π ∈ P_bad,
        if uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ then
          (badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ) *
            ((pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2
              ((uv.1 : ℝ) / A, (uv.2 : ℝ) / B₀, (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro uv huv
    have huv_box : ((uv.1 : ℤ), (uv.2 : ℤ)) ∈ physVecsInBox h A B₀ := by
      unfold pathBasepoints at huv
      rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))] at huv
      exact (mem_physVecsInBox_of_basepoint hA hB₀).mpr ⟨huv.1, huv.2.1, huv.2.2.1⟩
    have hv : IsPhysical h ((uv.1 : ℤ), (uv.2 : ℤ)) := by
      unfold physVecsInBox at huv_box; exact (Finset.mem_filter.mp huv_box).2
    let v : Vec2 := ((uv.1 : ℤ), (uv.2 : ℤ))
    let B : ReflectedBasis h := mkReflectedBasis h v hv
    have hbase := (mem_physVecsInBox_of_basepoint hA hB₀).mp huv_box
    have hB_wr : B.wr = (w_r h uv.1 uv.2 : ℤ) := (lemmaP_reflectedBasis_eq hbase.1 B rfl).1
    have hB_rTilde : B.rTilde = (w_r h uv.1 uv.2 : ℝ) / (uv.1 : ℝ) := by
      unfold ReflectedBasis.rTilde; rw [hB_wr]; rfl
    set s_uv : ℝ := (uv.1 : ℝ) / A
    set t0_uv : ℝ := (uv.2 : ℝ) / B₀
    set κ_v : (ZMod h)ˣ := (vecClass_isUnit hv).unit
    have hκ_val : (κ_v : ZMod h) = vecClass h B.v₀ B.hv₀ := rfl
    have hGplus_inj : Function.Injective B.Gplus.apply := fun w₁ w₂ heq => by
      have h1 : B.Gplus.apply (w₁.1 - w₂.1, w₁.2 - w₂.2) = (0, 0) := by
        unfold Basis2.apply at heq ⊢
        have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
        dsimp only at hx hy; ext <;> dsimp only <;> linarith
      have hdet1 := B.Gplus.det2_apply (w₁.1 - w₂.1, w₁.2 - w₂.2) (0, 1)
      have hdet2 := B.Gplus.det2_apply (1, 0) (w₁.1 - w₂.1, w₁.2 - w₂.2)
      rw [h1, B.Gplus_det] at hdet1 hdet2
      unfold det2 at hdet1 hdet2; dsimp only at hdet1 hdet2
      have hne : (h : ℤ) ≠ 0 := hhZ_pos.ne'
      have hx0 : w₁.1 - w₂.1 = 0 := (mul_eq_zero.mp (by linarith : (h : ℤ) * (w₁.1 - w₂.1) = 0)).resolve_left hne
      have hy0 : w₁.2 - w₂.2 = 0 := (mul_eq_zero.mp (by linarith : (h : ℤ) * (w₁.2 - w₂.2) = 0)).resolve_left hne
      ext <;> linarith
    have hB_box_iff : ∀ w : Vec2,
        (IsLatticePrimitive h (κ_v : ZMod h) (B.Gplus.apply w) ∧ B.Gplus.apply w ∈ physBox A B₀) ↔
        isRelVecActive s_uv t0_uv B.rTilde α_h w := by
      intro w
      rw [hκ_val, B.isLatticePrimitive_Gplus_iff, mem_physBox_iff]
      have h1 : ((B.Gplus.apply w).1 : ℝ) = A * (s_uv * tauPlusR B.rTilde w) := by
        rw [B.Gplus_fst_real]; dsimp only [s_uv, ReflectedBasis.tauPlus, ReflectedBasis.rPlus, tauPlusR, B, mkReflectedBasis, v]
        push_cast; field_simp [hA_pos.ne']
      have h2 : ((B.Gplus.apply w).2 : ℝ) = B₀ * (t0_uv * tauPlusR B.rTilde w + α_h * ((w.2 : ℝ) / s_uv)) := by
        rw [B.Gplus_snd_real]
        have hv1_ne : (uv.1 : ℝ) ≠ 0 := by exact_mod_cast (show uv.1 ≠ 0 by linarith [hbase.1.1])
        dsimp only [s_uv, t0_uv, α_h, ReflectedBasis.tauPlus, ReflectedBasis.rPlus, tauPlusR, B, mkReflectedBasis, v]
        push_cast; field_simp [hA_pos.ne', hB₀_pos.ne', hv1_ne]
      rw [h1, h2]; unfold isRelVecActive
      refine and_congr_right fun _ => ⟨fun ⟨a1, a2, b1, b2⟩ => ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩,
        fun ⟨a1, a2, b1, b2⟩ => ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩⟩
    have he1_act : isRelVecActive s_uv t0_uv B.rTilde α_h (1, 0) := by
      unfold isRelVecActive tauPlusR
      refine ⟨by unfold IsPrimitive; decide, ?_, ?_, ?_, ?_⟩ <;> simp [hbase.2.1.1, hbase.2.1.2, hbase.2.2.1, hbase.2.2.2]
    let toRel : Vec2 → Vec2 := fun u =>
      if hu : u ∈ classLattice h (vecClass h B.v₀ B.hv₀) then
        (B.exists_Gplus_eq_of_mem_classLattice hu).choose
      else (0, 0)
    have htoRel_spec : ∀ {u : Vec2}, u ∈ classLattice h (vecClass h B.v₀ B.hv₀) →
        B.Gplus.apply (toRel u) = u := fun hu => by
      dsimp only [toRel]; rw [dite_eq_left hu]; exact (B.exists_Gplus_eq_of_mem_classLattice hu).choose_spec.1
    have htoRel_Gplus : ∀ w : Vec2, toRel (B.Gplus.apply w) = w := fun w =>
      hGplus_inj (htoRel_spec (B.Gplus_mem_classLattice w))
    -- Filter LHS pairs `(s, s')` to valid edges with `|det2 / (d * h)| ≤ C_psi' * Y`.
    let validEdge : PhysState h P J A B₀ × PhysState h P J A B₀ → Prop := fun p =>
      p.1.val.2.1 = v ∧ ¬ isGoodPhysState P J A B₀ V_i lam Y p.1 ∧
      p.1.val.1 = p.2.val.1 ∧ isActiveStep P p.1.val.2.2 p.2.val.2.2 ∧
      (let d := tupleProd (fun i => (p.1.val.2.2 i).erase (leftPrime (p.1.val.2.2 i) (p.2.val.2.2 i)))
       D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 p.1.val.2.1 p.2.val.2.1 ∧
       |((det2 p.1.val.2.1 p.2.val.2.1 / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ)| ≤ C_psi' * Y)
    have hLHS_filt :
        kappaJHetero J V_i *
          ∑ s ∈ Finset.univ.filter (fun s : PhysState h P J A B₀ =>
              s.val.2.1 = v ∧ ¬ isGoodPhysState P J A B₀ V_i lam Y s),
            ∑ s' : PhysState h P J A B₀,
              ‖transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ s s'‖ =
        ∑ p ∈ (Finset.univ : Finset (PhysState h P J A B₀ × PhysState h P J A B₀)).filter validEdge,
          kappaJHetero J V_i * ‖transferKernelD h P J A B₀ V_i L_val A₀ Y D η_Y ψ₁ p.1 p.2‖ := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s.val.2.1 = v ∧ ¬ isGoodPhysState P J A B₀ V_i lam Y s
      · rw [ite_eq_left hs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        by_cases he : validEdge (s, s')
        · rw [ite_eq_left he]
        · rw [ite_eq_right he]
          rw [transferKernelD_eq_single_step]
          set d := tupleProd (fun i => (s.val.2.2 i).erase (leftPrime (s.val.2.2 i) (s'.val.2.2 i)))
          by_cases hcond : s.val.1 = s'.val.1 ∧ isActiveStep P s.val.2.2 s'.val.2.2 ∧
              D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 s.val.2.1 s'.val.2.1
          · rw [ite_eq_left hcond]
            have hgt : C_psi * Y < |((det2 s.val.2.1 s'.val.2.1 / ((d : ℤ) * (h : ℤ)) : ℤ) : ℝ)| := by
              by_contra hle; push Not at hle
              exact he ⟨hs.1, hs.2, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2,
                hle.trans (mul_le_mul_of_nonneg_right hC_psi_le hY.le)⟩
            rw [H_min_eq_zero_of_abs_gt hY hψ_supp hgt, mul_zero, norm_zero, mul_zero]
          · rw [ite_eq_right hcond, norm_zero, mul_zero]
      · rw [ite_eq_right hs]
        symm
        exact Finset.sum_eq_zero fun s' _ => ite_eq_right (fun he => hs ⟨he.1, he.2.1⟩)
    -- Rewrite RHS into a filtered sum over `P_bad`.
    have hRHS_filt :
        (∑ π ∈ P_bad,
          if uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ then
            (badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ) *
              ((pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (s_uv, t0_uv, B.rTilde) : ℝ) : ℂ)
          else 0) =
        ((∑ π ∈ P_bad.filter (fun π =>
            uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ ∧
            isRelVecActive s_uv t0_uv B.rTilde α_h (π.1 1) ∧
            ¬ isGoodPhase P V_i lam Y (π.2 0) (rhoRatio (π.1 0) (bezoutComp (π.1 0)) B.rTilde)),
          badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hpr := mem_badStepWalks_props hY hD hC_psi'_nn hP_prime hπ
      unfold pathIndGeneral; dsimp only
      have hcond_iff :
          (∀ t : Fin (Nat.succ 0 + 1), isRelVecActive s_uv t0_uv B.rTilde α_h (π.1 t) ∧
            match (![some false, none] : Fin 2 → Option Bool) t with
            | none => True
            | some true => isGoodPhase P V_i lam Y (π.2 t) (rhoRatio (π.1 t) (bezoutComp (π.1 t)) B.rTilde)
            | some false => ¬ isGoodPhase P V_i lam Y (π.2 t) (rhoRatio (π.1 t) (bezoutComp (π.1 t)) B.rTilde)) ↔
          (isRelVecActive s_uv t0_uv B.rTilde α_h (π.1 1) ∧
            ¬ isGoodPhase P V_i lam Y (π.2 0) (rhoRatio (π.1 0) (bezoutComp (π.1 0)) B.rTilde)) := by
        constructor
        · intro H; exact ⟨(H 1).1, (H 0).2⟩
        · rintro ⟨hact1, hng0⟩ t
          fin_cases t
          · exact ⟨hpr.1.symm ▸ he1_act, hng0⟩
          · exact ⟨hact1, trivial⟩
      by_cases h1 : uv ∈ pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀
      · rw [ite_eq_left h1]
        split_ifs with hP h12 h12'
        · rw [Complex.ofReal_one, mul_one]
        · exact absurd ⟨h1, hcond_iff.mp hP⟩ h12
        · exact absurd (hcond_iff.mpr h12'.2) hP
        · rw [Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
    rw [← hB_rTilde, hRHS_filt, hLHS_filt]; congr 1
    -- Biject `univ.filter validEdge` with `P_bad.filter (...)`!
    refine Finset.sum_bij (fun p _ => (![((1 : ℤ), (0 : ℤ)), toRel p.2.val.2.1], ![p.1.val.2.2, p.2.val.2.2]))
      ?_ ?_ ?_ ?_
    · intro p hp
      have he : validEdge p := (Finset.mem_filter.mp hp).2
      have hκ1 : p.1.val.1 = κ_v := by
        have hphys : IsPhysical h p.1.val.2.1 := he.1.symm ▸ hv
        have := physState_class_eq_of_isPhysical p.1 hphys
        apply Units.ext; rw [this]; simp only [IsUnit.unit_spec, κ_v]; unfold vecClass; rw [he.1]
      have hκ2 : p.2.val.1 = κ_v := he.2.2.1.symm.trans hκ1
      have hlat2 : p.2.val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
        have h := (Finset.mem_filter.mp p.2.property).2.1.1; rwa [hκ2, hκ_val] at h
      set w' := toRel p.2.val.2.1
      have hw'_eq : B.Gplus.apply w' = p.2.val.2.1 := htoRel_spec hlat2
      have hw'_act : isRelVecActive s_uv t0_uv B.rTilde α_h w' := by
        rw [← hB_box_iff, hw'_eq, ← hκ2]
        exact ⟨(Finset.mem_filter.mp p.2.property).2.1,
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.2.property).1).2).1⟩
      have hdet_eq : det2 v p.2.val.2.1 = (h : ℤ) * w'.2 := by
        have hv_eq : v = B.Gplus.apply (1, 0) := B.Gplus_e1.symm
        conv_lhs => rw [hv_eq, ← hw'_eq]
        rw [B.Gplus.det2_apply, B.Gplus_det]; unfold det2; dsimp only; ring
      set b_vec : Fin k → ℕ := fun i => leftPrime (p.1.val.2.2 i) (p.2.val.2.2 i)
      set a_vec : Fin k → ℕ := fun i => enteredPrime (p.1.val.2.2 i) (p.2.val.2.2 i)
      set d_t : Fin k → Finset ℕ := fun i => (p.1.val.2.2 i).erase (b_vec i)
      set d : ℕ := tupleProd d_t
      have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD he.2.2.2.2.1
      have hdiv_d : (d : ℤ) ∣ w'.2 := by
        have hdvd := he.2.2.2.2.2.2.1; rw [he.1, hdet_eq, mul_comm (d : ℤ) (h : ℤ)] at hdvd
        exact (mul_dvd_mul_iff_left hhZ_pos.ne').mp hdvd
      set t_tilde : ℤ := w'.2 / (d : ℤ)
      have hw2_eq : w'.2 = (d : ℤ) * t_tilde := (Int.mul_ediv_cancel' hdiv_d).symm
      have ht_eq : det2 p.1.val.2.1 p.2.val.2.1 / ((d : ℤ) * (h : ℤ)) = t_tilde := by
        rw [he.1, hdet_eq, mul_comm (d : ℤ) (h : ℤ), Int.mul_ediv_mul_of_pos _ _ hhZ_pos]
      have ht_mem : t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋) := by
        have habs : |(t_tilde : ℝ)| ≤ C_psi' * Y := ht_eq ▸ he.2.2.2.2.2.2.2
        rw [abs_le] at habs
        refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr habs.2⟩
        have hneg : (-t_tilde : ℤ) ≤ ⌊C_psi' * Y⌋ := Int.le_floor.mpr (by push_cast; linarith [habs.1])
        omega
      have hw1_mem : w'.1 ∈ (Finset.Icc (-|w'.2| - 16) (|w'.2| + 16)).filter (fun w1 => IsPrimitive (w1, w'.2)) := by
        have htau := isRelVecActive_tau_bounds hbase.2.1.1 hbase.2.1.2 hw'_act
        have hr := B.rTilde_mem_Ioo
        have hw1_abs : |(w'.1 : ℝ)| ≤ |(w'.2 : ℝ)| + 16 := by
          unfold tauPlusR at htau
          have hmul : |(1 - B.rTilde) * (w'.2 : ℝ)| ≤ |(w'.2 : ℝ)| := by
            rw [abs_mul, abs_of_pos (by linarith [hr.2])]
            exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hr.1])
          have htri := abs_sub ((w'.1 : ℝ) + (1 - B.rTilde) * (w'.2 : ℝ)) ((1 - B.rTilde) * (w'.2 : ℝ))
          have hrew : (w'.1 : ℝ) + (1 - B.rTilde) * (w'.2 : ℝ) - (1 - B.rTilde) * (w'.2 : ℝ) = (w'.1 : ℝ) := by ring
          have htau_pos : 0 < (w'.1 : ℝ) + (1 - B.rTilde) * (w'.2 : ℝ) := by linarith [htau.1]
          rw [hrew, abs_of_pos htau_pos] at htri
          linarith [htau.2]
        have hI : -|w'.2| - 16 ≤ w'.1 ∧ w'.1 ≤ |w'.2| + 16 := by
          have hR := abs_le.mp hw1_abs
          have hL : ((-|w'.2| - 16 : ℤ) : ℝ) ≤ (w'.1 : ℝ) := by push_cast; linarith
          have hU : (w'.1 : ℝ) ≤ ((|w'.2| + 16 : ℤ) : ℝ) := by push_cast; linarith
          exact ⟨Int.cast_le.mp hL, Int.cast_le.mp hU⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hI, hw'_act.1⟩
      have hc0_act : p.1.val.2.2 ∈ activeTuples P J :=
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp p.1.property).1).2).2
      have hmemP : (![((1 : ℤ), (0 : ℤ)), w'], ![p.1.val.2.2, p.2.val.2.2]) ∈ P_bad := by
        unfold P_bad badStepWalks
        refine Finset.mem_biUnion.mpr ⟨p.1.val.2.2, hc0_act, Finset.mem_biUnion.mpr ⟨b_vec,
          Fintype.mem_piFinset.mpr fun i => (he.2.2.2.1 i).1, ?_⟩⟩
        dsimp only
        rw [ite_eq_left ⟨he.2.2.2.2.1, he.2.2.2.2.2.1⟩]
        refine Finset.mem_biUnion.mpr ⟨t_tilde, ht_mem, Finset.mem_biUnion.mpr ⟨w'.1,
          (show ((tupleProd (fun i => (p.1.val.2.2 i).erase (b_vec i)) : ℤ) * t_tilde) = w'.2 from hw2_eq.symm).symm ▸ hw1_mem,
          Finset.mem_image.mpr ⟨a_vec, Fintype.mem_piFinset.mpr fun i => (he.2.2.2.1 i).2.1, ?_⟩⟩⟩
        refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
        · fin_cases t
          · rfl
          · exact Prod.ext rfl hw2_eq.symm
        · fin_cases t
          · rfl
          · exact funext fun i => (he.2.2.2.1 i).2.2.symm
      have hpr := mem_badStepWalks_props hY hD hC_psi'_nn hP_prime hmemP
      have hdiv_all : ∀ t : Fin 2, ((tupleProd (![p.1.val.2.2, p.2.val.2.2] t) : ℕ) : ℤ) ∣
          (B.Gplus.apply (![((1 : ℤ), (0 : ℤ)), w'] t)).1 := by
        intro t; fin_cases t
        · change ((tupleProd p.1.val.2.2 : ℕ) : ℤ) ∣ (B.Gplus.apply (1, 0)).1
          rw [B.Gplus_e1]
          change ((tupleProd p.1.val.2.2 : ℕ) : ℤ) ∣ v.1
          rw [← he.1]
          exact (Finset.mem_filter.mp p.1.property).2.2
        · change ((tupleProd p.2.val.2.2 : ℕ) : ℤ) ∣ (B.Gplus.apply w').1
          rw [hw'_eq]
          exact (Finset.mem_filter.mp p.2.property).2.2
      have hbase_mem : uv ∈ pathBasepoints h (pathS0 ![((1 : ℤ), (0 : ℤ)), w'] ![p.1.val.2.2, p.2.val.2.2])
          (pathS2 ![((1 : ℤ), (0 : ℤ)), w'] ![p.1.val.2.2, p.2.val.2.2])
          (pathLCrt ![((1 : ℤ), (0 : ℤ)), w'] ![p.1.val.2.2, p.2.val.2.2]) A B₀ :=
        (mem_pathBasepoints_iff_divisible hA hB₀ hP_prime hP_disj hP_cop hpr.2.1
          (fun t i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hpr.2.2.1 t) i)).1)
          hpr.2.2.2.2.2.2 huv_box).mpr hdiv_all
      have hng0 : ¬ isGoodPhase P V_i lam Y p.1.val.2.2 (rhoRatio (1, 0) (bezoutComp (1, 0)) B.rTilde) := by
        intro hg; apply he.2.1
        have hprim0 : IsPrimitive ((1 : ℤ), (0 : ℤ)) := by unfold IsPrimitive; decide
        exact (isGoodPhysState_Gplus_iff P J A B₀ V_i lam Y B hprim0 (det2_bezoutComp hprim0)
          (by unfold tauPlusR; norm_num) p.1 (by rw [hκ1, hκ_val]) (by rw [he.1, B.Gplus_e1]; rfl)).mpr hg
      exact Finset.mem_filter.mpr ⟨hmemP, hbase_mem, hw'_act, hng0⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have he₁ := (Finset.mem_filter.mp hp₁).2
      have he₂ := (Finset.mem_filter.mp hp₂).2
      have hw_eq : toRel p₁.2.val.2.1 = toRel p₂.2.val.2.1 := congrFun (congrArg Prod.fst heq) 1
      have hc0_eq : p₁.1.val.2.2 = p₂.1.val.2.2 := congrFun (congrArg Prod.snd heq) 0
      have hc1_eq : p₁.2.val.2.2 = p₂.2.val.2.2 := congrFun (congrArg Prod.snd heq) 1
      have hκ1 : p₁.1.val.1 = κ_v := by
        have := physState_class_eq_of_isPhysical p₁.1 (he₁.1.symm ▸ hv)
        apply Units.ext; rw [this]; simp only [IsUnit.unit_spec, κ_v]; unfold vecClass; rw [he₁.1]
      have hκ2 : p₂.1.val.1 = κ_v := by
        have := physState_class_eq_of_isPhysical p₂.1 (he₂.1.symm ▸ hv)
        apply Units.ext; rw [this]; simp only [IsUnit.unit_spec, κ_v]; unfold vecClass; rw [he₂.1]
      have hlat1 : p₁.2.val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
        have h := (Finset.mem_filter.mp p₁.2.property).2.1.1; rwa [← he₁.2.2.1, hκ1, hκ_val] at h
      have hlat2 : p₂.2.val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
        have h := (Finset.mem_filter.mp p₂.2.property).2.1.1; rwa [← he₂.2.2.1, hκ2, hκ_val] at h
      have hu2_eq : p₁.2.val.2.1 = p₂.2.val.2.1 := by
        rw [← htoRel_spec hlat1, ← htoRel_spec hlat2, hw_eq]
      exact Prod.ext
        (Subtype.ext (Prod.ext (hκ1.trans hκ2.symm) (Prod.ext (he₁.1.trans he₂.1.symm) hc0_eq)))
        (Subtype.ext (Prod.ext ((he₁.2.2.1.symm.trans hκ1).trans (he₂.2.2.1.symm.trans hκ2).symm)
          (Prod.ext hu2_eq hc1_eq)))
    · intro π hπ
      rcases Finset.mem_filter.mp hπ with ⟨hmemP, hbase_mem, hact1, hng0⟩
      have hpr := mem_badStepWalks_props hY hD hC_psi'_nn hP_prime hmemP
      have hdiv := (mem_pathBasepoints_iff_divisible hA hB₀ hP_prime hP_disj hP_cop hpr.2.1
        (fun t i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hpr.2.2.1 t) i)).1)
        hpr.2.2.2.2.2.2 huv_box).mp hbase_mem
      have hmem0 : (κ_v, v, π.2 0) ∈ physStateFinset h P J A B₀ := by
        unfold physStateFinset
        have hbox := (hB_box_iff (1, 0)).mpr he1_act
        rw [B.Gplus_e1] at hbox
        have hd0 := hdiv 0; rw [hpr.1, B.Gplus_e1] at hd0
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨hbox.2, hpr.2.2.1 0⟩⟩, hbox.1, hd0⟩
      have hmem1 : (κ_v, B.Gplus.apply (π.1 1), π.2 1) ∈ physStateFinset h P J A B₀ := by
        unfold physStateFinset
        have hbox := (hB_box_iff (π.1 1)).mpr hact1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨hbox.2, hpr.2.2.1 1⟩⟩, hbox.1, hdiv 1⟩
      let s0 : PhysState h P J A B₀ := ⟨(κ_v, v, π.2 0), hmem0⟩
      let s1 : PhysState h P J A B₀ := ⟨(κ_v, B.Gplus.apply (π.1 1), π.2 1), hmem1⟩
      have hng_s0 : ¬ isGoodPhysState P J A B₀ V_i lam Y s0 := by
        intro hg; apply hng0
        have hprim0 : IsPrimitive ((1 : ℤ), (0 : ℤ)) := by unfold IsPrimitive; decide
        have := (isGoodPhysState_Gplus_iff P J A B₀ V_i lam Y B hprim0 (det2_bezoutComp hprim0)
          (by unfold tauPlusR; norm_num) s0 hκ_val B.Gplus_e1.symm).mp hg
        rwa [hpr.1]
      have hdet_eq : det2 v (B.Gplus.apply (π.1 1)) = (h : ℤ) * det2 (π.1 0) (π.1 1) := by
        have hv_eq : v = B.Gplus.apply (π.1 0) := by rw [hpr.1, B.Gplus_e1]; rfl
        conv_lhs => rw [hv_eq]
        rw [B.Gplus.det2_apply, B.Gplus_det]
      set d := tupleProd (fun i => (π.2 0 i).erase (leftPrime (π.2 0 i) (π.2 1 i)))
      have hdvd_dh : ((d : ℤ) * (h : ℤ)) ∣ det2 v (B.Gplus.apply (π.1 1)) := by
        rw [hdet_eq, mul_comm (d : ℤ) (h : ℤ)]; exact mul_dvd_mul_left (h : ℤ) hpr.2.2.2.2.1.2.2.1
      have hdiv_eq : det2 v (B.Gplus.apply (π.1 1)) / ((d : ℤ) * (h : ℤ)) = det2 (π.1 0) (π.1 1) / (d : ℤ) := by
        rw [hdet_eq, mul_comm (d : ℤ) (h : ℤ), Int.mul_ediv_mul_of_pos _ _ hhZ_pos]
      refine ⟨(s0, s1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨rfl, hng_s0, rfl, hpr.2.2.2.1, hpr.2.2.2.2.1.1, hpr.2.2.2.2.1.2.1, hdvd_dh,
          hdiv_eq.symm ▸ hpr.2.2.2.2.1.2.2.2⟩⟩, ?_⟩
      refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
      · fin_cases t
        · exact hpr.1.symm
        · change toRel (B.Gplus.apply (π.1 1)) = π.1 1
          exact htoRel_Gplus (π.1 1)
      · fin_cases t <;> rfl
    · intro p hp
      have he := (Finset.mem_filter.mp hp).2
      rw [transferKernelD_eq_single_step]
      set d := tupleProd (fun i => (p.1.val.2.2 i).erase (leftPrime (p.1.val.2.2 i) (p.2.val.2.2 i)))
      have hcond : p.1.val.1 = p.2.val.1 ∧ isActiveStep P p.1.val.2.2 p.2.val.2.2 ∧
          D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ ((d : ℤ) * (h : ℤ)) ∣ det2 p.1.val.2.1 p.2.val.2.1 :=
        ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1⟩
      rw [ite_eq_left hcond]
      have hκ1 : p.1.val.1 = κ_v := by
        have := physState_class_eq_of_isPhysical p.1 (he.1.symm ▸ hv)
        apply Units.ext; rw [this]; simp only [IsUnit.unit_spec, κ_v]; unfold vecClass; rw [he.1]
      have hlat2 : p.2.val.2.1 ∈ classLattice h (vecClass h B.v₀ B.hv₀) := by
        have h := (Finset.mem_filter.mp p.2.property).2.1.1; rwa [← he.2.2.1, hκ1, hκ_val] at h
      have hdiv_eq : det2 p.1.val.2.1 p.2.val.2.1 / ((d : ℤ) * (h : ℤ)) =
          det2 ((1 : ℤ), (0 : ℤ)) (toRel p.2.val.2.1) / (d : ℤ) := by
        have hdet : det2 p.1.val.2.1 p.2.val.2.1 = (h : ℤ) * det2 ((1 : ℤ), (0 : ℤ)) (toRel p.2.val.2.1) := by
          have hv_eq : p.1.val.2.1 = B.Gplus.apply (1, 0) := by rw [he.1, B.Gplus_e1]; rfl
          conv_lhs => rw [hv_eq, ← htoRel_spec hlat2]
          rw [B.Gplus.det2_apply, B.Gplus_det]
        rw [hdet, mul_comm (d : ℤ) (h : ℤ), Int.mul_ediv_mul_of_pos _ _ hhZ_pos]
      have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD he.2.2.2.2.1
      have hshim_pos : (0 : ℝ) < (shimProd J : ℝ) := by exact_mod_cast shimProd_pos J
      unfold badStepWeight
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hdiv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (div_pos zero_lt_one hshim_pos),
        abs_of_pos (div_pos zero_lt_one hV_pos_prod),
        abs_of_pos (div_pos hD hd_pos)]
  rw [Finset.sum_congr rfl hper_uv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum]
  have hsub_bp : pathBasepoints h (pathS0 π.1 π.2) (pathS2 π.1 π.2) (pathLCrt π.1 π.2) A B₀ ⊆
      pathBasepoints h 1 1 0 A B₀ := by
    intro uv huv
    unfold pathBasepoints at huv ⊢
    rw [mem_basepointBoxFinset hA hB₀ Set.Subset.rfl (Set.Icc_subset_Icc_right (by norm_num))] at huv ⊢
    exact ⟨huv.1, huv.2.1, huv.2.2.1, huv.2.2.2.1, one_dvd _, Subsingleton.elim _ _⟩
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext uv; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub_bp h

/-- Total weight bound for `badStepWalks` (for `lemma21_root_average_error_one_sided`). -/
lemma sum_badStepWeight_le {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i : Fin k → ℝ}
    {L_val A₀ Y D C_psi' : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hD : 0 < D) (hC_psi' : 1 ≤ C_psi')
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hV_pos : ∀ i, 0 < V_i i)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) (hη_bdd : ∀ a, |η_Y a| ≤ 1) :
    let V : ℝ := ∏ i : Fin k, V_i i
    ∑ π ∈ badStepWalks P J C_psi' Y D, badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 ≤
      (4 * C_psi' * D * Y + 33) * (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) *
        (1 / V) * (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) := by
  intro V
  have hV_pos_prod : 0 < V := Finset.prod_pos fun i _ => hV_pos i
  have hκ_pos : 0 < kappaJHetero J V_i := kappaJHetero_pos J hV_pos
  have hbw_nn : ∀ π : (Fin 2 → Vec2) × (Fin 2 → Fin k → Finset ℕ),
      0 ≤ badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 :=
    fun π => badStepWeight_nonneg hV_pos L_val A₀ Y hD.le η_Y ψ₁ π.1 π.2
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
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
    exact_mod_cast hnat
  unfold badStepWalks
  refine (sum_biUnion_le_of_nonneg hbw_nn).trans ?_
  have hper_c₀ : ∀ c₀ ∈ activeTuples P J,
      (∑ π ∈ (Fintype.piFinset c₀).biUnion (fun b_vec =>
          if D ≤ (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) ∧
              (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) < 2 * D then
            (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
              ((Finset.Icc (-|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| - 16)
                  (|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| + 16)).filter
                (fun w1 => IsPrimitive (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde))).biUnion
                fun w1 => (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
                  (![((1 : ℤ), (0 : ℤ)), (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)],
                   ![c₀, fun i => insert (a_vec i) ((c₀ i).erase (b_vec i))])
          else ∅),
        badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2) ≤
      kappaJHetero J V_i * ((4 * C_psi' * D * Y + 33) * (1 / V) *
        (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
    intro c₀ hc₀
    have hc₀_card : ∀ i, (c₀ i).card = J i + 1 := fun i =>
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc₀ i)).2
    refine (sum_biUnion_le_of_nonneg hbw_nn).trans ?_
    have hper_b : ∀ b_vec ∈ Fintype.piFinset c₀,
        (∑ π ∈ (if D ≤ (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) ∧
                    (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) < 2 * D then
                  (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
                    ((Finset.Icc (-|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| - 16)
                        (|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| + 16)).filter
                      (fun w1 => IsPrimitive (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde))).biUnion
                      fun w1 => (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
                        (![((1 : ℤ), (0 : ℤ)), (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)],
                         ![c₀, fun i => insert (a_vec i) ((c₀ i).erase (b_vec i))])
                else ∅),
          badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2) ≤
        kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (4 * C_psi' * D * Y + 33) * (1 / V) *
          (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) := by
      intro b_vec hb
      have hb' := Fintype.mem_piFinset.mp hb
      set d_t : Fin k → Finset ℕ := fun i => (c₀ i).erase (b_vec i)
      set d : ℕ := tupleProd d_t
      split_ifs with hd_rng
      · have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hd_rng.1
        have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hDd_le1 : D / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_rng.1
        refine (sum_biUnion_le_of_nonneg hbw_nn).trans ?_
        have hper_t : ∀ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
            (∑ π ∈ (((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
                (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))).biUnion fun w1 =>
                (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
                  (![((1 : ℤ), (0 : ℤ)), (w1, (d : ℤ) * t_tilde)], ![c₀, fun i => insert (a_vec i) (d_t i)])),
              badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2) ≤
            (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33)) *
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
          intro t_tilde ht_tilde
          refine (sum_biUnion_le_of_nonneg hbw_nn).trans ?_
          have hcard_w1 : ((((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
              (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))).card : ℝ)) ≤ 4 * C_psi' * D * Y + 33 := by
            have h1 : ((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
                (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))).card ≤
                (Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).card :=
              Finset.card_filter_le _ _
            have h2 : ((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).card : ℝ) =
                2 * (|(((d : ℤ) * t_tilde : ℤ) : ℝ)|) + 33 := by
              rw [Int.card_Icc]
              have hnn : 0 ≤ |((d : ℤ) * t_tilde)| + 16 + 1 - (-|((d : ℤ) * t_tilde)| - 16) := by
                have := abs_nonneg ((d : ℤ) * t_tilde); omega
              have hZ : (((|((d : ℤ) * t_tilde)| + 16 + 1 - (-|((d : ℤ) * t_tilde)| - 16)).toNat : ℕ) : ℤ) =
                  2 * |((d : ℤ) * t_tilde)| + 33 := by rw [Int.toNat_of_nonneg hnn]; ring
              have hR : ((((|((d : ℤ) * t_tilde)| + 16 + 1 - (-|((d : ℤ) * t_tilde)| - 16)).toNat : ℕ) : ℤ) : ℝ) =
                  ((2 * |((d : ℤ) * t_tilde)| + 33 : ℤ) : ℝ) := by exact_mod_cast hZ
              simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat] using hR
            have ht_abs : |(t_tilde : ℝ)| ≤ C_psi' * Y := by
              have hI := Finset.mem_Icc.mp ht_tilde
              have hfl : ((⌊C_psi' * Y⌋ : ℤ) : ℝ) ≤ C_psi' * Y := Int.floor_le _
              have hL : -((⌊C_psi' * Y⌋ : ℤ) : ℝ) ≤ (t_tilde : ℝ) := by exact_mod_cast hI.1
              have hR : (t_tilde : ℝ) ≤ ((⌊C_psi' * Y⌋ : ℤ) : ℝ) := by exact_mod_cast hI.2
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hw2_le : |(((d : ℤ) * t_tilde : ℤ) : ℝ)| ≤ 2 * C_psi' * D * Y := by
              rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hd_pos]
              calc (d : ℝ) * |(t_tilde : ℝ)| ≤ (2 * D) * (C_psi' * Y) :=
                    mul_le_mul hd_rng.2.le ht_abs (abs_nonneg _) (by positivity)
                _ = 2 * C_psi' * D * Y := by ring
            have h1R : ((((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
                (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))).card : ℝ)) ≤
                ((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).card : ℝ) := by
              exact_mod_cast h1
            linarith
          have hper_w1 : ∀ w1 ∈ (Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
              (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde)),
              (∑ π ∈ (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image
                  (fun a_vec => (![((1 : ℤ), (0 : ℤ)), (w1, (d : ℤ) * t_tilde)],
                    ![c₀, fun i => insert (a_vec i) (d_t i)])),
                badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2) ≤
              (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V)) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
            intro w1 _
            refine (sum_image_le_of_nonneg hbw_nn).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a_vec ha => ?_
            have ha' := Fintype.mem_piFinset.mp ha
            set c' : Fin k → Finset ℕ := fun i => insert (a_vec i) (d_t i)
            have hba_pt : ∀ i, leftPrime (c₀ i) (c' i) = b_vec i ∧ enteredPrime (c₀ i) (c' i) = a_vec i := by
              intro i
              have ha_not : a_vec i ∉ c₀ i := (Finset.mem_sdiff.mp (ha' i)).2
              have hne : a_vec i ≠ b_vec i := fun h => ha_not (h ▸ hb' i)
              have hs1 : c₀ i \ c' i = {b_vec i} := by
                ext q; simp only [c', d_t, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨hq, hnot⟩; by_contra hqb; exact hnot (Or.inr ⟨hqb, hq⟩)
                · rintro rfl; exact ⟨hb' i, by rintro (h | ⟨h, _⟩); exact hne h.symm; exact h rfl⟩
              have hs2 : c' i \ c₀ i = {a_vec i} := by
                ext q; simp only [c', d_t, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨rfl | ⟨_, hq⟩, hnot⟩; rfl; exact absurd hq hnot
                · rintro rfl; exact ⟨Or.inl rfl, ha_not⟩
              unfold leftPrime enteredPrime; rw [hs1, hs2]; simp
            unfold badStepWeight
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            simp only [fun i => (hba_pt i).1, fun i => (hba_pt i).2]
            have hdiv : det2 ((1 : ℤ), (0 : ℤ)) (w1, (d : ℤ) * t_tilde) / (d : ℤ) = t_tilde := by
              unfold det2; dsimp only; rw [show (1 : ℤ) * ((d : ℤ) * t_tilde) - 0 * w1 = (d : ℤ) * t_tilde by ring,
                Int.mul_ediv_cancel_left t_tilde hdZ_ne]
            rw [hdiv]
            have hη : |η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)| ≤ 1 :=
              (mul_le_mul (hη_bdd _) (hη_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hfac : (D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) ≤ 1 :=
              (mul_le_mul hDd_le1 hη (by positivity) zero_le_one).trans_eq (one_mul 1)
            have hpref_nn : 0 ≤ kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) :=
              mul_nonneg (mul_nonneg hκ_pos.le (div_nonneg zero_le_one (Nat.cast_nonneg _)))
                (div_nonneg zero_le_one hV_pos_prod.le)
            calc kappaJHetero J V_i *
                    (1 / (shimProd J : ℝ) * (1 / V) * (D / (d : ℝ)) *
                      (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖)
                = (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V)) *
                    ((D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|)) *
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by ring
              _ ≤ (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V)) * 1 *
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hpref_nn) (norm_nonneg _)
              _ = _ := by ring
          have hpref_nn : 0 ≤ kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) :=
            mul_nonneg (mul_nonneg hκ_pos.le (div_nonneg zero_le_one (Nat.cast_nonneg _)))
              (div_nonneg zero_le_one hV_pos_prod.le)
          calc ∑ w1 ∈ _, _
              ≤ ∑ _w1 ∈ _, (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V)) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                Finset.sum_le_sum hper_w1
            _ = ((((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
                  (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))).card : ℝ)) *
                  ((kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V)) *
                    ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * C_psi' * D * Y + 33) *
                  ((kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V)) *
                    ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) :=
                mul_le_mul_of_nonneg_right hcard_w1 (mul_nonneg hpref_nn (Finset.sum_nonneg fun _ _ => norm_nonneg _))
            _ = _ := by ring
        have hpref_nn : 0 ≤ kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33) :=
          mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le (div_nonneg zero_le_one (Nat.cast_nonneg _)))
            (div_nonneg zero_le_one hV_pos_prod.le)) (by positivity)
        calc ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋), _
            ≤ ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
                (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33)) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
              Finset.sum_le_sum hper_t
          _ = (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33)) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                  ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33)) *
                ∑ _a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i), (1 + 12 * C_psi' * L_val ^ (3 * A₀)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a_vec _ =>
                sum_norm_H_min_Icc_le hL hA₀ hY hC_psi' hsep hψ_bdd _ _) hpref_nn
          _ = (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33)) *
                (((Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).card : ℝ) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (1 / V) * (4 * C_psi' * D * Y + 33)) *
                ((∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hpref_nn
              rw [Fintype.card_piFinset, Nat.cast_prod]
              exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
                fun i _ => by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
          _ = _ := by ring
      · rw [Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ_pos.le
          (div_nonneg zero_le_one (Nat.cast_nonneg _))) (by positivity))
          (div_nonneg zero_le_one hV_pos_prod.le)) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
    have hcard_b : ((Fintype.piFinset c₀).card : ℝ) = (shimProd J : ℝ) := by
      rw [Fintype.card_piFinset]; unfold shimProd; push_cast
      exact Finset.prod_congr rfl fun i _ => by exact_mod_cast hc₀_card i
    have hshim_ne : (shimProd J : ℝ) ≠ 0 := by exact_mod_cast (shimProd_pos J).ne'
    calc ∑ b_vec ∈ Fintype.piFinset c₀, _
        ≤ ∑ _b_vec ∈ Fintype.piFinset c₀,
            (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (4 * C_psi' * D * Y + 33) * (1 / V) *
              (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := Finset.sum_le_sum hper_b
      _ = (shimProd J : ℝ) * (kappaJHetero J V_i * (1 / (shimProd J : ℝ)) * (4 * C_psi' * D * Y + 33) * (1 / V) *
            (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_b]
      _ = kappaJHetero J V_i * ((4 * C_psi' * D * Y + 33) * (1 / V) *
            (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
            have h1 : (shimProd J : ℝ) * (1 / (shimProd J : ℝ)) = 1 := mul_one_div_cancel hshim_ne
            calc _ = ((shimProd J : ℝ) * (1 / (shimProd J : ℝ))) *
                      (kappaJHetero J V_i * ((4 * C_psi' * D * Y + 33) * (1 / V) *
                        (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀)))) := by ring
              _ = _ := by rw [h1, one_mul]
  have htail_nn : 0 ≤ (4 * C_psi' * D * Y + 33) * (1 / V) *
      (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg zero_le_one hV_pos_prod.le))
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) (by positivity)
  calc ∑ c₀ ∈ activeTuples P J, _
      ≤ ∑ _c₀ ∈ activeTuples P J,
          kappaJHetero J V_i * ((4 * C_psi' * D * Y + 33) * (1 / V) *
            (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := Finset.sum_le_sum hper_c₀
    _ = (kappaJHetero J V_i * ((activeTuples P J).card : ℝ)) *
          ((4 * C_psi' * D * Y + 33) * (1 / V) *
            (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) *
          ((4 * C_psi' * D * Y + 33) * (1 / V) *
            (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) :=
          mul_le_mul_of_nonneg_right hinit_le htail_nn
    _ = _ := by ring

/-- **Sharp Triple-Integral Main-Term Bound for `badStepWalks`**:
for each fixed `z ∈ [0, 1]`, at most `17` integers `w1` satisfy `1/16 ≤ w1 + (1 - z) * w2 ≤ 16`;
summing `t_tilde` cancels `Y`, summing `a_vec` against `primeWeight` gives `≤ 1`, summing `b_vec`
gives `≤ 1`, integrating `z` on `¬ isGoodPhase (1 - z)` applies `volume_not_isGoodPhase_le`,
and summing `c₀` against `κ_J * ∏ 1 / (p + 1)` gives `≤ 1`! -/
lemma integral_badStepWalks_le {k : ℕ} (hk : 0 < k)
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {V_i lam c_win : Fin k → ℝ}
    {L_val A₀ Y D α_h C_psi' c_max r_sep : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hD : 0 < D) (hC_psi' : 1 ≤ C_psi')
    (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hc_max : 0 ≤ c_max) (hr_sep : 1 + (8 / 3 : ℝ) * c_max < r_sep)
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_ne : ∀ i, (P i).Nonempty)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_ge : ∀ i : Fin k, lam ⟨0, hk⟩ ≤ lam i)
    (hc_nn : ∀ i, 0 ≤ c_win i) (hc_le : ∀ i, c_win i ≤ c_max)
    (hgeom : ∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩)
    (hP_card : ∀ i, ((P i).card : ℝ) ≤ Real.exp (c_win i * lam i)) :
    let γ_sep : ℝ := 3 / 4 - 2 * c_max / (r_sep - 1)
    let lam₁ : ℝ := lam ⟨0, hk⟩
    ∑ π ∈ badStepWalks P J C_psi' Y D,
        badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
          (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
          (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
            pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z)) ≤
      15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) *
        (2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
          (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)) := by
  intro γ_sep lam₁
  have hY_pos : 0 < Y := by linarith
  have hV_pos_prod : 0 < ∏ i : Fin k, V_i i := Finset.prod_pos fun i _ => hV_pos i
  have hκ_pos : 0 < kappaJHetero J V_i := kappaJHetero_pos J hV_pos
  set M_fail : ℝ := 2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
    (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam₁)
  have hM_fail_nn : 0 ≤ M_fail := by dsimp only [M_fail]; positivity
  -- Helper: measurability of `{r | ¬ isGoodPhase ... (1 - r)}` and integral bound `≤ M_fail`.
  have hgood_meas : ∀ c₀ : Fin k → Finset ℕ,
      MeasurableSet {z : ℝ | ¬ isGoodPhase P V_i lam Y c₀ (1 - z)} := fun c₀ => by
    have hm := measurableSet_isGoodPhase_rhoRatio P V_i lam hY_pos.le (1, 0) (bezoutComp (1, 0)) c₀
    have heq : {z : ℝ | ¬ isGoodPhase P V_i lam Y c₀ (1 - z)} =
        {z : ℝ | isGoodPhase P V_i lam Y c₀ (rhoRatio (1, 0) (bezoutComp (1, 0)) z)}ᶜ := by
      ext z; simp [isGoodPhase_rhoRatio_e1_iff]
    rw [heq]; exact hm.compl
  have hint_fail_le : ∀ c₀ ∈ activeTuples P J,
      (∫ z in (0 : ℝ)..1, if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) then (1 : ℝ) else 0) ≤ M_fail := by
    intro c₀ hc₀
    have hc₀_sub : ∀ i, c₀ i ⊆ P i := fun i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc₀ i)).1
    have hc₀_card : ∀ i, (c₀ i).card = J i + 1 := fun i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc₀ i)).2
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) (d := 1)
      (fun r : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ r then (1 : ℝ) else 0)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, intervalIntegral.integral_of_le zero_le_one]
    set S : Set ℝ := {r : ℝ | ¬ isGoodPhase P V_i lam Y c₀ r}
    have hS_meas : MeasurableSet S := by
      have h1 : S = (fun r : ℝ => 1 - r) ⁻¹' {z : ℝ | ¬ isGoodPhase P V_i lam Y c₀ (1 - z)} := by
        ext r; simp [S]
      rw [h1]; exact (measurable_const.sub measurable_id) (hgood_meas c₀)
    have hind_eq : (fun r : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ r then (1 : ℝ) else 0) =
        S.indicator (fun _ => (1 : ℝ)) := by ext r; unfold Set.indicator; simp [S]
    rw [hind_eq, MeasureTheory.integral_indicator hS_meas, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply hS_meas]
    have hae : (S ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Set.Ico (0 : ℝ) 1 ∩ S : Set ℝ) := by
      have h1 : (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ico (0 : ℝ) 1 :=
        MeasureTheory.Ioo_ae_eq_Ioc.symm.trans MeasureTheory.Ioo_ae_eq_Ico
      filter_upwards [h1] with r hr
      simp only [Set.mem_inter_iff, eq_iff_iff] at hr ⊢
      exact ⟨fun ⟨hs, hI⟩ => ⟨hr.mp hI, hs⟩, fun ⟨hI, hs⟩ => ⟨hs, hr.mpr hI⟩⟩
    rw [MeasureTheory.measure_congr hae]
    have hvol := (volume_not_isGoodPhase_le hk hY_pos hc_max hr_sep hP_prime hP_ne hV_pos
      hc₀_sub hc₀_card hlam_nn hlam_ge hc_nn hc_le hgeom hP_card).2
    have hset_eq : {r ∈ Set.Ico (0 : ℝ) 1 | ¬ isGoodPhase P V_i lam Y c₀ r} = Set.Ico (0 : ℝ) 1 ∩ S := rfl
    rw [hset_eq] at hvol
    exact ENNReal.toReal_le_of_le_ofReal hM_fail_nn hvol
  -- Nonnegativity of each summand on `badStepWalks`.
  have hterm_nn : ∀ π : (Fin 2 → Vec2) × (Fin 2 → Fin k → Finset ℕ),
      0 ≤ badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
            (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
            (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
              pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z)) := by
    intro π
    have hbw := badStepWeight_nonneg (J := J) hV_pos L_val A₀ Y hD.le η_Y ψ₁ π.1 π.2
    have heul : 0 ≤ ∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hind := (pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h ![some false, none] π.1 π.2).2
    have hint_nn : 0 ≤ ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
        pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z) :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
        intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
          intervalIntegral.integral_nonneg zero_le_one fun z _ => (hind _).1
    exact mul_nonneg (mul_nonneg hbw heul) hint_nn
  -- Helper: bound triple integral of `pathIndGeneral` by `15 * ∫ z in 0..1, g_z`.
  have htriple_le : ∀ (c₀ c' : Fin k → Finset ℕ) (w1 w2 : ℤ),
      (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
        pathIndGeneral P V_i lam Y α_h ![some false, none] ![((1 : ℤ), (0 : ℤ)), (w1, w2)] ![c₀, c'] (x, y, z)) ≤
      15 * ∫ z in (0 : ℝ)..1,
        if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
            (1 : ℝ) / 16 ≤ tauPlusR z (w1, w2) ∧ tauPlusR z (w1, w2) ≤ 16 then (1 : ℝ) else 0 := by
    intro c₀ c' w1 w2
    set ind := pathIndGeneral P V_i lam Y α_h ![some false, none] ![((1 : ℤ), (0 : ℤ)), (w1, w2)] ![c₀, c']
    set g : ℝ → ℝ := fun z =>
      if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
          (1 : ℝ) / 16 ≤ tauPlusR z (w1, w2) ∧ tauPlusR z (w1, w2) ≤ 16 then (1 : ℝ) else 0
    have hind_mb := pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h ![some false, none]
      ![((1 : ℤ), (0 : ℤ)), (w1, w2)] ![c₀, c']
    have hg_meas : Measurable g := by
      have htau_m : Measurable (fun z : ℝ => tauPlusR z (w1, w2)) := by
        unfold tauPlusR; exact measurable_const.add ((measurable_const.sub measurable_id).mul measurable_const)
      have hset : MeasurableSet {z : ℝ | ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
          (1 : ℝ) / 16 ≤ tauPlusR z (w1, w2) ∧ tauPlusR z (w1, w2) ≤ 16} :=
        (hgood_meas c₀).inter ((htau_m measurableSet_Ici).inter (htau_m measurableSet_Iic))
      exact Measurable.ite hset measurable_const measurable_const
    have hg_int : IntervalIntegrable g volume 0 1 := by
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hg_meas.aestronglyMeasurable ?_
      filter_upwards with z; dsimp only [g]; split_ifs <;> norm_num
    have hind_int_z : ∀ x y, IntervalIntegrable (fun z => ind (x, y, z)) volume 0 1 := fun x y => by
      have hm : Measurable (fun z : ℝ => ind (x, y, z)) :=
        hind_mb.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
      filter_upwards with z; rw [Real.norm_eq_abs, abs_of_nonneg (hind_mb.2 _).1]; exact (hind_mb.2 _).2
    have hpt : ∀ x ∈ Set.Icc (1 : ℝ) 16, ∀ y ∈ Set.Icc (1 : ℝ) 2, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        ind (x, y, z) ≤ g z := by
      intro x hx y _ z _
      dsimp only [ind, g]; unfold pathIndGeneral
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have h0 := (h1 0).2
        dsimp only [Matrix.cons_val_zero] at h0
        have hng : ¬ isGoodPhase P V_i lam Y c₀ (1 - z) := fun h => h0 ((isGoodPhase_rhoRatio_e1_iff P V_i lam Y c₀ z).mpr h)
        have hact1 := (h1 1).1
        dsimp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hact1
        exact ⟨hng, isRelVecActive_tau_bounds hx.1 hx.2 hact1⟩
      · norm_num
      · exact le_rfl
    have hxy_le : ∀ x ∈ Set.Icc (1 : ℝ) 16,
        (∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind (x, y, z)) ≤ ∫ z in (0 : ℝ)..1, g z := by
      intro x hx
      have h1 : ∀ y ∈ Set.Icc (1 : ℝ) 2, (∫ z in (0 : ℝ)..1, ind (x, y, z)) ≤ ∫ z in (0 : ℝ)..1, g z := fun y hy =>
        intervalIntegral.integral_mono_on zero_le_one (hind_int_z x y) hg_int (fun z hz => hpt x hx y hy z hz)
      have hm_y : IntervalIntegrable (fun y => ∫ z in (0 : ℝ)..1, ind (x, y, z)) volume 1 2 := by
        have hm_pair : Measurable (fun p : ℝ × ℝ => ind (x, p.1, p.2)) :=
          hind_mb.1.comp (measurable_const.prodMk measurable_id)
        have hm : StronglyMeasurable (fun y : ℝ => ∫ z in (0 : ℝ)..1, ind (x, y, z)) := by
          simp_rw [intervalIntegral.integral_of_le zero_le_one]
          exact StronglyMeasurable.integral_prod_right' hm_pair.stronglyMeasurable
        refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
        filter_upwards with y
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
          (f := fun z => ind (x, y, z))
          fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hind_mb.2 _).1]; exact (hind_mb.2 _).2
        exact hle.trans_eq (by norm_num)
      have hle := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) hm_y intervalIntegrable_const h1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hm_x : IntervalIntegrable (fun x => ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind (x, y, z)) volume 1 16 := by
      have hm_tr : Measurable (fun p : (ℝ × ℝ) × ℝ => ind (p.1.1, p.1.2, p.2)) :=
        hind_mb.1.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hm_xy : StronglyMeasurable (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..1, ind (p.1, p.2, z)) := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact StronglyMeasurable.integral_prod_right' hm_tr.stronglyMeasurable
      have hm : StronglyMeasurable (fun x : ℝ => ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1, ind (x, y, z)) := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        exact StronglyMeasurable.integral_prod_right' hm_xy
      refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
      filter_upwards with x
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2) (C := 1)
        (f := fun y => ∫ z in (0 : ℝ)..1, ind (x, y, z))
        fun y _ => by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
            (f := fun z => ind (x, y, z))
            fun z _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hind_mb.2 _).1]; exact (hind_mb.2 _).2
          exact h1.trans_eq (by norm_num)
      exact hle.trans_eq (by norm_num)
    have hle := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 16) hm_x intervalIntegrable_const hxy_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  -- Now unfold `badStepWalks` and peel off `c₀, b_vec, t_tilde, w1, a_vec`!
  unfold badStepWalks
  refine (sum_biUnion_le_of_nonneg hterm_nn).trans ?_
  have hper_c₀ : ∀ c₀ ∈ activeTuples P J,
      (∑ π ∈ (Fintype.piFinset c₀).biUnion (fun b_vec =>
          if D ≤ (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) ∧
              (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) < 2 * D then
            (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
              ((Finset.Icc (-|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| - 16)
                  (|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| + 16)).filter
                (fun w1 => IsPrimitive (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde))).biUnion
                fun w1 => (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
                  (![((1 : ℤ), (0 : ℤ)), (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)],
                   ![c₀, fun i => insert (a_vec i) ((c₀ i).erase (b_vec i))])
          else ∅),
        badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
          (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
          (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
            pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z))) ≤
      (kappaJHetero J V_i * (∏ i : Fin k, ∏ p ∈ c₀ i, (1 : ℝ) / ((p : ℝ) + 1))) *
        (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail) := by
    intro c₀ hc₀
    have hc₀_sub : ∀ i, c₀ i ⊆ P i := fun i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc₀ i)).1
    have hc₀_card : ∀ i, (c₀ i).card = J i + 1 := fun i => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hc₀ i)).2
    set E_c0 : ℝ := ∏ i : Fin k, ∏ p ∈ c₀ i, (1 : ℝ) / ((p : ℝ) + 1)
    have hEc0_nn : 0 ≤ E_c0 := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
    refine (sum_biUnion_le_of_nonneg hterm_nn).trans ?_
    have hper_b : ∀ b_vec ∈ Fintype.piFinset c₀,
        (∑ π ∈ (if D ≤ (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) ∧
                    (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℝ) < 2 * D then
                  (Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋)).biUnion fun t_tilde =>
                    ((Finset.Icc (-|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| - 16)
                        (|((tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)| + 16)).filter
                      (fun w1 => IsPrimitive (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde))).biUnion
                      fun w1 => (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
                        (![((1 : ℤ), (0 : ℤ)), (w1, (tupleProd (fun i => (c₀ i).erase (b_vec i)) : ℤ) * t_tilde)],
                         ![c₀, fun i => insert (a_vec i) ((c₀ i).erase (b_vec i))])
                else ∅),
          badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
            (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
            (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
              pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z))) ≤
        (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
          (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail) := by
      intro b_vec hb
      have hb' := Fintype.mem_piFinset.mp hb
      set d_t : Fin k → Finset ℕ := fun i => (c₀ i).erase (b_vec i)
      set d : ℕ := tupleProd d_t
      split_ifs with hd_rng
      · have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hD hd_rng.1
        have hdZ_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hDd_le1 : D / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_rng.1
        refine (sum_biUnion_le_of_nonneg hterm_nn).trans ?_
        have hper_t : ∀ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
            (∑ π ∈ (((Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
                (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))).biUnion fun w1 =>
                (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image fun a_vec =>
                  (![((1 : ℤ), (0 : ℤ)), (w1, (d : ℤ) * t_tilde)], ![c₀, fun i => insert (a_vec i) (d_t i)])),
              badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
                (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
                (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
                  pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z))) ≤
            (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail) *
              ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
          intro t_tilde _
          set W1_set := (Finset.Icc (-|((d : ℤ) * t_tilde)| - 16) (|((d : ℤ) * t_tilde)| + 16)).filter
            (fun w1 => IsPrimitive (w1, (d : ℤ) * t_tilde))
          -- Bound the sum of `z`-indicators over `w1 ∈ W1_set` by `17 * M_fail`!
          have hw1_int_le :
              (∑ w1 ∈ W1_set, ∫ z in (0 : ℝ)..1,
                if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                    (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                    tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) ≤
              17 * M_fail := by
            have hg_int : ∀ w1 : ℤ, IntervalIntegrable
                (fun z : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                    (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                    tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) volume 0 1 := fun w1 => by
              have htau_m : Measurable (fun z : ℝ => tauPlusR z (w1, (d : ℤ) * t_tilde)) := by
                unfold tauPlusR; exact measurable_const.add ((measurable_const.sub measurable_id).mul measurable_const)
              have hm : Measurable (fun z : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                    (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                    tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) :=
                Measurable.ite ((hgood_meas c₀).inter ((htau_m measurableSet_Ici).inter (htau_m measurableSet_Iic)))
                  measurable_const measurable_const
              refine IntervalIntegrable.mono_fun' (g := fun _ => (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
              filter_upwards with z; split_ifs <;> norm_num
            have hfail_int : IntervalIntegrable
                (fun z : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) then (17 : ℝ) else 0) volume 0 1 := by
              have hm : Measurable (fun z : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) then (17 : ℝ) else 0) :=
                Measurable.ite (hgood_meas c₀) measurable_const measurable_const
              refine IntervalIntegrable.mono_fun' (g := fun _ => (17 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
              filter_upwards with z; split_ifs <;> norm_num
            rw [← intervalIntegral.integral_finsetSum fun w1 _ => hg_int w1]
            have hpt_z : ∀ z ∈ Set.Icc (0 : ℝ) 1,
                (∑ w1 ∈ W1_set, if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                    (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                    tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) ≤
                if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) then (17 : ℝ) else 0 := by
              intro z _
              by_cases hng : ¬ isGoodPhase P V_i lam Y c₀ (1 - z)
              · rw [ite_eq_left hng]
                set u : ℝ := (1 - z) * (((d : ℤ) * t_tilde : ℤ) : ℝ)
                let L_int : ℤ := ⌈(1 : ℝ) / 16 - u⌉
                let U_int : ℤ := ⌊16 - u⌋
                have hsub : W1_set.filter (fun w1 => ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                    (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                    tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16) ⊆ Finset.Icc L_int U_int := by
                  intro w1 hw1
                  have ht := (Finset.mem_filter.mp hw1).2.2
                  unfold tauPlusR at ht
                  refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by dsimp only [u]; linarith [ht.1]),
                    Int.le_floor.mpr (by dsimp only [u]; linarith [ht.2])⟩
                have hcard17 : ((Finset.Icc L_int U_int).card : ℝ) ≤ 17 := by
                  rw [Int.card_Icc]
                  have hL : (1 : ℝ) / 16 - u ≤ (L_int : ℝ) := Int.le_ceil _
                  have hU : (U_int : ℝ) ≤ 16 - u := Int.floor_le _
                  have hdiff : (U_int : ℝ) - (L_int : ℝ) ≤ 16 := by linarith
                  have hdiffZ : U_int - L_int ≤ 16 := by exact_mod_cast hdiff
                  have hnat : (U_int + 1 - L_int).toNat ≤ 17 := by omega
                  exact_mod_cast hnat
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hcard17
              · rw [ite_eq_right hng]
                exact (Finset.sum_eq_zero fun w1 _ => ite_eq_right fun h => hng h.1).le
            have hsum_int : IntervalIntegrable
                (fun z : ℝ => ∑ w1 ∈ W1_set, if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                    (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                    tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) volume 0 1 := by
              have hfun_eq :
                  (∑ w1 ∈ W1_set, fun z : ℝ => if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                      (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                      tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) =
                  (fun z : ℝ => ∑ w1 ∈ W1_set, if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                      (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                      tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) := by
                ext z; exact Finset.sum_apply z W1_set _
              exact hfun_eq ▸ IntervalIntegrable.sum W1_set fun w1 _ => hg_int w1
            have hmono := intervalIntegral.integral_mono_on zero_le_one hsum_int hfail_int hpt_z
            have h17_eq : (∫ z in (0 : ℝ)..1, if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) then (17 : ℝ) else 0) =
                17 * ∫ z in (0 : ℝ)..1, if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) then (1 : ℝ) else 0 := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun z _ => ?_
              split_ifs <;> ring
            rw [h17_eq] at hmono
            exact hmono.trans (mul_le_mul_of_nonneg_left (hint_fail_le c₀ hc₀) (by norm_num))
          refine (sum_biUnion_le_of_nonneg hterm_nn).trans ?_
          have hper_w1 : ∀ w1 ∈ W1_set,
              (∑ π ∈ (Fintype.piFinset (fun i : Fin k => P i \ c₀ i)).image
                  (fun a_vec => (![((1 : ℤ), (0 : ℤ)), (w1, (d : ℤ) * t_tilde)],
                    ![c₀, fun i => insert (a_vec i) (d_t i)])),
                badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ π.1 π.2 *
                  (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
                  (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
                    pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z))) ≤
              ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                (15 * ∫ z in (0 : ℝ)..1,
                  if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                      (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                      tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0)) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                  (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                    ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
            intro w1 _
            refine (sum_image_le_of_nonneg hterm_nn).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a_vec ha => ?_
            have ha' := Fintype.mem_piFinset.mp ha
            set c' : Fin k → Finset ℕ := fun i => insert (a_vec i) (d_t i)
            have hc'_sub : ∀ i, c' i ⊆ P i := fun i p hp => by
              rcases Finset.mem_insert.mp hp with rfl | hq
              · exact (Finset.mem_sdiff.mp (ha' i)).1
              · exact hc₀_sub i (Finset.mem_of_mem_erase hq)
            have hba_pt : ∀ i, leftPrime (c₀ i) (c' i) = b_vec i ∧ enteredPrime (c₀ i) (c' i) = a_vec i := by
              intro i
              have ha_not : a_vec i ∉ c₀ i := (Finset.mem_sdiff.mp (ha' i)).2
              have hne : a_vec i ≠ b_vec i := fun h => ha_not (h ▸ hb' i)
              have hs1 : c₀ i \ c' i = {b_vec i} := by
                ext q; simp only [c', d_t, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨hq, hnot⟩; by_contra hqb; exact hnot (Or.inr ⟨hqb, hq⟩)
                · rintro rfl; exact ⟨hb' i, by rintro (h | ⟨h, _⟩); exact hne h.symm; exact h rfl⟩
              have hs2 : c' i \ c₀ i = {a_vec i} := by
                ext q; simp only [c', d_t, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨rfl | ⟨_, hq⟩, hnot⟩; rfl; exact absurd hq hnot
                · rintro rfl; exact ⟨Or.inl rfl, ha_not⟩
              unfold leftPrime enteredPrime; rw [hs1, hs2]; simp
            -- Factor Euler product `(pathPrimeProd ![c₀, c']).primeFactors` = `E_c0 * ∏ i, 1 / (a_vec i + 1)`!
            have heul_eq :
                (∏ p ∈ (pathPrimeProd ![c₀, c']).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) =
                E_c0 * ∏ i : Fin k, (1 : ℝ) / ((a_vec i : ℝ) + 1) := by
              rw [pathPrimeProd_euler_eq hP_prime hP_disj (fun t => by fin_cases t; exact hc₀_sub; exact hc'_sub)]
              dsimp only [E_c0]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              have hvis : pathVisitedPrimes ![c₀, c'] i = insert (a_vec i) (c₀ i) := by
                ext p; unfold pathVisitedPrimes
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨t, ht⟩; fin_cases t
                  · exact Or.inr ht
                  · rcases Finset.mem_insert.mp ht with rfl | hq
                    · exact Or.inl rfl
                    · exact Or.inr (Finset.mem_of_mem_erase hq)
                · rintro (rfl | hp)
                  · exact ⟨1, Finset.mem_insert_self _ _⟩
                  · exact ⟨0, hp⟩
              rw [hvis, Finset.prod_insert (Finset.mem_sdiff.mp (ha' i)).2, mul_comm]
            have hpw_eq : (1 / ∏ i : Fin k, V_i i) * (∏ i : Fin k, (1 : ℝ) / ((a_vec i : ℝ) + 1)) =
                ∏ i : Fin k, primeWeight (V_i i) (a_vec i) := by
              unfold primeWeight
              rw [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => by ring
            have hbw_le :
                badStepWeight J V_i L_val A₀ Y D η_Y ψ₁ ![((1 : ℤ), (0 : ℤ)), (w1, (d : ℤ) * t_tilde)] ![c₀, c'] *
                  (∏ p ∈ (pathPrimeProd ![c₀, c']).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤
                (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                  (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                  ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
              rw [heul_eq]
              unfold badStepWeight
              dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              simp only [fun i => (hba_pt i).1, fun i => (hba_pt i).2]
              have hdiv : det2 ((1 : ℤ), (0 : ℤ)) (w1, (d : ℤ) * t_tilde) / (d : ℤ) = t_tilde := by
                unfold det2; dsimp only; rw [show (1 : ℤ) * ((d : ℤ) * t_tilde) - 0 * w1 = (d : ℤ) * t_tilde by ring,
                  Int.mul_ediv_cancel_left t_tilde hdZ_ne]
              rw [hdiv]
              have hη : |η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)| ≤ 1 :=
                (mul_le_mul (hη_bdd _) (hη_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have hfac : (D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) ≤ 1 :=
                (mul_le_mul hDd_le1 hη (by positivity) zero_le_one).trans_eq (one_mul 1)
              have hpw_nn : 0 ≤ ∏ i : Fin k, primeWeight (V_i i) (a_vec i) :=
                Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _
              have hpref_nn : 0 ≤ (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                  (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) :=
                mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (mul_nonneg hκ_pos.le hEc0_nn)) hpw_nn
              calc kappaJHetero J V_i *
                      (1 / (shimProd J : ℝ) * (1 / ∏ i : Fin k, V_i i) * (D / (d : ℝ)) *
                        (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|) *
                        ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖) *
                      (E_c0 * ∏ i : Fin k, (1 : ℝ) / ((a_vec i : ℝ) + 1))
                  = (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                      ((1 / ∏ i : Fin k, V_i i) * ∏ i : Fin k, (1 : ℝ) / ((a_vec i : ℝ) + 1)) *
                      ((D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|)) *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by ring
                _ = (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                      (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                      ((D / (d : ℝ)) * (|η_Y (∏ i, a_vec i)| * |η_Y (∏ i, b_vec i)|)) *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by rw [hpw_eq]
                _ ≤ (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                      (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * 1 *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hpref_nn) (norm_nonneg _)
                _ = _ := by ring
            have hint_nn : 0 ≤ ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
                pathIndGeneral P V_i lam Y α_h ![some false, none] ![((1 : ℤ), (0 : ℤ)), (w1, (d : ℤ) * t_tilde)]
                  ![c₀, c'] (x, y, z) :=
              intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
                intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
                  intervalIntegral.integral_nonneg zero_le_one fun z _ =>
                    ((pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h ![some false, none] _ _).2 _).1
            have hRHS_nn : 0 ≤ (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
              mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
                (mul_nonneg hκ_pos.le hEc0_nn))
                (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)) (norm_nonneg _)
            exact (mul_le_mul hbw_le (htriple_le c₀ c' w1 ((d : ℤ) * t_tilde)) hint_nn hRHS_nn).trans_eq (by ring)
          have hS_a_nn : 0 ≤ ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
              (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)
              (norm_nonneg _)
          have hpref_nn : 0 ≤ (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) :=
            mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (mul_nonneg hκ_pos.le hEc0_nn)
          calc ∑ w1 ∈ W1_set, _
              ≤ ∑ w1 ∈ W1_set,
                  ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
                    (15 * ∫ z in (0 : ℝ)..1,
                      if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                          (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                          tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0)) *
                    ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                      (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                        ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                Finset.sum_le_sum hper_w1
            _ = ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * 15) *
                  (∑ w1 ∈ W1_set, ∫ z in (0 : ℝ)..1,
                    if ¬ isGoodPhase P V_i lam Y c₀ (1 - z) ∧
                        (1 : ℝ) / 16 ≤ tauPlusR z (w1, (d : ℤ) * t_tilde) ∧
                        tauPlusR z (w1, (d : ℤ) * t_tilde) ≤ 16 then (1 : ℝ) else 0) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                    (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
                rw [← Finset.sum_mul]; congr 1
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * 15) * (17 * M_fail) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                    (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw1_int_le (by positivity)) hS_a_nn
            _ = _ := by ring
        -- Now sum `t_tilde`, then sum `a_vec` against `primeWeight` (`≤ 1`)!
        have hsum_pw_le1 : ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
            ∏ i : Fin k, primeWeight (V_i i) (a_vec i) ≤ 1 := by
          rw [← Finset.prod_univ_sum]
          refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun p _ => primeWeight_nonneg' (hV_pos i).le p)
            fun i _ => ?_
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := P i \ c₀ i) (t := P i)
            Finset.sdiff_subset (fun p _ _ => primeWeight_nonneg' (hV_pos i).le p)
          refine hsub.trans ?_
          rw [hVi_eq i]
          exact sum_primeWeight_le_one (fun p hp => (hP_prime i p hp).one_le) (hVi_eq i ▸ hV_pos i)
        have hpref_nn : 0 ≤ (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail) :=
          mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (mul_nonneg hκ_pos.le hEc0_nn))
            (by positivity)
        calc ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋), _
            ≤ ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
                (1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail) *
                  ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                    (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ :=
              Finset.sum_le_sum hper_t
          _ = ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail)) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                  (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) *
                    ∑ t_tilde ∈ Finset.Icc (-⌊C_psi' * Y⌋) (⌊C_psi' * Y⌋),
                      ‖H_min L_val A₀ Y ψ₁ t_tilde ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)‖ := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun a_vec _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail)) *
                ∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                  (∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a_vec _ =>
                mul_le_mul_of_nonneg_left (sum_norm_H_min_Icc_le hL hA₀ hY hC_psi' hsep hψ_bdd _ _)
                  (Finset.prod_nonneg fun i _ => primeWeight_nonneg' (hV_pos i).le _)) hpref_nn
          _ = ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail)) *
                ((∑ a_vec ∈ Fintype.piFinset (fun i : Fin k => P i \ c₀ i),
                    ∏ i : Fin k, primeWeight (V_i i) (a_vec i)) * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) := by
              rw [← Finset.sum_mul]
          _ ≤ ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) * (15 * 17 * M_fail)) *
                (1 * (1 + 12 * C_psi' * L_val ^ (3 * A₀))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_pw_le1 (by positivity)) hpref_nn
          _ = _ := by ring
      · rw [Finset.sum_empty]
        exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (mul_nonneg hκ_pos.le hEc0_nn))
          (by positivity)
    have hcard_b : ((Fintype.piFinset c₀).card : ℝ) = (shimProd J : ℝ) := by
      rw [Fintype.card_piFinset]; unfold shimProd; push_cast
      exact Finset.prod_congr rfl fun i _ => by exact_mod_cast hc₀_card i
    have hshim_ne : (shimProd J : ℝ) ≠ 0 := by exact_mod_cast (shimProd_pos J).ne'
    calc ∑ b_vec ∈ Fintype.piFinset c₀, _
        ≤ ∑ _b_vec ∈ Fintype.piFinset c₀,
            ((1 / (shimProd J : ℝ)) * (kappaJHetero J V_i * E_c0) *
              (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail)) := Finset.sum_le_sum hper_b
      _ = ((shimProd J : ℝ) * (1 / (shimProd J : ℝ))) *
            ((kappaJHetero J V_i * E_c0) * (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_b]; ring
      _ = _ := by rw [mul_one_div_cancel hshim_ne, one_mul]
  -- Finally sum over `c₀ ∈ activeTuples P J` weighted by `κ_J * E_c0` (`≤ 1`)!
  have hsum_c0_le1 :
      ∑ c₀ ∈ activeTuples P J, kappaJHetero J V_i * (∏ i : Fin k, ∏ p ∈ c₀ i, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 := by
    rw [← Finset.mul_sum]
    unfold kappaJHetero activeTuples
    have hpi_sum :
        (∑ c₀ ∈ Fintype.piFinset (fun i : Fin k => (P i).powersetCard (J i + 1)),
          ∏ i : Fin k, ∏ p ∈ c₀ i, (1 : ℝ) / ((p : ℝ) + 1)) =
        ∏ i : Fin k, ∑ s ∈ (P i).powersetCard (J i + 1), ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) + 1) :=
      (Finset.prod_univ_sum (t := fun i : Fin k => (P i).powersetCard (J i + 1))
        (f := fun (_ : Fin k) (s : Finset ℕ) => ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) + 1))).symm
    rw [hpi_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hV_pos i).le _))
      (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) fun i _ => ?_
    rw [div_mul_eq_mul_div, div_le_one (pow_pos (hV_pos i) _)]
    have h1 := factorial_mul_sum_powersetCard_le_pow (P i) (fun p => (1 : ℝ) / ((p : ℝ) + 1))
      (fun _ _ => by positivity) (J i + 1)
    have h2 : ∑ p ∈ P i, (1 : ℝ) / ((p : ℝ) + 1) ≤ V_i i := by
      rw [hVi_eq i]
      exact Finset.sum_le_sum fun p hp =>
        one_div_le_one_div_of_le (by exact_mod_cast (hP_prime i p hp).pos) (by linarith)
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h2 _)
  calc ∑ c₀ ∈ activeTuples P J, _
      ≤ ∑ c₀ ∈ activeTuples P J,
          (kappaJHetero J V_i * (∏ i : Fin k, ∏ p ∈ c₀ i, (1 : ℝ) / ((p : ℝ) + 1))) *
            (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail) := Finset.sum_le_sum hper_c₀
    _ = (∑ c₀ ∈ activeTuples P J, kappaJHetero J V_i * (∏ i : Fin k, ∏ p ∈ c₀ i, (1 : ℝ) / ((p : ℝ) + 1))) *
          (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (15 * 17 * (1 + 12 * C_psi' * L_val ^ (3 * A₀)) * M_fail) :=
          mul_le_mul_of_nonneg_right hsum_c0_le1 (by positivity)
    _ = _ := one_mul _

/-- Elementary power cap: for `0 < a` and `0 ≤ e ≤ 1`, `a ^ e ≤ max a 1`. -/
lemma rpow_le_max_one {a e : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    a ^ e ≤ max a 1 := by
  by_cases ha1 : 1 ≤ a
  · exact (Real.rpow_le_rpow_of_exponent_le ha1 he1).trans ((Real.rpow_one a).le.trans (le_max_left _ _))
  · push Not at ha1
    exact (Real.rpow_le_rpow ha.le ha1.le he0).trans ((Real.one_rpow e).le.trans (le_max_right _ _))

/-- Elementary asymptotic bound: for any `a : ℝ`, `ρ > 0`, `c_R > 0`,
for all sufficiently large `L ≥ 2` and all `R ≥ c_R * L ^ ρ`, `L ^ (a / (2 * R)) ≤ Real.exp 1`. -/
lemma rpow_div_le_exp_one {a ρ c_R : ℝ} (hρ : 0 < ρ) (hc_R : 0 < c_R) :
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
  have hlogL_le : Real.log L ≤ L ^ η / η := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos η)
    rw [Real.log_rpow hL_pos] at h
    rw [le_div_iff₀ hη_pos]; linarith
  have hL_pow_ge : |a| / (2 * c_R * η) + 1 ≤ L ^ η := by
    have hbase_nn : 0 ≤ |a| / (2 * c_R * η) + 1 := by positivity
    calc |a| / (2 * c_R * η) + 1
        = ((|a| / (2 * c_R * η) + 1) ^ (1 / η)) ^ η := by
            rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hη_pos.ne', Real.rpow_one]
      _ ≤ L ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
            (le_trans (le_max_right _ _) hL) hη_pos.le
  have hnum_le : a / (2 * R) * Real.log L ≤ 1 := by
    have h1 : a / (2 * R) * Real.log L ≤ |a| / (2 * R) * Real.log L :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self a) (by positivity)) hlogL_nn
    have h2 : |a| / (2 * R) ≤ |a| / (2 * (c_R * L ^ ρ)) :=
      div_le_div_of_nonneg_left (abs_nonneg a) (by positivity) (by linarith)
    have h3 : |a| / (2 * (c_R * L ^ ρ)) * Real.log L ≤ |a| / (2 * (c_R * L ^ ρ)) * (L ^ η / η) :=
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
lemma exp_subexp_div_le_exp_one {C_DY γ_DY ρ c_R : ℝ}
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
        div_le_div_of_nonneg_left (mul_nonneg hC_DY (Real.rpow_nonneg hL_pos.le _)) (by positivity) (by linarith)
    _ = (C_DY / (2 * c_R)) / L ^ (ρ - γ_DY) := by
        rw [Real.rpow_sub hL_pos]
        have h1 : L ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hL_pos ρ).ne'
        have h2 : L ^ γ_DY ≠ 0 := (Real.rpow_pos_of_pos hL_pos γ_DY).ne'
        field_simp [hc_R.ne', h1, h2]
    _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hL_pos _)).mpr (by linarith)

/-- Stretched exponential beats any polynomial power: for `C_coef ≥ 0`, `p_exp : ℝ`, `c_dec > 0`,
`α_dec > 0`, and ANY `target : ℝ`, for all sufficiently large `L ≥ 2`,
`C_coef * L ^ p_exp * exp (-c_dec * L ^ α_dec) ≤ L ^ target`. -/
lemma poly_mul_exp_neg_le_rpow {C_coef p_exp c_dec α_dec target : ℝ}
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
      have hlogL_le : Real.log L ≤ L ^ η / η := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos η)
        rw [Real.log_rpow hL_pos] at h
        rw [le_div_iff₀ hη_pos]; linarith
      have hLα : L ^ η * L ^ η = L ^ α_dec := by
        rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [η]; ring
      calc (p_exp - target) * Real.log L
          ≤ |p_exp - target| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self _) hlogL_nn
        _ ≤ |p_exp - target| * (L ^ η / η) := mul_le_mul_of_nonneg_left hlogL_le (abs_nonneg _)
        _ = (|p_exp - target| / η) * L ^ η := by ring
        _ ≤ ((c_dec / 2) * L ^ η) * L ^ η := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL_pos.le _)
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

/-- **Lemma 4.10 — Good-State Bad-Edge Mass Bound**:
for arbitrary `k ≥ 1`, heterogeneous shims `J : Fin k → ℕ`, and ANY target log-power `E_bad > 0`,
there exist `h₀ ≥ 3`, `C_bad > 0`, `c_bad > 0` such that for all `h ≥ h₀`:
`(1 / D) * physBadEdgeMass ≤ (M * N₀) * Y * L^(3 A₀) * (C_bad * exp(-c_bad * L^α) + L^(-E_bad))`. -/
theorem lemma410_bad_edge_mass_bound (k : ℕ) (hk : 1 ≤ k)
    {δ₁ V_min α β ρ A₀ C_psi C_log c_max r_sep C_DY E_bad : ℝ}
    (hδ₁ : 0 < δ₁) (hV_min : 0 < V_min)
    (hα : 0 < α) (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρβ : ρ + β < 1)
    (hA₀_pos : 0 < A₀) (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log)
    (hc_max : 0 ≤ c_max) (hr_sep : 1 + (8 / 3 : ℝ) * c_max < r_sep)
    (hC_DY : 0 ≤ C_DY) (hE_bad : 0 < E_bad) :
    let γ_sep : ℝ := 3 / 4 - 2 * c_max / (r_sep - 1)
    let c_bad : ℝ := min (1 / 4 : ℝ) (γ_sep / 2)
    0 < c_bad ∧
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧ ∃ C_bad : ℝ, 0 < C_bad ∧
      ∀ {h : ℕ} [NeZero h]
        {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {lam c_win : Fin k → ℝ}
        {Y D M N₀ : ℝ} {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ},
        let L : ℝ := Real.log (h : ℝ)
        let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let A : ℝ := D * Y * M
        h₀ ≤ h →
        (∑ i : Fin k, ((J i + 1 : ℕ) : ℝ)) ≤ (k : ℝ) * L ^ ρ →
        Real.exp (L ^ α) ≤ Y →
        16 ≤ Y → 4 * L ^ (3 * A₀) < Y →
        1 + Real.log Y ≤ C_log * L ^ β →
        1 ≤ D → D * Y ≤ Real.exp (C_DY * L ^ (ρ + β)) →
        0 < M → 2 ≤ A → 2 ≤ N₀ → A ≤ (h : ℝ) → N₀ ≤ (h : ℝ) → (h : ℝ) ≤ A * N₀ →
        (h : ℝ) ^ δ₁ ≤ min A N₀ →
        L ^ α ≤ lam ⟨0, hk⟩ → (∀ i, lam ⟨0, hk⟩ ≤ lam i) → (∀ i, 0 ≤ lam i) →
        (∀ i, 0 ≤ c_win i) → (∀ i, c_win i ≤ c_max) →
        (∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩) →
        (∀ i, ((P i).card : ℝ) ≤ Real.exp (c_win i * lam i)) →
        (∀ i, ∀ p ∈ P i, (p : ℝ) ≤ Real.exp (C_log * L ^ β)) →
        (∀ i, ((P i).card : ℝ) ≤ Real.exp (c_max * L ^ β)) →
        (∀ i, V_min ≤ V_i i) →
        (∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) →
        (∀ x : ℝ, C_psi < |x| → ψ₁ x = 0) →
        (∀ a, |η_Y a| ≤ 1) →
        (∀ i, ∀ p ∈ P i, p.Prime ∧ Nat.Coprime p h) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        (1 / D) *
          physBadEdgeMass (kappaJHetero J V_i)
            (transferKernelD h P J A N₀ V_i L A₀ Y D η_Y ψ₁)
            (isGoodPhysState P J A N₀ V_i lam Y) ≤
          (M * N₀) * Y * L ^ (3 * A₀) *
            (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)) := by
  intro γ_sep c_bad
  have hγ_sep_pos : 0 < γ_sep := by
    dsimp only [γ_sep]; have hden : 0 < r_sep - 1 := by linarith
    rw [sub_pos, div_lt_iff₀ hden]; linarith
  have hc_bad_pos : 0 < c_bad := lt_min (by norm_num) (by linarith)
  refine ⟨hc_bad_pos, ?_⟩
  let C_psi' : ℝ := max C_psi 4
  have hC_psi'_ge : max C_psi 4 ≤ C_psi' := le_rfl
  have hC_psi'_1 : 1 ≤ C_psi' := le_trans (by norm_num) (le_max_right C_psi 4)
  have hρβ_pos : 0 < ρ + β := by linarith
  -- Subexponential constants for `lemma21_root_average_error_one_sided` with `β_eff = ρ + β`.
  let C_S : ℝ := 2 * (k : ℝ) * C_log
  let C_W : ℝ := C_DY + 2 * (k : ℝ) * c_max + (k : ℝ) + 3
  let C_G : ℝ := 2 * C_DY + 3
  let C_N_exp : ℝ := 3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log + 3
  obtain ⟨h_l21, _, hl21_asymp⟩ := lemma21_root_average_error_one_sided
    (δ₁ := δ₁) (β := ρ + β) (C_S := C_S) (C_W := C_W) (C_G := C_G)
    (C_N := 1) (C_N_exp := C_N_exp) (E := E_bad)
    hδ₁ hρβ (by dsimp only [C_S]; positivity) (by dsimp only [C_W]; positivity)
    (by dsimp only [C_G]; positivity) zero_le_one hE_bad.le
  -- Elementary thresholds.
  obtain ⟨L_W1, hL_W1, hW1_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := (4 * C_psi' + 33) * V_min⁻¹ ^ k * (1 + 12 * C_psi')) (a := 3 * A₀) (γ := ρ + β)
    (by positivity) hρβ_pos
  obtain ⟨L_init, hL_init, hinit_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := max V_min⁻¹ 1) (a := 0) (γ := β) (by positivity) hβ
  obtain ⟨L_glip, hL_glip, hglip_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := 16384 * (2 * C_psi' + 3) ^ 2) (a := 0) (γ := ρ + β) (by positivity) hρβ_pos
  let C_nv_poly : ℝ := 8 + 2 * (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k))
  obtain ⟨L_nv, hL_nv, hnv_el⟩ := eventually_mul_rpow_le_exp_rpow
    (C := C_nv_poly) (a := 2 * (k : ℝ) * ρ) (γ := ρ + β) (by dsimp only [C_nv_poly]; positivity) hρβ_pos
  -- Threshold so `2 * (k^k * L^(k*ρ)) * exp(-L^α / 2) + 2^k * 200 * (k^(2k) * L^(2k*ρ)) * exp(-γ_sep * L^α) ≤ exp(-c_bad * L^α)`.
  let C_fail_poly : ℝ := 2 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 200 * (k : ℝ) ^ (2 * k)
  obtain ⟨L_fail, hL_fail, hfail_el⟩ := poly_mul_exp_neg_le_rpow
    (p_exp := 2 * (k : ℝ) * ρ) (target := 0) (C_coef := C_fail_poly) (c_dec := c_bad) (α_dec := α)
    (by dsimp only [C_fail_poly]; positivity) hc_bad_pos hα
  let L_Smax : ℝ := max 4 ((C_S + 1) ^ (1 / (1 - (ρ + β))))
  let L_thr : ℝ := max (max (max L_W1 L_init) (max L_glip L_nv)) (max L_fail L_Smax)
  let h₀ : ℕ := max h_l21 (max 3 ⌈Real.exp L_thr⌉₊)
  let C_bad : ℝ := 15 * 17 * (1 + 12 * C_psi')
  refine ⟨h₀, le_trans (le_max_left _ _) (le_max_right _ _), C_bad, by dsimp only [C_bad]; positivity, ?_⟩
  intro h _ P J lam c_win Y D M N₀ η_Y ψ₁
  dsimp only
  intro hh hJ_sum hY_exp hY16 hsep hlogY hD1 hDY_le hM_pos hA2 hN₀2 hAh hN₀h hh_le hmin_ge
    hlam0 hlam_ge hlam_nn hc_nn hc_le hgeom hP_card_win hP_max hP_card hV_lo hψ_bdd hψ_supp hη_bdd hP_all hP_disj
  set L : ℝ := Real.log (h : ℝ)
  set V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  set A : ℝ := D * Y * M
  set α_h : ℝ := (h : ℝ) / (A * N₀)
  have hh_l21' : h_l21 ≤ h := le_trans (le_max_left _ _) hh
  have hh_exp : Real.exp L_thr ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hh))
  have hL_ge : L_thr ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hh_exp; rwa [Real.log_exp] at this
  have hL_W1' : L_W1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hL_init' : L_init ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hL_glip' : L_glip ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have hL_nv' : L_nv ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have hL_fail' : L_fail ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_Smax' : L_Smax ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL_Smax'
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hD_pos : 0 < D := by linarith
  have hA_pos : 0 < A := by linarith
  have hN₀_pos : 0 < N₀ := by linarith
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hV_prod_pos : 0 < ∏ i : Fin k, V_i i := Finset.prod_pos fun i _ => hV_pos i
  have hP_prime : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => (hP_all i p hp).1
  have hP_cop : ∀ i, ∀ p ∈ P i, Nat.Coprime p h := fun i p hp => (hP_all i p hp).2
  have hP_ne : ∀ i, (P i).Nonempty := fun i => by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hV_pos i; dsimp only [V_i] at h0; rw [hemp] at h0; simp at h0
  have hα_h_bounds : 0 ≤ α_h ∧ α_h ≤ 1 := ⟨by positivity, (div_le_one (mul_pos hA_pos hN₀_pos)).mpr hh_le⟩
  have hLρ_ge1 : 1 ≤ L ^ ρ := Real.one_le_rpow hL1 hρ0
  have hLβ_ge1 : 1 ≤ L ^ β := Real.one_le_rpow hL1 hβ.le
  have hLρβ_ge1 : 1 ≤ L ^ (ρ + β) := Real.one_le_rpow hL1 hρβ_pos.le
  have hLβ_le_ρβ : L ^ β ≤ L ^ (ρ + β) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  -- Setup for `lemma21_root_average_error_one_sided`.
  let P_bad := badStepWalks P J C_psi' Y D
  let B_bad : ℕ := ⌈2 * C_psi' * D * Y⌉₊
  let S_max : ℕ := ⌊Real.exp (C_S * L ^ (ρ + β))⌋₊
  let G_lip : ℝ := 16384 * ((B_bad : ℝ) + 2) ^ 2
  have hSmax_exp : (S_max : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) := Nat.floor_le (Real.exp_pos _).le
  have hSmax_le_h : S_max ≤ h := by
    have hdiff : 0 < 1 - (ρ + β) := by linarith
    have hb : 0 ≤ C_S + 1 := by dsimp only [C_S]; positivity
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
  have hS_path_le : ∀ π ∈ P_bad, pathPrimeProd π.2 ≤ S_max := by
    intro π hπ
    have hpr := mem_badStepWalks_props hY_pos hD_pos (by linarith) hP_prime hπ
    have hp1 : 1 ≤ Real.exp (C_log * L ^ β) := Real.one_le_exp (by positivity)
    have hpp := pathPrimeProd_le_pow (n := 1) hp1 hP_max hpr.2.2.1 (fun t => by
      fin_cases t; exact hpr.2.2.2.1)
    have hexp_n : ((∑ i : Fin k, (J i + 1) + 1 * k : ℕ) : ℝ) ≤ 2 * (k : ℝ) * L ^ ρ := by
      push_cast at hJ_sum ⊢
      have hk1 : (k : ℝ) ≤ (k : ℝ) * L ^ ρ := le_mul_of_one_le_right (Nat.cast_nonneg k) hLρ_ge1
      linarith
    have hbound : (pathPrimeProd π.2 : ℝ) ≤ Real.exp (C_S * L ^ (ρ + β)) := by
      calc (pathPrimeProd π.2 : ℝ)
          ≤ (Real.exp (C_log * L ^ β)) ^ ((∑ i : Fin k, (J i + 1)) + 1 * k) := hpp
        _ = Real.exp (((∑ i : Fin k, (J i + 1) + 1 * k : ℕ) : ℝ) * (C_log * L ^ β)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((2 * (k : ℝ) * L ^ ρ) * (C_log * L ^ β)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_n (by positivity))
        _ = Real.exp (C_S * L ^ (ρ + β)) := by congr 1; dsimp only [C_S]; rw [Real.rpow_add hL_pos]; ring
    exact Nat.le_floor hbound
  -- Weight sum bound `∑ π ∈ P_bad, ‖(badStepWeight π : ℂ)‖ ≤ exp (C_W * L^(ρ + β))`.
  have hW_exp : (∑ π ∈ P_bad, ‖(badStepWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ)‖) ≤
      Real.exp (C_W * L ^ (ρ + β)) := by
    have hnorm_eq : (∑ π ∈ P_bad, ‖(badStepWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ)‖) =
        ∑ π ∈ P_bad, badStepWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 :=
      Finset.sum_congr rfl fun π _ => by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (badStepWeight_nonneg hV_pos L A₀ Y hD_pos.le η_Y ψ₁ π.1 π.2)]
    rw [hnorm_eq]
    have hbase := sum_badStepWeight_le (P := P) (J := J) (V_i := V_i) (C_psi' := C_psi')
      hL1 hA₀_pos.le hY1 hD_pos hC_psi'_1 hsep hV_pos hψ_bdd hη_bdd
    have hPcard_prod : (∏ i : Fin k, ((P i).card : ℝ)) ≤ Real.exp ((k : ℝ) * c_max * L ^ β) := by
      calc ∏ i : Fin k, ((P i).card : ℝ)
          ≤ ∏ _i : Fin k, Real.exp (c_max * L ^ β) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hP_card i
        _ = (Real.exp (c_max * L ^ β)) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Real.exp ((k : ℝ) * c_max * L ^ β) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hVinv_le : 1 / (∏ i : Fin k, V_i i) ≤ V_min⁻¹ ^ k := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (pow_pos hV_min k)
        ((by simp : V_min ^ k = ∏ _i : Fin k, V_min).trans_le
          (Finset.prod_le_prod₀ (fun _ _ => hV_min.le) fun i _ => hV_lo i))
    have hinit_nn : 0 ≤ ∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1) :=
      Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (hV_pos i).le) _
    have hinit_exp : (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) ≤
        Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) := by
      have hel := hinit_el L hL_init'; rw [Real.rpow_zero, mul_one] at hel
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
    have h4DY : 4 * C_psi' * D * Y + 33 ≤ (4 * C_psi' + 33) * Real.exp (C_DY * L ^ (ρ + β)) := by
      have hDY1 : 1 ≤ D * Y := one_le_mul_of_one_le_of_one_le hD1 hY1
      have hexp1 : 1 ≤ Real.exp (C_DY * L ^ (ρ + β)) := Real.one_le_exp (by positivity)
      have h1 : 4 * C_psi' * (D * Y) ≤ 4 * C_psi' * Real.exp (C_DY * L ^ (ρ + β)) :=
        mul_le_mul_of_nonneg_left hDY_le (by positivity)
      have hrew1 : 4 * C_psi' * D * Y = 4 * C_psi' * (D * Y) := by ring
      have hrew2 : (4 * C_psi' + 33) * Real.exp (C_DY * L ^ (ρ + β)) =
          4 * C_psi' * Real.exp (C_DY * L ^ (ρ + β)) + 33 * Real.exp (C_DY * L ^ (ρ + β)) := by ring
      linarith
    have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by positivity)
    have h12 : 1 + 12 * C_psi' * L ^ (3 * A₀) ≤ (1 + 12 * C_psi') * L ^ (3 * A₀) := by linarith
    have hel := hW1_el L hL_W1'
    have hPcard_ρβ : Real.exp ((k : ℝ) * c_max * L ^ β) ≤ Real.exp ((k : ℝ) * c_max * L ^ (ρ + β)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLβ_le_ρβ (by positivity))
    refine hbase.trans ?_
    have hstep1 :
        (4 * C_psi' * D * Y + 33) * (∏ i : Fin k, (((P i).card : ℝ) / V_i i) ^ (J i + 1)) *
          (1 / ∏ i : Fin k, V_i i) * (∏ i : Fin k, ((P i).card : ℝ)) * (1 + 12 * C_psi' * L ^ (3 * A₀)) ≤
        ((4 * C_psi' + 33) * Real.exp (C_DY * L ^ (ρ + β))) *
          Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) *
          V_min⁻¹ ^ k * Real.exp ((k : ℝ) * c_max * L ^ (ρ + β)) * ((1 + 12 * C_psi') * L ^ (3 * A₀)) := by
      have m1 := mul_le_mul h4DY hinit_exp hinit_nn (by positivity)
      have m2 := mul_le_mul m1 hVinv_le (div_nonneg zero_le_one hV_prod_pos.le) (by positivity)
      have m3 := mul_le_mul m2 (hPcard_prod.trans hPcard_ρβ) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul m3 h12 (by positivity) (by positivity)
    calc _ ≤ _ := hstep1
      _ = ((4 * C_psi' + 33) * V_min⁻¹ ^ k * (1 + 12 * C_psi') * L ^ (3 * A₀)) *
            (Real.exp (C_DY * L ^ (ρ + β)) * Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) *
              Real.exp ((k : ℝ) * c_max * L ^ (ρ + β))) := by ring
      _ ≤ Real.exp (L ^ (ρ + β)) *
            (Real.exp (C_DY * L ^ (ρ + β)) * Real.exp ((k : ℝ) * (c_max + 1) * L ^ (ρ + β)) *
              Real.exp ((k : ℝ) * c_max * L ^ (ρ + β))) :=
          mul_le_mul_of_nonneg_right hel (by positivity)
      _ = Real.exp ((C_DY + 2 * (k : ℝ) * c_max + (k : ℝ) + 1) * L ^ (ρ + β)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C_W * L ^ (ρ + β)) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by dsimp only [C_W]; linarith) (Real.rpow_nonneg hL_pos.le _))
  -- `G_lip ≤ exp (C_G * L ^ (ρ + β))`.
  have hG_exp : G_lip ≤ Real.exp (C_G * L ^ (ρ + β)) := by
    have hceil : (B_bad : ℝ) < 2 * C_psi' * D * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have hexp1 : 1 ≤ Real.exp (C_DY * L ^ (ρ + β)) := Real.one_le_exp (by positivity)
    have h2DY : 2 * C_psi' * (D * Y) ≤ 2 * C_psi' * Real.exp (C_DY * L ^ (ρ + β)) :=
      mul_le_mul_of_nonneg_left hDY_le (by positivity)
    have hB2 : (B_bad : ℝ) + 2 ≤ (2 * C_psi' + 3) * Real.exp (C_DY * L ^ (ρ + β)) := by
      have hrew1 : 2 * C_psi' * D * Y = 2 * C_psi' * (D * Y) := by ring
      have hrew2 : (2 * C_psi' + 3) * Real.exp (C_DY * L ^ (ρ + β)) =
          2 * C_psi' * Real.exp (C_DY * L ^ (ρ + β)) + 3 * Real.exp (C_DY * L ^ (ρ + β)) := by ring
      linarith
    have hel := hglip_el L hL_glip'; rw [Real.rpow_zero, mul_one] at hel
    have hsqE : (Real.exp (C_DY * L ^ (ρ + β))) ^ 2 = Real.exp (2 * C_DY * L ^ (ρ + β)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc G_lip ≤ 16384 * ((2 * C_psi' + 3) * Real.exp (C_DY * L ^ (ρ + β))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB2 2) (by norm_num)
      _ = (16384 * (2 * C_psi' + 3) ^ 2) * Real.exp (2 * C_DY * L ^ (ρ + β)) := by rw [mul_pow, hsqE]; ring
      _ ≤ Real.exp (L ^ (ρ + β)) * Real.exp (2 * C_DY * L ^ (ρ + β)) :=
            mul_le_mul_of_nonneg_right hel (Real.exp_pos _).le
      _ = Real.exp ((2 * C_DY + 1) * L ^ (ρ + β)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C_G * L ^ (ρ + β)) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by dsimp only [C_G]; linarith) (Real.rpow_nonneg hL_pos.le _))
  -- Curve count bound `4 + 4 + |Ξ| ≤ exp (C_N_exp * L ^ (ρ + β))`.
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
  have hshim_sq : (shimProd J : ℝ) ^ 2 ≤ (k : ℝ) ^ (2 * k) * L ^ (2 * (k : ℝ) * ρ) := by
    calc (shimProd J : ℝ) ^ 2 ≤ ((k : ℝ) ^ k * L ^ ((k : ℝ) * ρ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hshim_le 2
      _ = ((k : ℝ) ^ k) ^ 2 * (L ^ ((k : ℝ) * ρ)) ^ 2 := mul_pow _ _ _
      _ = (k : ℝ) ^ (2 * k) * L ^ (2 * (k : ℝ) * ρ) := by
          rw [← pow_mul, mul_comm k 2, sq, ← Real.rpow_add hL_pos]; congr 2; ring
  have hLkρ : L ^ ((k : ℝ) * ρ) ≤ L ^ (2 * (k : ℝ) * ρ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by
      have hkρ : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
      have hrew : 2 * (k : ℝ) * ρ = (k : ℝ) * ρ + (k : ℝ) * ρ := by ring
      linarith)
  have hcurve_cnt : ∀ π ∈ P_bad,
      ((2 * (1 + 1) : ℕ) : ℝ) + ((2 * (1 + 1) : ℕ) : ℝ) +
        ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ) ≤
        1 * Real.exp (C_N_exp * L ^ (ρ + β)) := by
    intro π hπ
    have hpr := mem_badStepWalks_props hY_pos hD_pos (by linarith) hP_prime hπ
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
      intro S x hx; rw [Nat.cast_prod]
      calc ∏ i : S, (x i : ℝ)
          ≤ ∏ _i : S, Real.exp (C_log * L ^ β) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hP_max i.1 (x i) (hx i)
        _ = (Real.exp (C_log * L ^ β)) ^ S.card := by simp
        _ ≤ (Real.exp (C_log * L ^ β)) ^ k :=
            pow_le_pow_right₀ (Real.one_le_exp (by positivity))
              ((Finset.card_le_univ S).trans_eq (Fintype.card_fin k))
        _ = S_prod := by dsimp only [S_prod]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hd_le : ∀ t : Fin 2, ∀ d ∈ D_set_of (π.2 t), (d : ℝ) ≤ 2 * D_max := by
      intro t d hd; obtain ⟨b_vec, _, rfl⟩ := Finset.mem_image.mp hd
      have hd_le_c : tupleProd (fun i => (π.2 t i).erase (b_vec i)) ≤ tupleProd (π.2 t) := by
        unfold tupleProd
        refine Finset.prod_le_prod fun i _ =>
          Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset _ _)
            (fun p hp _ => (hP_prime i p ((Finset.mem_powersetCard.mp
              (Fintype.mem_piFinset.mp (hpr.2.2.1 t) i)).1 hp)).one_le)
      have hc_le_Dmax : (tupleProd (π.2 t) : ℝ) ≤ D_max := by
        unfold tupleProd; rw [Nat.cast_prod]
        calc ∏ i : Fin k, ((∏ p ∈ π.2 t i, p : ℕ) : ℝ)
            ≤ ∏ i : Fin k, (Real.exp (C_log * L ^ β)) ^ (J i + 1) := by
              refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
              have hci := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hpr.2.2.1 t) i)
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
    have hcard_vs := card_pathVertSlicesFinset_le (n := 1) (w := π.1) lam hY1 hDmax1 hSc1 hSp1 hlam_nn hP_ne
      hPcard_prod hPprod_max hpr.2.2.1 hd_le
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
      rw [hrew]; refine Real.exp_le_exp.mpr ?_
      have h1 : (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ β ≤
          (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ (ρ + β) :=
        mul_le_mul_of_nonneg_left hLβ_le_ρβ (by positivity)
      have h2 : 0 ≤ 2 * C_log * L ^ (ρ + β) := by positivity
      have hrew2 : (3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log) * L ^ (ρ + β) =
          (k : ℝ) * C_log * L ^ (ρ + β) + (3 * (k : ℝ) * c_max + 2 * (k : ℝ) * C_log) * L ^ (ρ + β) +
          2 * C_log * L ^ (ρ + β) := by ring
      linarith
    have hL2k1 : 1 ≤ L ^ (2 * (k : ℝ) * ρ) := Real.one_le_rpow hL1 (by positivity)
    have hinner :
        2 + 4096 * (shimProd J : ℝ) * D_max * Y ^ 2 +
          (2 ^ k : ℝ) * 4096 * (shimProd J : ℝ) ^ 2 * D_max * S_card ^ 3 * S_prod ^ 2 ≤
        (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k)) *
          L ^ (2 * (k : ℝ) * ρ) * E_big := by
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
    have h8 : ((2 * (1 + 1) : ℕ) : ℝ) + ((2 * (1 + 1) : ℕ) : ℝ) ≤ 8 * L ^ (2 * (k : ℝ) * ρ) * E_big := by
      have := one_le_mul_of_one_le_of_one_le hL2k1 hE_big_ge1; push_cast; linarith
    have hvs2 : ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ) ≤
        2 * (2 + 4096 * (k : ℝ) ^ k + (2 ^ k : ℝ) * 4096 * (k : ℝ) ^ (2 * k)) *
          L ^ (2 * (k : ℝ) * ρ) * E_big := by
      have hcast2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast2] at hcard_vs
      linarith [mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2)]
    have hel := hnv_el L hL_nv'
    rw [one_mul]
    calc ((2 * (1 + 1) : ℕ) : ℝ) + ((2 * (1 + 1) : ℕ) : ℝ) +
            ((pathVertSlicesFinset P lam Y π.1 π.2).card : ℝ)
        ≤ (C_nv_poly * L ^ (2 * (k : ℝ) * ρ)) * E_big := by dsimp only [C_nv_poly]; linarith
      _ ≤ Real.exp (L ^ (ρ + β)) * E_big := mul_le_mul_of_nonneg_right hel (Real.exp_pos _).le
      _ = Real.exp ((3 * (k : ℝ) * C_log + 3 * (k : ℝ) * c_max + 2 * C_log + 1) * L ^ (ρ + β)) := by
          dsimp only [E_big]; rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (C_N_exp * L ^ (ρ + β)) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by dsimp only [C_N_exp]; linarith) (Real.rpow_nonneg hL_pos.le _))
  -- Apply `TransferOperator.lemma21_root_average_error_one_sided`!
  set M₁ : ℕ := ⌈(h : ℝ) ^ (2 * (δ₁ / 100))⌉₊
  set M₂ : ℕ := ⌈(h : ℝ) ^ (δ₁ / 100)⌉₊
  have hh_posR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne h))
  have hM₁_pos : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hh_posR _)).ne'
  have hM₂_pos : 1 ≤ M₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hh_posR _)).ne'
  have hl21 := hl21_asymp P_bad (h := h) (S_max := S_max) (A := A) (B₀ := N₀) (G_lip := G_lip)
    (fun π => (badStepWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ))
    (fun π => pathPrimeProd π.2) (fun π => pathS0 π.1 π.2) (fun π => pathS2 π.1 π.2)
    (fun π => pathLCrt π.1 π.2)
    (fun π => pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2)
    (fun π => pathBdryCells M₁ M₂ P lam Y α_h π.1 π.2)
    (fun _ => 2 * (1 + 1)) (fun _ => 2 * (1 + 1))
    (fun π => (pathVertSlicesFinset P lam Y π.1 π.2).card)
    (fun π => pathGammaT α_h π.1) (fun π => pathGammaS π.1)
    (fun π => pathVertSlices P lam Y π.1 π.2)
    hh_l21' hA2 hN₀2 hAh hN₀h hh_le hmin_ge hSmax_le_h hSmax_exp hW_exp
    (by dsimp only [G_lip]; positivity) hG_exp
    (fun π hπ => by
      have hpr := mem_badStepWalks_props hY_pos hD_pos (by linarith) hP_prime hπ
      have hc_sub : ∀ t i, π.2 t i ⊆ P i := fun t i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hpr.2.2.1 t) i)).1
      exact ⟨pathPrimeProd_squarefree hP_prime hc_sub, hS_path_le π hπ,
        pathPrimeProd_coprime hP_cop hc_sub, pathS0_mul_pathS2 hP_prime hc_sub,
        pathS0_coprime_pathS2 hP_prime hc_sub⟩)
    (fun π _ => pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h ![some false, none] π.1 π.2)
    (fun π hπ => by
      have hpr := mem_badStepWalks_props hY_pos hD_pos (by linarith) hP_prime hπ
      have hc_sub : ∀ t i, π.2 t i ⊆ P i := fun t i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hpr.2.2.1 t) i)).1
      refine ⟨hcurve_cnt π hπ,
        fun m s₁ hs₁ s₂ hs₂ r₁ _ r₂ _ => pathGammaT_lipschitz hα_h_bounds.1 hα_h_bounds.2
          (fun t => (hpr.2.2.2.2.2.1 t).trans (Nat.le_ceil _)) m hs₁ hs₂ r₁ r₂,
        fun m t₁ _ t₂ _ r₁ _ r₂ _ => pathGammaS_lipschitz
          (fun t => (hpr.2.2.2.2.2.1 t).trans (Nat.le_ceil _)) m t₁ t₂ r₁ r₂,
        fun cell hcell => (Finset.mem_filter.mp hcell).2,
        fun cell hnotB => pathIndGeneral_const_off_bdryCells hM₁_pos hM₂_pos hY_pos hP_prime _ hc_sub hnotB⟩)
  -- Identify `T_sum` with `physBadEdgeMass` and bound `MainTerm` via `integral_badStepWalks_le`!
  dsimp only at hl21 ⊢
  set B_mass : ℝ := physBadEdgeMass (kappaJHetero J V_i)
    (transferKernelD h P J A N₀ V_i L A₀ Y D η_Y ψ₁)
    (isGoodPhysState P J A N₀ V_i lam Y)
  have hB_nn : 0 ≤ B_mass := physBadEdgeMass_nonneg (kappaJHetero_nonneg J fun i => (hV_pos i).le) _ _
  have hB_eq := physBadEdgeMass_eq_sum_badStepWalks (J := J) (V_i := V_i) (lam := lam)
    (L_val := L) (A₀ := A₀) (η_Y := η_Y)
    hY_pos hD_pos hA2 hN₀2 (by linarith) hC_psi'_ge hψ_supp hV_pos hP_prime hP_disj hP_cop
  set MainR : ℝ := (kappaH h * zeta2Inv) *
    ∑ π ∈ P_bad, badStepWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 *
      (∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) *
      (∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
        pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z))
  have hMain_cast :
      ((MainR : ℝ) : ℂ) =
      ((kappaH h * zeta2Inv : ℝ) : ℂ) *
        ∑ π ∈ P_bad, (badStepWeight J V_i L A₀ Y D η_Y ψ₁ π.1 π.2 : ℂ) *
          ((∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ) *
          ((∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
            pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z) : ℝ) : ℂ) := by
    dsimp only [MainR]; push_cast; rfl
  have hMain_nn : 0 ≤ MainR := by
    dsimp only [MainR]
    refine mul_nonneg (mul_nonneg (kappaH_nonneg h) zeta2Inv_pos.le) (Finset.sum_nonneg fun π _ => ?_)
    have hbw := badStepWeight_nonneg (J := J) hV_pos L A₀ Y hD_pos.le η_Y ψ₁ π.1 π.2
    have heul : 0 ≤ ∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hind := (pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h ![some false, none] π.1 π.2).2
    have hint_nn : 0 ≤ ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
        pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z) :=
      intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
        intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
          intervalIntegral.integral_nonneg zero_le_one fun z _ => (hind _).1
    exact mul_nonneg (mul_nonneg hbw heul) hint_nn
  -- Bound `M_fail ≤ exp (-c_bad * L ^ α)`!
  have hMfail_exp :
      2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
        (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam ⟨0, hk⟩) ≤
      Real.exp (-c_bad * L ^ α) := by
    have hY_half : Y ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-(2 * c_bad) * L ^ α) := by
      have h1 : Y ^ (-(1 / 2 : ℝ)) ≤ (Real.exp (L ^ α)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hY_exp (by norm_num)
      have h2 : (Real.exp (L ^ α)) ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * L ^ α) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
      rw [h2] at h1
      have hcb : 2 * c_bad ≤ 1 / 2 := by have := min_le_left (1 / 4 : ℝ) (γ_sep / 2); linarith
      exact h1.trans (Real.exp_le_exp.mpr (by
        have hnn : 0 ≤ L ^ α := Real.rpow_nonneg hL_pos.le α
        have hrew : -(1 / 2 : ℝ) * L ^ α - -(2 * c_bad) * L ^ α = (2 * c_bad - 1 / 2) * L ^ α := by ring
        have hle : (2 * c_bad - 1 / 2) * L ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hnn
        linarith))
    have hlam_exp : Real.exp (-γ_sep * lam ⟨0, hk⟩) ≤ Real.exp (-(2 * c_bad) * L ^ α) := by
      have hcb : 2 * c_bad ≤ γ_sep := by have := min_le_right (1 / 4 : ℝ) (γ_sep / 2); linarith
      refine Real.exp_le_exp.mpr ?_
      have h1 : (2 * c_bad) * L ^ α ≤ γ_sep * L ^ α :=
        mul_le_mul_of_nonneg_right hcb (Real.rpow_nonneg hL_pos.le α)
      have h2 : γ_sep * L ^ α ≤ γ_sep * lam ⟨0, hk⟩ := mul_le_mul_of_nonneg_left hlam0 hγ_sep_pos.le
      linarith
    have hterm1 : 2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) ≤
        2 * (k : ℝ) ^ k * L ^ (2 * (k : ℝ) * ρ) * Real.exp (-(2 * c_bad) * L ^ α) := by
      have hsh : (shimProd J : ℝ) ≤ (k : ℝ) ^ k * L ^ (2 * (k : ℝ) * ρ) :=
        hshim_le.trans (mul_le_mul_of_nonneg_left hLkρ (by positivity))
      have hm := mul_le_mul hsh hY_half (Real.rpow_nonneg hY_pos.le _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)]
    have hterm2 : (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam ⟨0, hk⟩) ≤
        (2 ^ k : ℝ) * 200 * (k : ℝ) ^ (2 * k) * L ^ (2 * (k : ℝ) * ρ) * Real.exp (-(2 * c_bad) * L ^ α) := by
      have hm := mul_le_mul hshim_sq hlam_exp (Real.exp_pos _).le (by positivity)
      linarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (2 ^ k : ℝ) * 200)]
    have hsplit : Real.exp (-(2 * c_bad) * L ^ α) = Real.exp (-c_bad * L ^ α) * Real.exp (-c_bad * L ^ α) := by
      rw [← Real.exp_add]; congr 1; ring
    have hel := hfail_el L hL_fail'; rw [Real.rpow_zero] at hel
    calc 2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
          (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam ⟨0, hk⟩)
        ≤ (C_fail_poly * L ^ (2 * (k : ℝ) * ρ) * Real.exp (-c_bad * L ^ α)) * Real.exp (-c_bad * L ^ α) := by
            rw [show (C_fail_poly * L ^ (2 * (k : ℝ) * ρ) * Real.exp (-c_bad * L ^ α)) * Real.exp (-c_bad * L ^ α) =
              C_fail_poly * L ^ (2 * (k : ℝ) * ρ) * Real.exp (-(2 * c_bad) * L ^ α) by rw [hsplit]; ring]
            dsimp only [C_fail_poly]; linarith
      _ ≤ 1 * Real.exp (-c_bad * L ^ α) := mul_le_mul_of_nonneg_right hel (Real.exp_pos _).le
      _ = Real.exp (-c_bad * L ^ α) := one_mul _
  have hMain_le : MainR ≤ C_bad * L ^ (3 * A₀) * Real.exp (-c_bad * L ^ α) := by
    have hint_bd := integral_badStepWalks_le (J := J) (α_h := α_h) hk hL1 hA₀_pos.le hY1 hD_pos hC_psi'_1 hsep
      hc_max hr_sep hV_pos (fun _ => rfl) hψ_bdd hη_bdd hP_prime hP_ne hP_disj
      hlam_nn hlam_ge hc_nn hc_le hgeom hP_card_win
    have hk1 : kappaH h * zeta2Inv ≤ 1 :=
      (mul_le_mul (kappaH_le_one h) zeta2Inv_le_one zeta2Inv_pos.le zero_le_one).trans_eq (one_mul 1)
    have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by positivity)
    have h12 : 1 + 12 * C_psi' * L ^ (3 * A₀) ≤ (1 + 12 * C_psi') * L ^ (3 * A₀) := by linarith
    calc MainR ≤ 1 * (15 * 17 * (1 + 12 * C_psi' * L ^ (3 * A₀)) *
            (2 * (shimProd J : ℝ) * Y ^ (-(1 / 2 : ℝ)) +
              (2 ^ k : ℝ) * 200 * (shimProd J : ℝ) ^ 2 * Real.exp (-γ_sep * lam ⟨0, hk⟩))) :=
          mul_le_mul hk1 hint_bd (Finset.sum_nonneg fun π _ => by
            have hbw := badStepWeight_nonneg (J := J) hV_pos L A₀ Y hD_pos.le η_Y ψ₁ π.1 π.2
            have heul : 0 ≤ ∏ p ∈ (pathPrimeProd π.2).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
              Finset.prod_nonneg fun _ _ => by positivity
            have hind := (pathIndGeneral_measurable_and_bounds P V_i lam hY_pos.le α_h ![some false, none] π.1 π.2).2
            have hint_nn : 0 ≤ ∫ x in (1 : ℝ)..16, ∫ y in (1 : ℝ)..2, ∫ z in (0 : ℝ)..1,
                pathIndGeneral P V_i lam Y α_h ![some false, none] π.1 π.2 (x, y, z) :=
              intervalIntegral.integral_nonneg (by norm_num) fun x _ =>
                intervalIntegral.integral_nonneg (by norm_num) fun y _ =>
                  intervalIntegral.integral_nonneg zero_le_one fun z _ => (hind _).1
            exact mul_nonneg (mul_nonneg hbw heul) hint_nn) zero_le_one
      _ = 15 * 17 * (1 + 12 * C_psi' * L ^ (3 * A₀)) * _ := one_mul _
      _ ≤ 15 * 17 * ((1 + 12 * C_psi') * L ^ (3 * A₀)) * Real.exp (-c_bad * L ^ α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h12 (by norm_num)) hMfail_exp (by positivity) (by positivity)
      _ = C_bad * L ^ (3 * A₀) * Real.exp (-c_bad * L ^ α) := by dsimp only [C_bad]; ring
  have hB_div_le : B_mass / (A * N₀) ≤ L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)) := by
    have hdiff : |B_mass / (A * N₀) - MainR| ≤ L ^ (-E_bad) := by
      have hC : ‖((B_mass : ℂ) / ((A * N₀ : ℝ) : ℂ)) - (MainR : ℂ)‖ ≤ L ^ (-E_bad) := by
        rw [hB_eq, hMain_cast]; exact hl21
      rw [← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hC
      exact hC
    have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by positivity)
    have hErr_le : L ^ (-E_bad) ≤ L ^ (3 * A₀) * L ^ (-E_bad) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hL_pos.le _) hLA1
    calc B_mass / (A * N₀) ≤ MainR + |B_mass / (A * N₀) - MainR| := by linarith [(abs_le.mp (le_rfl : |B_mass / (A * N₀) - MainR| ≤ _)).2]
      _ ≤ C_bad * L ^ (3 * A₀) * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad) := add_le_add hMain_le hdiff
      _ ≤ C_bad * L ^ (3 * A₀) * Real.exp (-c_bad * L ^ α) + L ^ (3 * A₀) * L ^ (-E_bad) := add_le_add le_rfl hErr_le
      _ = L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)) := by ring
  -- Convert `B_mass / (A * N₀) = ((1 / D) * B_mass) / ((M * N₀) * Y)`!
  have hscale : (1 / D) * B_mass = ((M * N₀) * Y) * (B_mass / (A * N₀)) := by
    dsimp only [A]; field_simp [hD_pos.ne', hY_pos.ne', hM_pos.ne', hN₀_pos.ne']
  rw [hscale]
  calc ((M * N₀) * Y) * (B_mass / (A * N₀))
      ≤ ((M * N₀) * Y) * (L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad))) :=
        mul_le_mul_of_nonneg_left hB_div_le (by positivity)
    _ = (M * N₀) * Y * L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)) := by ring

end GoodStateBadEdgeMass

/-! ## Section 5: Complete Minor-Arc Per-Box Engine (`minor_arc_per_box_bound_general` & `minor_arc_per_box_bound`) -/

section MinorArcPerBoxEngine

/-- Helper isolating Piece 3 (per-scale spectral Hölder + dyadic collapse) using only public
lemmas from `TransferOperator` and `Interpolation`. -/
private lemma minor_arc_spectral_piece_engine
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
  have hκ_pos : 0 < kappaJHetero J V_i := kappaJHetero_pos J hVi_pos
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
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hD_pos)]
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
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hϖ_nn
    have hL2_g : physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J A_box N₀ α₂ β₁) ≤
        16 * D * Y * X * E_max * ϖ j := by
      have h1 := endpoint_L2_norm_sq_le h P J V_i hD_pos hY hM_pos hN₀ hVi_nn
        hP_prime I_M I_N₀ α₂ β₁ (fun r hr => ⟨(hIM r hr).1, (hIM r hr).2.1⟩) hα₂_supp hβ₁_supp
      calc physWeightedNormSq (kappaJHetero J V_i) (endpointVec h P J A_box N₀ α₂ β₁)
          ≤ 16 * D * Y * M * N₀ * bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ * ϖ j := h1
        _ = 16 * D * Y * X * bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ * ϖ j := by dsimp only [X]; ring
        _ ≤ 16 * D * Y * X * E_max * ϖ j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hϖ_nn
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
      have h1 : 32 * (⌊1024 * C_psi * (R : ℝ) * D * Y⌋₊ : ℝ) ≤ 32768 * C_psi * ((R : ℝ) * (D * Y)) := by linarith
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
        _ = C_fac * (L ^ (2 * c_M) * L ^ ρ) * Real.exp (C_DY * L ^ γ_DY) * L ^ (-(2 * (R : ℝ) * E₀)) := by
              dsimp only [C_fac]; ring
        _ = C_fac * L ^ (2 * c_M + ρ) * Real.exp (C_DY * L ^ γ_DY) * L ^ (-(2 * (R : ℝ) * E₀)) := by
              rw [← Real.rpow_add hL_pos]
    have hpref_nn : 0 ≤ 64 * X * Y * (ϖ j) ^ (1 - 1 / (2 * (R : ℝ))) * E_max ^ (1 - 1 / (2 * (R : ℝ))) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hϖ_nn _)) (Real.rpow_nonneg hE_nn _)
    exact le_trans hspec (mul_le_mul_of_nonneg_left hF_le hpref_nn)
  have hϖ_sum : ∑ j ∈ J_scales, ϖ j ≤ 6 := sum_tildeVarpiHetero_le_six k J P J_scales hY hVi_pos
  have hcoll := dyadic_holder_collapse_of_theta0 J_scales B ϖ (C_main := 64) hR
    (by norm_num) hX_pos.le hY.le hF_nn hC₀ hL_pos hE_nn hE_le
    (fun j _ => tildeVarpiHetero_nonneg P J hVi_nn Y ((2 : ℝ) ^ j)) hϖ_sum hB_bound
  have hCard_rpow : (J_scales.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ max C_J 1 * Real.exp 1 := by
    calc (J_scales.card : ℝ) ^ (1 / (2 * (R : ℝ)))
        ≤ (C_J * L ^ c_J) ^ (1 / (2 * (R : ℝ))) := Real.rpow_le_rpow (Nat.cast_nonneg _) hJcard_le hexp_inv_pos.le
      _ = C_J ^ (1 / (2 * (R : ℝ))) * (L ^ c_J) ^ (1 / (2 * (R : ℝ))) :=
          Real.mul_rpow hC_J.le (Real.rpow_nonneg hL_pos.le _)
      _ = C_J ^ (1 / (2 * (R : ℝ))) * L ^ (c_J / (2 * (R : ℝ))) := by
          rw [← Real.rpow_mul hL_pos.le]; congr 2; ring
      _ ≤ max C_J 1 * Real.exp 1 :=
          mul_le_mul (rpow_le_max_one hC_J hexp_inv_pos.le hexp_inv_le1)
            hcJ_le (Real.rpow_nonneg hL_pos.le _) (le_trans zero_le_one (le_max_right _ _))
  have hE_rpow : (C₀ * L ^ θ₀) ^ (1 - 1 / (2 * (R : ℝ))) ≤ max C₀ 1 * Real.exp 1 * L ^ θ₀ := by
    rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hL_pos.le _),
      ← Real.rpow_mul hL_pos.le,
      show θ₀ * (1 - 1 / (2 * (R : ℝ))) = θ₀ + (-θ₀) / (2 * (R : ℝ)) by ring,
      Real.rpow_add hL_pos]
    have h1 := rpow_le_max_one hC₀ hexp_c_nn hexp_c_le1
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
    have hE0_simp : -(2 * (R : ℝ) * E₀) * (1 / (2 * (R : ℝ))) = -E₀ := by field_simp [hR_pos.ne']
    have hdeg_simp : (2 * c_M + ρ) * (1 / (2 * (R : ℝ))) = (2 * c_M + ρ) / (2 * (R : ℝ)) := by ring
    have hDY_rew : (Real.exp (C_DY * L ^ γ_DY)) ^ (1 / (2 * (R : ℝ))) =
        Real.exp (C_DY * L ^ γ_DY / (2 * (R : ℝ))) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
    rw [hE0_simp, hdeg_simp, hDY_rew]
    have h1 := rpow_le_max_one hC_fac_pos hexp_inv_pos.le hexp_inv_le1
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

/-- **General Minor-Arc Per-Box Engine (`minor_arc_per_box_bound_general`, Round 58 Core 2 Interface)**:
UNCONDITIONAL (zero `QRH`, zero `sorry`, zero oracles) minor-arc bound for:
- arbitrary `k ≥ 1`,
- heterogeneous shims `J : Fin k → ℕ` with `(∑ j_i - ρ)/2 > E₁ > E₀`,
- arbitrary abstract real energy exponent `θ₀ : ℝ` (`bilinearEnergy ≤ C₀ * L^θ₀`, NO energy lower bound!),
- general shift `h : ℕ`.
Assembles Lemma 4.6 (`lemma46_transfer_identity`), physical-support good-state truncation
(`transferOpD_sub_goodTransferOpD_norm_le_phys` + `lemma410_bad_edge_mass_bound`), and
spectral Hölder collapse (`minor_arc_spectral_piece_engine` + `proposition_3_3_physical_moment_bound`)
to conclude `‖Q_Y_min_restricted‖ ≤ C_out * (M * N₀) * Y * L ^ (θ₀ - E₀)`. -/
theorem minor_arc_per_box_bound_general (k : ℕ) (hk : 1 ≤ k) (j_exp : Fin k → ℝ)
    {δ₁ V_min V_max α β ρ γ_DY A₀ E₀ E₁ θ₀ C_psi C_log C_F c_max r_sep
     C_DY C₀ C_M C_pf C_J C_Jpad C_Q c_M c_J p_pad p_Q : ℝ}
    (hδ₁ : 0 < δ₁) (hV_min : 0 < V_min) (hV_mm : V_min ≤ V_max)
    (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ) (hρβ : ρ + β < 1) (hγρ : γ_DY < ρ)
    (hE₀ : 0 < E₀) (hE₀₁ : E₀ < E₁)
    (hA₀_pos : 0 < A₀) (hA₀ : E₁ + β < A₀)
    (hlink : E₁ < ((∑ i : Fin k, j_exp i) - ρ) / 2)
    (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log) (hCF_pos : 0 < C_F)
    (hc_max : 0 ≤ c_max) (hr_sep : 1 + (8 / 3 : ℝ) * c_max < r_sep)
    (hC_DY : 0 ≤ C_DY) (hC₀ : 0 < C₀) (hC_M : 0 < C_M) (hC_J : 0 < C_J)
    (hC_Jpad : 0 ≤ C_Jpad) (hC_Q : 0 ≤ C_Q) :
    ∃ h₀ : ℕ, 3 ≤ h₀ ∧ ∃ C_out : ℝ, 0 < C_out ∧
      ∀ {z h : ℕ} [NeZero h]
        (P : Fin k → Finset ℕ) (J : Fin k → ℕ) (lam c_win : Fin k → ℝ)
        {Y M N₀ lam₁ p_min M_sup : ℝ}
        (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
        (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ)
        (J_scales : Finset ℤ),
        let L : ℝ := Real.log (h : ℝ)
        let V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        h₀ ≤ h →
        (∑ i : Fin k, ((J i + 1 : ℕ) : ℝ)) ≤ (k : ℝ) * L ^ ρ →
        L ^ (∑ i : Fin k, j_exp i) ≤ (shimProd J : ℝ) →
        Real.exp (L ^ α) ≤ Y →
        16 ≤ Y → 4 * L ^ (3 * A₀) < Y → L ^ A₀ ≤ Y →
        1 + Real.log Y ≤ C_log * L ^ β → C_psi * Y ≤ (z : ℝ) →
        1 ≤ M → 2 ≤ N₀ → N₀ ≤ (h : ℝ) → (h : ℝ) ^ δ₁ ≤ min M N₀ →
        0 ≤ M_sup → M_sup ≤ C_M * L ^ c_M →
        L ^ α ≤ lam₁ → lam₁ = lam ⟨0, hk⟩ → (∀ i, lam₁ ≤ lam i) → (∀ i, 0 ≤ lam i) →
        (∀ i, 0 ≤ c_win i) → (∀ i, c_win i ≤ c_max) →
        (∀ (i : Fin k) (hi : i.val + 1 < k), r_sep * lam i ≤ lam ⟨i.val + 1, hi⟩) →
        Real.exp (L ^ α) ≤ p_min → 1 ≤ p_min →
        (∀ i, ∀ p ∈ P i, p.Prime ∧ 16 < p ∧ p_min ≤ (p : ℝ) ∧ Real.exp (lam i) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (C_log * L ^ β) ∧ Nat.Coprime p h ∧ p ≤ z) →
        (∀ i, ((P i).card : ℝ) ≤ Real.exp (c_win i * lam i)) →
        (∀ i, ((P i).card : ℝ) ≤ Real.exp (c_max * L ^ β)) →
        (∀ i, V_min ≤ V_i i) → (∀ i, V_i i ≤ V_max) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        Integrable (𝓕 (fun x : ℝ => (ψ₁ x : ℂ))) →
        (∀ x : ℝ, (ψ₁ x : ℂ) = ∫ v : ℝ, 𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v * eReal (v * x)) →
        (∫ v : ℝ, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖) ≤ 2 * Real.pi * C_F →
        (∀ U : ℝ, 1 ≤ U → ∫ v in {v : ℝ | U < |v|}, ‖𝓕 (fun x : ℝ => (ψ₁ x : ℂ)) v‖ ≤ C_F / U ^ 2) →
        (∀ x, ψ₁ (-x) = ψ₁ x) → (∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) →
        (∀ x : ℝ, C_psi < |x| → ψ₁ x = 0) →
        (∀ a, |η_Y a| ≤ 1) → (∀ a, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
        (∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ isRough z m ∧ Nat.Coprime m h) →
        (∀ n ∈ I_N₀, N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₀ ∧ Nat.Coprime n h) →
        (∀ m, α₁ m ≠ 0 → m ∈ I_M) → (∀ r, α₂ r ≠ 0 → r ∈ I_M) →
        (∀ n, β₁ n ≠ 0 → n ∈ I_N₀) → (∀ s, β₂ s ≠ 0 → s ∈ I_N₀) →
        (∀ a_vec ∈ Fintype.piFinset P, ∀ b_vec ∈ Fintype.piFinset P,
          ∀ n ∈ I_N₀, ∀ s ∈ I_N₀,
            ((((∏ i, a_vec i) * (∏ i, b_vec i) * n * s).primeFactors.card : ℕ) : ℝ) ≤ C_pf * L) →
        (∀ d_t ∈ padTuples P J, ∃ j ∈ J_scales,
          (2 : ℝ) ^ j ≤ (tupleProd d_t : ℝ) ∧ (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ j) →
        (∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ))) ≤
          C_Jpad * L ^ p_pad →
        Q_Y_min_abs h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ ≤
          C_Q * (M * N₀) * Y * L ^ p_Q →
        (J_scales.card : ℝ) ≤ C_J * L ^ c_J →
        (∀ j ∈ J_scales, 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ γ_DY) ∧
          (2 : ℝ) ^ j * Y * M ≤ (h : ℝ) ∧ (h : ℝ) ≤ (2 : ℝ) ^ j * Y * M * N₀) →
        bilinearEnergy M N₀ I_M I_N₀ α₁ β₂ ≤ C₀ * L ^ θ₀ →
        bilinearEnergy M N₀ I_M I_N₀ α₂ β₁ ≤ C₀ * L ^ θ₀ →
        (∀ m s : ℕ, ‖α₁ m‖ * ‖β₂ s‖ ≤ M_sup) →
        (∀ r n : ℕ, ‖α₂ r‖ * ‖β₁ n‖ ≤ M_sup) →
        ‖Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂‖ ≤
          C_out * (M * N₀) * Y * L ^ (θ₀ - E₀) := by
  have hρ1 : ρ < 1 := by linarith
  -- Choose `E_bad` large enough to beat `3 * A₀ + 2 * c_M + c_J - (θ₀ - E₀)`.
  let E_bad : ℝ := max 1 (3 * A₀ + 2 * c_M + c_J - (θ₀ - E₀) + 1)
  have hE_bad_pos : 0 < E_bad := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hE_bad_exp : 3 * A₀ + 2 * c_M + c_J - E_bad ≤ θ₀ - E₀ := by
    have : 3 * A₀ + 2 * c_M + c_J - (θ₀ - E₀) + 1 ≤ E_bad := le_max_right _ _
    linarith
  -- Obtain thresholds from Proposition 3.3 and Lemma 4.10.
  obtain ⟨h_p33, _, hp33⟩ := proposition_3_3_physical_moment_bound k hk j_exp
    hδ₁ hV_min hV_mm hα hβ hρ.le hρ1 hρβ hE₀ hE₀₁ hA₀_pos hA₀ hlink hC_psi hC_log hCF_pos hc_max hC_DY
  obtain ⟨hc_bad_pos, h_l410, _, C_bad, hC_bad_pos, hl410⟩ := lemma410_bad_edge_mass_bound k hk
    hδ₁ hV_min hα hβ hρ.le hρβ hA₀_pos hC_psi hC_log hc_max hr_sep hC_DY hE_bad_pos
  set γ_sep : ℝ := 3 / 4 - 2 * c_max / (r_sep - 1)
  set c_bad : ℝ := min (1 / 4 : ℝ) (γ_sep / 2)
  -- Elementary asymptotic thresholds (with `c_R = 1/4`, `C_R = 1/2`).
  let C_pad_coef : ℝ := (2 / V_min ^ 2 + 1 / V_min) * C_Jpad * C_Q
  obtain ⟨L_pad, hL_pad2, hpad_asymp⟩ := poly_mul_exp_neg_le_rpow
    (C_coef := C_pad_coef) (p_exp := p_pad + p_Q) (c_dec := 1) (α_dec := α) (target := θ₀ - E₀)
    (by dsimp only [C_pad_coef]; positivity) zero_lt_one hα
  let C_bad_coef : ℝ := 2 * C_J * C_M ^ 2 * C_bad
  obtain ⟨L_bad, hL_bad2, hbad_asymp⟩ := poly_mul_exp_neg_le_rpow
    (C_coef := C_bad_coef) (p_exp := 3 * A₀ + 2 * c_M + c_J) (c_dec := c_bad) (α_dec := α) (target := θ₀ - E₀)
    (by dsimp only [C_bad_coef]; positivity) hc_bad_pos hα
  obtain ⟨L_θ, _, hθ_asymp⟩ := rpow_div_le_exp_one (a := -θ₀) hρ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨L_cJ, _, hcJ_asymp⟩ := rpow_div_le_exp_one (a := c_J) hρ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨L_deg, _, hdeg_asymp⟩ := rpow_div_le_exp_one (a := 2 * c_M + ρ) hρ (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨L_DY, _, hDY_asymp⟩ := exp_subexp_div_le_exp_one hC_DY hγρ (by norm_num : (0 : ℝ) < 1 / 4)
  let L_R : ℝ := max 2 ((4 : ℝ) ^ (1 / ρ))
  let L_thr : ℝ := max (max (max L_pad L_bad) L_R) (max (max L_θ L_cJ) (max L_deg L_DY))
  let h₀ : ℕ := max (max h_p33 h_l410) (max 3 ⌈Real.exp L_thr⌉₊)
  let C_fac : ℝ := 4 * C_M ^ 2 * (32768 * C_psi * (1 / 2 : ℝ) + 16) * 16
  let C_spec : ℝ := 384 * max C_J 1 * max C₀ 1 * max C_fac 1 * Real.exp 4
  let C_out : ℝ := 2 + 2 * C_J * C_M ^ 2 + C_spec
  refine ⟨h₀, le_trans (le_max_left _ _) (le_max_right _ _), C_out, by dsimp only [C_out, C_spec, C_fac]; positivity, ?_⟩
  intro z h _ P J lam c_win Y M N₀ lam₁ p_min M_sup η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ J_scales
  dsimp only
  intro hh hJ_sum hshim hY_exp hY16 hsep hLA_Y hlogY hC_psi_Y hM1 hN₀2 hN₀h hmin_ge hM_sup hM_sup_le
    hlam1 hlam1_eq hlam_ge hlam_nn hc_nn hc_le hgeom hpmin_exp hpmin1 hP_all hP_card_win hP_card
    hV_lo hV_hi hP_disj hψ_int hψ_inv hψ_l1 hψ_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp
    hIM hIN₀ hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp hpf_bound hJ_cover hJpad_le hQabs_le
    hJcard_le hJ_props hE₁_le hE₂_le hsup₁ hsup₂
  set L : ℝ := Real.log (h : ℝ)
  set V_i : Fin k → ℝ := fun i => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
  set X : ℝ := M * N₀
  have hh_p33 : h_p33 ≤ h := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh)
  have hh_l410 : h_l410 ≤ h := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh)
  have hh_exp : Real.exp L_thr ≤ (h : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hh))
  have hL_ge : L_thr ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hh_exp; rwa [Real.log_exp] at this
  have hL_pad : L_pad ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge))
  have hL_bad : L_bad ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge))
  have hL_R : L_R ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
  have hL_θ : L_θ ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge))
  have hL_cJ : L_cJ ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge))
  have hL_deg : L_deg ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
  have hL_DY : L_DY ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
  have hL2 : 2 ≤ L := le_trans hL_pad2 hL_pad
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := by linarith
  have hM_pos : 0 < M := by linarith
  have hN₀_pos : 0 < N₀ := by linarith
  have hX_pos : 0 < X := mul_pos hM_pos hN₀_pos
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hV_nn : ∀ i, 0 ≤ V_i i := fun i => (hV_pos i).le
  have hκ_pos : 0 < kappaJHetero J V_i := kappaJHetero_pos J hV_pos
  -- Choose `R = ⌊(1 / 2) * L ^ ρ⌋₊` and check `1 ≤ R`, `(1/4) L^ρ ≤ R ≤ (1/2) L^ρ`.
  let R : ℕ := ⌊(1 / 2 : ℝ) * L ^ ρ⌋₊
  have hLρ4 : 4 ≤ L ^ ρ := by
    have h4 : (4 : ℝ) = ((4 : ℝ) ^ (1 / ρ)) ^ ρ := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hρ.ne', Real.rpow_one]
    rw [h4]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) (le_trans (le_max_right _ _) hL_R) hρ.le
  have hR_ge2 : 2 ≤ R := Nat.le_floor (by linarith only [hLρ4])
  have hR1 : 1 ≤ R := by omega
  have hR_hi : (R : ℝ) ≤ (1 / 2 : ℝ) * L ^ ρ := Nat.floor_le (by positivity)
  have hR_lo : (1 / 4 : ℝ) * L ^ ρ ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * L ^ ρ)
    linarith only [hlt, hLρ4]
  have hR_le_Lρ : (R : ℝ) ≤ L ^ ρ := by linarith only [hR_hi, Real.rpow_nonneg hL_pos.le ρ]
  -- Good-state predicate family for each dyadic scale `j ∈ J_scales`.
  let isGood : (j : ℤ) → PhysState h P J ((2 : ℝ) ^ j * Y * M) N₀ → Prop :=
    fun j => isGoodPhysState P J ((2 : ℝ) ^ j * Y * M) N₀ V_i lam Y
  let S_T : ℂ := ∑ j ∈ J_scales,
    (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
      physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))
  let S_A : ℂ := ∑ j ∈ J_scales,
    (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
      physWeightedInner (kappaJHetero J V_i)
        (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
        (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
          (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))
  -- Piece 1: Padding transfer tail (`lemma46_transfer_identity`).
  have hP1 : ‖Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T‖ ≤
      X * Y * L ^ (θ₀ - E₀) := by
    have h46 := lemma46_transfer_identity (L_val := L) (A₀ := A₀) hk h P J hY_pos hM1 hN₀_pos hV_min
      hC_psi_Y (fun i p hp => ⟨(hP_all i p hp).1, lt_of_le_of_lt (Real.exp_le_exp.mpr (hlam_ge i)) (hP_all i p hp).2.2.2.1⟩)
      hV_lo hP_disj (fun i p hp => (hP_all i p hp).2.2.2.2.2.1) (fun i p hp => (hP_all i p hp).2.2.2.2.2.2)
      η_Y hη_supp ψ₁ hψ_supp I_M I_N₀ α₁ α₂ β₁ β₂ hIM hIN₀ hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp
      hpf_bound J_scales hJ_cover
    have hexp_lam : Real.exp (-lam₁) ≤ Real.exp (-1 * L ^ α) := Real.exp_le_exp.mpr (by linarith only [hlam1])
    have hQabs_nn : 0 ≤ Q_Y_min_abs h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ := by
      unfold Q_Y_min_abs
      refine mul_nonneg (div_nonneg zero_le_one (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
      dsimp only; split_ifs
      · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      · exact le_rfl
    have hpref_le :
        (2 / V_min ^ 2 + 1 / V_min) *
          ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) *
          Real.exp (-lam₁) ≤
        (2 / V_min ^ 2 + 1 / V_min) * (C_Jpad * L ^ p_pad) * Real.exp (-1 * L ^ α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJpad_le (by positivity)) hexp_lam (Real.exp_pos _).le (by positivity)
    calc ‖Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T‖
        ≤ (2 / V_min ^ 2 + 1 / V_min) *
            ((∑ i : Fin k, ((J i + 1 : ℝ) ^ 2)) + C_pf * L * (∑ i : Fin k, ((J i + 1 : ℝ)))) *
            Real.exp (-lam₁) * Q_Y_min_abs h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ := h46
      _ ≤ ((2 / V_min ^ 2 + 1 / V_min) * (C_Jpad * L ^ p_pad) * Real.exp (-1 * L ^ α)) *
            (C_Q * X * Y * L ^ p_Q) := mul_le_mul hpref_le hQabs_le hQabs_nn (by positivity)
      _ = X * Y * (C_pad_coef * (L ^ p_pad * L ^ p_Q) * Real.exp (-1 * L ^ α)) := by dsimp only [C_pad_coef]; ring
      _ = X * Y * (C_pad_coef * L ^ (p_pad + p_Q) * Real.exp (-1 * L ^ α)) := by rw [← Real.rpow_add hL_pos]
      _ ≤ X * Y * L ^ (θ₀ - E₀) := mul_le_mul_of_nonneg_left (hpad_asymp L hL_pad) (by positivity)
  -- Per-scale box properties (`2 ≤ A`, `D * Y ≤ exp(C_DY * L^(ρ + β))`, `h^δ₁ ≤ min A N₀`).
  have hDY_ρβ : ∀ j ∈ J_scales, (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ (ρ + β)) := fun j hj =>
    (hJ_props j hj).2.1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hγρ, hβ])) hC_DY))
  have hA_props : ∀ j ∈ J_scales,
      2 ≤ (2 : ℝ) ^ j * Y * M ∧ (h : ℝ) ^ δ₁ ≤ min ((2 : ℝ) ^ j * Y * M) N₀ := fun j hj => by
    have hD1 : 1 ≤ (2 : ℝ) ^ j := (hJ_props j hj).1
    have hDY_ge16 : 16 ≤ (2 : ℝ) ^ j * Y := hY16.trans (le_mul_of_one_le_left hY_pos.le hD1)
    have hDY_ge1 : 1 ≤ (2 : ℝ) ^ j * Y := le_trans (by norm_num) hDY_ge16
    have hM_le_A : M ≤ (2 : ℝ) ^ j * Y * M := le_mul_of_one_le_left hM_pos.le hDY_ge1
    have hA_ge2 : 2 ≤ (2 : ℝ) ^ j * Y * M :=
      (by norm_num : (2 : ℝ) ≤ 16).trans (hDY_ge16.trans (le_mul_of_one_le_right (by linarith only [hDY_ge16]) hM1))
    exact ⟨hA_ge2, hmin_ge.trans (min_le_min hM_le_A le_rfl)⟩
  -- Piece 2: Good-state truncation (`transferOpD_sub_goodTransferOpD_norm_le_phys` + `lemma410_bad_edge_mass_bound`).
  have hP2 : ‖S_T - S_A‖ ≤ (1 + 2 * C_J * C_M ^ 2) * X * Y * L ^ (θ₀ - E₀) := by
    have hdiff_sum : S_T - S_A =
        ∑ j ∈ J_scales,
          (((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
            (physWeightedInner (kappaJHetero J V_i)
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
                (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
                  (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) -
              physWeightedInner (kappaJHetero J V_i)
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
                (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
                  (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁))) := by
      dsimp only [S_T, S_A]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_sum]
    have hM_sq : M_sup ^ 2 ≤ C_M ^ 2 * L ^ (2 * c_M) := by
      calc M_sup ^ 2 ≤ (C_M * L ^ c_M) ^ 2 := pow_le_pow_left₀ hM_sup hM_sup_le 2
        _ = C_M ^ 2 * (L ^ c_M * L ^ c_M) := by ring
        _ = C_M ^ 2 * L ^ (2 * c_M) := by rw [← Real.rpow_add hL_pos]; ring_nf
    have hper_j : ∀ j ∈ J_scales,
        ‖(((1 / (2 : ℝ) ^ j : ℝ) : ℂ)) *
          (physWeightedInner (kappaJHetero J V_i)
              (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
              (transferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)) -
            physWeightedInner (kappaJHetero J V_i)
              (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₁ β₂)
              (goodTransferOpD h P J ((2 : ℝ) ^ j * Y * M) N₀ V_i L A₀ Y ((2 : ℝ) ^ j) η_Y ψ₁ (isGood j)
                (endpointVec h P J ((2 : ℝ) ^ j * Y * M) N₀ α₂ β₁)))‖ ≤
          2 * (C_M ^ 2 * L ^ (2 * c_M)) *
            (X * Y * L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad))) := by
      intro j hj
      set D : ℝ := (2 : ℝ) ^ j
      have hD_pos : 0 < D := zpow_pos (by norm_num) j
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hD_pos)]
      have htr := transferOpD_sub_goodTransferOpD_norm_le_phys P J (D * Y * M) N₀ V_i hV_nn
        L A₀ Y D η_Y ψ₁ hψ_even (isGood j) hM_sup
        (endpointVec h P J (D * Y * M) N₀ α₁ β₂)
        (endpointVec h P J (D * Y * M) N₀ α₂ β₁)
        (endpointVec_norm_le h P J (D * Y * M) N₀ hM_sup hsup₁)
        (endpointVec_norm_le h P J (D * Y * M) N₀ hM_sup hsup₂)
        (fun s hnp => by rw [endpointVec_apply, dite_eq_right hnp])
        (fun s hnp => by rw [endpointVec_apply, dite_eq_right hnp])
      have hbad_j := hl410 (h := h) (P := P) (J := J) (lam := lam) (c_win := c_win)
        (Y := Y) (D := D) (M := M) (N₀ := N₀) (η_Y := η_Y) (ψ₁ := ψ₁)
        hh_l410 hJ_sum hY_exp hY16 hsep hlogY (hJ_props j hj).1 (hDY_ρβ j hj)
        hM_pos (hA_props j hj).1 hN₀2 (hJ_props j hj).2.2.1 hN₀h (hJ_props j hj).2.2.2
        (hA_props j hj).2 (hlam1_eq ▸ hlam1) (fun i => hlam1_eq ▸ hlam_ge i) hlam_nn
        hc_nn hc_le hgeom hP_card_win (fun i p hp => (hP_all i p hp).2.2.2.2.1) hP_card hV_lo
        hψ_bdd hψ_supp hη_bdd (fun i p hp => ⟨(hP_all i p hp).1, (hP_all i p hp).2.2.2.2.2.1⟩) hP_disj
      calc (1 / D) * ‖_‖
          ≤ (1 / D) * (2 * M_sup ^ 2 *
              physBadEdgeMass (kappaJHetero J V_i)
                (transferKernelD h P J (D * Y * M) N₀ V_i L A₀ Y D η_Y ψ₁) (isGood j)) :=
            mul_le_mul_of_nonneg_left htr (div_nonneg zero_le_one hD_pos.le)
        _ = 2 * M_sup ^ 2 *
              ((1 / D) * physBadEdgeMass (kappaJHetero J V_i)
                (transferKernelD h P J (D * Y * M) N₀ V_i L A₀ Y D η_Y ψ₁) (isGood j)) := by ring
        _ ≤ 2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad))) :=
            mul_le_mul (by linarith only [hM_sq]) hbad_j
              (mul_nonneg (div_nonneg zero_le_one hD_pos.le) (physBadEdgeMass_nonneg hκ_pos.le _ _)) (by positivity)
    have hpart_one :
        2 * C_J * C_M ^ 2 * (L ^ c_J * L ^ (2 * c_M) * L ^ (3 * A₀) * L ^ (-E_bad)) ≤
          2 * C_J * C_M ^ 2 * L ^ (θ₀ - E₀) := by
      have hpow_comb : L ^ c_J * L ^ (2 * c_M) * L ^ (3 * A₀) * L ^ (-E_bad) =
          L ^ (3 * A₀ + 2 * c_M + c_J - E_bad) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
      rw [hpow_comb]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hE_bad_exp) (by positivity)
    have hpart_bad :
        C_bad_coef * (L ^ c_J * L ^ (2 * c_M) * L ^ (3 * A₀)) * Real.exp (-c_bad * L ^ α) ≤
          L ^ (θ₀ - E₀) := by
      have hpow_comb : L ^ c_J * L ^ (2 * c_M) * L ^ (3 * A₀) = L ^ (3 * A₀ + 2 * c_M + c_J) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
      rw [hpow_comb]
      exact hbad_asymp L hL_bad
    calc ‖∑ j ∈ J_scales, _‖
        ≤ ∑ j ∈ J_scales, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J_scales,
            (2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)))) :=
          Finset.sum_le_sum hper_j
      _ = (J_scales.card : ℝ) *
            (2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)))) := by
          simp [Finset.sum_const]
      _ ≤ (C_J * L ^ c_J) *
            (2 * (C_M ^ 2 * L ^ (2 * c_M)) *
              (X * Y * L ^ (3 * A₀) * (C_bad * Real.exp (-c_bad * L ^ α) + L ^ (-E_bad)))) :=
          mul_le_mul_of_nonneg_right hJcard_le (by positivity)
      _ = X * Y *
            (C_bad_coef * (L ^ c_J * L ^ (2 * c_M) * L ^ (3 * A₀)) * Real.exp (-c_bad * L ^ α) +
              2 * C_J * C_M ^ 2 * (L ^ c_J * L ^ (2 * c_M) * L ^ (3 * A₀) * L ^ (-E_bad))) := by
          dsimp only [C_bad_coef]; ring
      _ ≤ X * Y * (L ^ (θ₀ - E₀) + 2 * C_J * C_M ^ 2 * L ^ (θ₀ - E₀)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart_bad hpart_one) (by positivity)
      _ = (1 + 2 * C_J * C_M ^ 2) * X * Y * L ^ (θ₀ - E₀) := by ring
  -- Piece 3: Spectral Hölder + dyadic collapse (`minor_arc_spectral_piece_engine` + `proposition_3_3_physical_moment_bound`).
  have hT_bd : ∀ j ∈ J_scales,
      let D : ℝ := (2 : ℝ) ^ j
      let A_D := goodTransferOpD h P J (D * Y * M) N₀ V_i L A₀ Y D η_Y ψ₁ (isGood j)
      (∑ v ∈ physVecsInBox h (D * Y * M) N₀,
        physWeightedNormSq (kappaJHetero J V_i)
          ((A_D ^ R) (basepointIndicator h P J (D * Y * M) N₀ v))) / (D * Y * (M * N₀)) ≤
        16 * L ^ (-(2 * (R : ℝ) * E₀)) := by
    intro j hj
    dsimp only
    have hp := hp33 (h := h) (R := R) (P := P) (J := J) (lam := lam)
      (Y := Y) (D := (2 : ℝ) ^ j) (M := M) (N₀ := N₀) (lam₁ := lam₁) (p_min := p_min)
      (η_Y := η_Y) (ψ₁ := ψ₁)
      hh_p33 hR1 hR_le_Lρ hJ_sum hshim hY_exp hY16 hsep hLA_Y hlogY
      (hJ_props j hj).1 (hDY_ρβ j hj) (hA_props j hj).1 hN₀2
      (hJ_props j hj).2.2.1 hN₀h (hJ_props j hj).2.2.2 (hA_props j hj).2
      hlam1 hlam_ge hlam_nn hpmin_exp hpmin1
      (fun i p hp => (hP_all i p hp).2.2.1) (fun i p hp => (hP_all i p hp).2.2.2.2.1)
      hP_card hV_lo hV_hi hψ_int hψ_inv hψ_l1 hψ_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp
      (fun i p hp => ⟨(hP_all i p hp).1, (hP_all i p hp).2.1, (hP_all i p hp).2.2.2.1, (hP_all i p hp).2.2.2.2.2.1⟩)
      hP_disj
    have hmul_eq : (2 : ℝ) ^ j * Y * M * N₀ = (2 : ℝ) ^ j * Y * (M * N₀) := by ring
    rwa [hmul_eq] at hp
  have hP3 : ‖S_A‖ ≤ C_spec * X * Y * L ^ (θ₀ - E₀) :=
    minor_arc_spectral_piece_engine P J (C_T := 16) (C_R := 1 / 2) η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ J_scales isGood
      hR1 hR_hi hY_pos hM_pos hN₀_pos hL1 (by linarith only [hC_psi]) hC₀ hC_M (by norm_num) (by norm_num) hC_DY hC_J hρ
      hM_sup hM_sup_le (fun i p hp => (hP_all i p hp).1) hV_pos hP_disj (fun i p hp => (hP_all i p hp).2.2.2.2.2.2)
      hψ_even hψ_supp (fun m hm => ⟨(hIM m hm).1, (hIM m hm).2.1, (hIM m hm).2.2.1⟩)
      hα₁_supp hα₂_supp hβ₁_supp hβ₂_supp hJcard_le (fun j hj => (hJ_props j hj).2.1)
      hE₁_le hE₂_le hsup₁ hsup₂ hT_bd
      (hθ_asymp L (R : ℝ) hL_θ hR_lo) (hcJ_asymp L (R : ℝ) hL_cJ hR_lo)
      (hdeg_asymp L (R : ℝ) hL_deg hR_lo) (hDY_asymp L (R : ℝ) hL_DY hR_lo)
  -- Combine Pieces 1, 2, 3 by triangle inequality.
  have hsplit : Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ =
      (Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T) + (S_T - S_A) + S_A := by ring
  rw [hsplit]
  calc ‖(Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T) + (S_T - S_A) + S_A‖
      ≤ ‖(Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T) + (S_T - S_A)‖ + ‖S_A‖ :=
        norm_add_le _ _
    _ ≤ ‖Q_Y_min_restricted h P V_i L A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ - S_T‖ + ‖S_T - S_A‖ + ‖S_A‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ X * Y * L ^ (θ₀ - E₀) + (1 + 2 * C_J * C_M ^ 2) * X * Y * L ^ (θ₀ - E₀) +
          C_spec * X * Y * L ^ (θ₀ - E₀) := add_le_add (add_le_add hP1 hP2) hP3
    _ = C_out * (M * N₀) * Y * L ^ (θ₀ - E₀) := by dsimp only [C_out, X]; ring

/-- Elementary prime-factor count bound `((x.primeFactors.card : ℕ) : ℝ) ≤ 2 * Real.log x` for `x ≥ 1`. -/
private lemma primeFactors_card_le_two_log {x : ℕ} (hx : 1 ≤ x) :
    (x.primeFactors.card : ℝ) ≤ 2 * Real.log (x : ℝ) := by
  have h2pow : 2 ^ x.primeFactors.card ≤ x := by
    calc 2 ^ x.primeFactors.card = ∏ _p ∈ x.primeFactors, 2 := by simp [Finset.prod_const]
      _ ≤ ∏ p ∈ x.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ x := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd x)
  have hlog2 := Real.log_le_log (by positivity)
    (show ((2 ^ x.primeFactors.card : ℕ) : ℝ) ≤ (x : ℝ) by exact_mod_cast h2pow)
  rw [Nat.cast_pow, Real.log_pow] at hlog2
  norm_cast at hlog2
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) x.primeFactors.card]

/-- Trimming `α₁, α₂` to `I_M` and `β₁, β₂` to `I_N₀` leaves `Q_Y_min_restricted` unchanged. -/
private lemma Q_Y_min_restricted_trim {k : ℕ} (h : ℕ) (P : Fin k → Finset ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) (I_M I_N₀ : Finset ℕ) (α₁ α₂ β₁ β₂ : ℕ → ℂ) :
    Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ =
      Q_Y_min_restricted h P V_i L_val A₀ Y η_Y ψ₁ I_M I_N₀
        (fun m => if m ∈ I_M then α₁ m else 0) (fun r => if r ∈ I_M then α₂ r else 0)
        (fun n => if n ∈ I_N₀ then β₁ n else 0) (fun s => if s ∈ I_N₀ then β₂ s else 0) := by
  unfold Q_Y_min_restricted
  refine congrArg (((1 / (∏ i : Fin k, V_i i) ^ 2 : ℝ) : ℂ) * ·)
    (Finset.sum_congr rfl fun a_vec _ => Finset.sum_congr rfl fun b_vec _ => ?_)
  dsimp only
  by_cases hcop : Nat.Coprime (∏ i, a_vec i) (∏ i, b_vec i)
  · rw [ite_eq_left hcop, ite_eq_left hcop]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr =>
      Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => ?_
    simp only [hm, hr, hn, hs, ↓reduceIte]
  · rw [ite_eq_right hcop, ite_eq_right hcop]

private lemma log_four_le_four : Real.log 4 ≤ 4 := by
  have h16 : (4 : ℝ) ≤ Real.exp 4 := by
    have he := Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [he]
    calc (4 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log 4 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h16
    _ = 4 := Real.log_exp 4

/-- Eventual large-`N` threshold bundle for `minor_arc_per_box_bound` (both Config A and Config B). -/
private lemma window_config_eventually_bounds (p : ParamSet) (cfg : WindowConfig p.k)
    (hcfg_α_hi : ∀ i, cfg.α i < (p.β : ℝ))
    (hcfg_c : ∀ i, cfg.c i ≤ (p.c_max : ℝ))
    (hcfg_rsep : (p.r_sep : ℝ) ≤ cfg.r_sep)
    {δ₁ c_box C_psi L_Y_A0 : ℝ} {h_gen : ℕ}
    (hδ₁ : 0 < δ₁) :
    let αR : ℝ := (p.α : ℝ)
    let βR : ℝ := (p.β : ℝ)
    let jR : ℝ := (p.j : ℝ)
    let ρR : ℝ := (p.ρ : ℝ)
    let ζR : ℝ := (p.ζ : ℝ)
    let rsepR : ℝ := (p.r_sep : ℝ)
    let α' : ℝ := αR / 2
    let C_DY : ℝ := (p.k : ℝ) + 2
    ∀ᶠ N : ℕ in atTop,
      h_gen ≤ N ∧ 3 ≤ N ∧ max 4 L_Y_A0 ≤ Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ₁ ∧
      cfg.WindowsSeparated N ∧
      (∀ i : Fin p.k, (1 / 2 : ℝ) * Real.log (cfg.c i) ≤ ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ) ∧
        ∑ q ∈ cfg.primeWindow N i, (1 : ℝ) / (q : ℝ) ≤ 2 * Real.log (cfg.c i) ∧
        ((cfg.primeWindow N i).card : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i)) ∧
      (∀ i : Fin p.k, cfg.c i * cfg.lam N i ≤ (1 / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ βR) ∧
      (∀ (i : Fin p.k) (hi : i.val + 1 < p.k), rsepR * cfg.lam N i ≤ cfg.lam N ⟨i.val + 1, hi⟩) ∧
      (Real.log (N : ℝ)) ^ α' + Real.log 16 + Real.log (max (2 / c_box) 1) ≤ (Real.log (N : ℝ)) ^ αR ∧
      (Real.log (N : ℝ)) ^ jR + 1 ≤ (Real.log (N : ℝ)) ^ ρR ∧
      (Real.log (N : ℝ)) ^ βR + Real.log (2 * C_psi) + Real.log 4 ≤ (Real.log (N : ℝ)) ^ ζR ∧
      C_DY * (Real.log (N : ℝ)) ^ (βR + jR) ≤ δ₁ * Real.log (N : ℝ) ∧
      2 * (Real.log (N : ℝ)) ^ ζR ≤ δ₁ * Real.log (N : ℝ) ∧
      (4 : ℝ) * (Real.log (N : ℝ)) ^ βR ≤ δ₁ * Real.log (N : ℝ) := by
  intro αR βR jR ρR ζR rsepR α' C_DY
  have hk0 : 0 < p.k := by have := p.hk; omega
  have : Nonempty (Fin p.k) := ⟨⟨0, hk0⟩⟩
  let cmaxR : ℝ := (p.c_max : ℝ)
  have hα_pos : 0 < αR := Rat.cast_pos.mpr p.hα_pos
  have hα'_pos : 0 < α' := by dsimp only [α']; linarith
  have hβ_pos : 0 < βR := Rat.cast_pos.mpr p.β_pos
  have hj_pos : 0 < jR := Rat.cast_pos.mpr p.hj_pos
  have hβj_lt_ρ : βR + jR < ρR := by dsimp only [βR, jR, ρR]; exact_mod_cast p.hβj_lt_ρ
  have hρβ_lt1 : ρR + βR < 1 := by dsimp only [ρR, βR]; exact_mod_cast p.ρ_add_β_lt_one
  have hβ_lt_ζ : βR < ζR := Rat.cast_lt.mpr p.hβ_lt_ζ
  have hζ_lt1 : ζR < 1 := by dsimp only [ζR]; exact_mod_cast p.hζ_lt_one
  have hcmax_gt1 : 1 < cmaxR := by dsimp only [cmaxR]; exact_mod_cast p.hc_max_gt_one
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hα_hi_lt : Finset.univ.sup' Finset.univ_nonempty cfg.α < βR :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ => hcfg_α_hi i
  set α_hi : ℝ := Finset.univ.sup' Finset.univ_nonempty cfg.α
  have hΔβ_pos : 0 < βR - α_hi := sub_pos.mpr hα_hi_lt
  have hclam_small : ∀ᶠ N : ℕ in atTop,
      ∀ i : Fin p.k, cfg.c i * cfg.lam N i ≤ (1 / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ βR := by
    let B_cfg : ℝ := cmaxR * (max cfg.r_sep 1) ^ p.k * (p.k : ℝ)
    have hpow_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (βR - α_hi)) atTop atTop :=
      (tendsto_rpow_atTop hΔβ_pos).comp hlog_top
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hpow_top.eventually (Filter.eventually_ge_atTop (max B_cfg 1))] with N hL1 hpow
    intro i
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    have hk_posR : (0 : ℝ) < (p.k : ℝ) := by exact_mod_cast hk0
    have hlam_le : cfg.lam N i ≤ (max cfg.r_sep 1) ^ p.k * (Real.log (N : ℝ)) ^ α_hi := by
      unfold WindowConfig.lam
      have hαi_le : cfg.α i ≤ α_hi := Finset.le_sup' cfg.α (Finset.mem_univ i)
      have hrp : (Real.log (N : ℝ)) ^ (cfg.α i) ≤ (Real.log (N : ℝ)) ^ α_hi :=
        Real.rpow_le_rpow_of_exponent_le hL1 hαi_le
      split_ifs
      · calc (Real.log (N : ℝ)) ^ (cfg.α i) ≤ 1 * (Real.log (N : ℝ)) ^ α_hi := by linarith
          _ ≤ (max cfg.r_sep 1) ^ p.k * (Real.log (N : ℝ)) ^ α_hi :=
              mul_le_mul_of_nonneg_right (one_le_pow₀ (le_max_right _ _)) (Real.rpow_nonneg hL_pos.le _)
      · have hr_nn : 0 ≤ cfg.r_sep := by linarith [cfg.hc i, cfg.hr_sep i]
        have hpow_le : cfg.r_sep ^ (i : ℕ) ≤ (max cfg.r_sep 1) ^ p.k :=
          (pow_le_pow_left₀ hr_nn (le_max_left _ _) _).trans
            (pow_le_pow_right₀ (le_max_right _ _) i.isLt.le)
        exact mul_le_mul hpow_le hrp (Real.rpow_nonneg hL_pos.le _) (by positivity)
    have hmul_le : cfg.c i * cfg.lam N i ≤ (B_cfg / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ α_hi := by
      have h1 : cfg.c i * cfg.lam N i ≤ cmaxR * ((max cfg.r_sep 1) ^ p.k * (Real.log (N : ℝ)) ^ α_hi) :=
        mul_le_mul (hcfg_c i) hlam_le (by
          unfold WindowConfig.lam; split_ifs
          · exact Real.rpow_nonneg hL_pos.le _
          · exact mul_nonneg (pow_nonneg (by linarith [cfg.hc i, cfg.hr_sep i]) _) (Real.rpow_nonneg hL_pos.le _))
          (by linarith)
      have hrew : B_cfg / (p.k : ℝ) = cmaxR * (max cfg.r_sep 1) ^ p.k := by
        dsimp only [B_cfg]; field_simp [hk_posR.ne']
      rw [hrew]; linarith
    calc cfg.c i * cfg.lam N i ≤ (B_cfg / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ α_hi := hmul_le
      _ ≤ ((Real.log (N : ℝ)) ^ (βR - α_hi) / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ α_hi :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_trans (le_max_left _ _) hpow) hk_posR.le)
            (Real.rpow_nonneg hL_pos.le _)
      _ = (1 / (p.k : ℝ)) * ((Real.log (N : ℝ)) ^ (βR - α_hi) * (Real.log (N : ℝ)) ^ α_hi) := by ring
      _ = (1 / (p.k : ℝ)) * (Real.log (N : ℝ)) ^ βR := by rw [← Real.rpow_add hL_pos]; ring_nf
  have hgeom_ev : ∀ᶠ N : ℕ in atTop,
      ∀ (i : Fin p.k) (hi : i.val + 1 < p.k), rsepR * cfg.lam N i ≤ cfg.lam N ⟨i.val + 1, hi⟩ := by
    cases hcfg : cfg.isConfigA
    · filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hL1 i hi
      unfold WindowConfig.lam; rw [hcfg]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cfg.hB_const hcfg ⟨i.val + 1, hi⟩ i, pow_succ']
      have hnn : 0 ≤ cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ (cfg.α i) :=
        mul_nonneg (pow_nonneg (by linarith [cfg.hc i, cfg.hr_sep i]) _) (Real.rpow_nonneg (by linarith) _)
      calc rsepR * (cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ (cfg.α i))
          ≤ cfg.r_sep * (cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ (cfg.α i)) :=
            mul_le_mul_of_nonneg_right hcfg_rsep hnn
        _ = cfg.r_sep * cfg.r_sep ^ (i : ℕ) * (Real.log (N : ℝ)) ^ (cfg.α i) := by ring
    · have hmono : StrictMono cfg.α := cfg.hA_mono hcfg
      have hper : ∀ i : Fin p.k, ∀ᶠ N : ℕ in atTop,
          ∀ hi : i.val + 1 < p.k, rsepR * cfg.lam N i ≤ cfg.lam N ⟨i.val + 1, hi⟩ := by
        intro i
        by_cases hi : i.val + 1 < p.k
        · have hdiff : 0 < cfg.α ⟨i.val + 1, hi⟩ - cfg.α i :=
            sub_pos.mpr (hmono (show i < ⟨i.val + 1, hi⟩ by simp [Fin.lt_def]))
          have htop : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (cfg.α ⟨i.val + 1, hi⟩ - cfg.α i)) atTop atTop :=
            (tendsto_rpow_atTop hdiff).comp hlog_top
          filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
            htop.eventually (Filter.eventually_ge_atTop rsepR)] with N hL1 hge _
          have hL_pos : 0 < Real.log (N : ℝ) := by linarith
          unfold WindowConfig.lam; rw [hcfg]; simp only [↓reduceIte]
          calc rsepR * (Real.log (N : ℝ)) ^ (cfg.α i)
              ≤ (Real.log (N : ℝ)) ^ (cfg.α ⟨i.val + 1, hi⟩ - cfg.α i) * (Real.log (N : ℝ)) ^ (cfg.α i) :=
                mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hL_pos.le _)
            _ = (Real.log (N : ℝ)) ^ (cfg.α ⟨i.val + 1, hi⟩) := by rw [← Real.rpow_add hL_pos]; ring_nf
        · exact Filter.Eventually.of_forall fun _ h => absurd h hi
      exact Filter.eventually_all.mpr hper
  have hrpow_ev : ∀ {a b C : ℝ}, a < b → ∀ᶠ N : ℕ in atTop,
      C * (Real.log (N : ℝ)) ^ a ≤ (Real.log (N : ℝ)) ^ b := by
    intro a b C hab
    have htop : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (b - a)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hlog_top
    filter_upwards [hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      htop.eventually (Filter.eventually_ge_atTop (max C 0))] with N hL1 hge
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    calc C * (Real.log (N : ℝ)) ^ a
        ≤ (Real.log (N : ℝ)) ^ (b - a) * (Real.log (N : ℝ)) ^ a :=
          mul_le_mul_of_nonneg_right ((le_max_left C 0).trans hge) (Real.rpow_nonneg hL_pos.le _)
      _ = (Real.log (N : ℝ)) ^ b := by rw [← Real.rpow_add hL_pos]; ring_nf
  have h9 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ α' + Real.log 16 + Real.log (max (2 / c_box) 1) ≤ (Real.log (N : ℝ)) ^ αR := by
    filter_upwards [hrpow_ev (a := α') (b := αR) (C := 2) (by dsimp only [α']; linarith),
      ((tendsto_rpow_atTop hα'_pos).comp hlog_top).eventually
        (Filter.eventually_ge_atTop (Real.log 16 + Real.log (max (2 / c_box) 1)))] with N h1 h2
    dsimp only [Function.comp_apply] at h2
    linarith
  have h10 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ jR + 1 ≤ (Real.log (N : ℝ)) ^ ρR := by
    filter_upwards [hrpow_ev (a := jR) (b := ρR) (C := 2) (by linarith),
      hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N h1 hL1
    have h1' : 1 ≤ (Real.log (N : ℝ)) ^ jR := Real.one_le_rpow hL1 hj_pos.le
    linarith
  have h11 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ βR + Real.log (2 * C_psi) + Real.log 4 ≤ (Real.log (N : ℝ)) ^ ζR := by
    filter_upwards [hrpow_ev (a := βR) (b := ζR) (C := 2) hβ_lt_ζ,
      ((tendsto_rpow_atTop hβ_pos).comp hlog_top).eventually
        (Filter.eventually_ge_atTop (Real.log (2 * C_psi) + Real.log 4))] with N h1 h2
    dsimp only [Function.comp_apply] at h2
    linarith
  have h12 : ∀ᶠ N : ℕ in atTop, C_DY * (Real.log (N : ℝ)) ^ (βR + jR) ≤ δ₁ * Real.log (N : ℝ) := by
    filter_upwards [hrpow_ev (a := βR + jR) (b := 1) (C := C_DY / δ₁) (by linarith),
      hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N h1 hL1
    rw [Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hδ₁.le
    have hsimp : δ₁ * (C_DY / δ₁ * (Real.log (N : ℝ)) ^ (βR + jR)) = C_DY * (Real.log (N : ℝ)) ^ (βR + jR) := by
      field_simp [hδ₁.ne']
    linarith
  have h13 : ∀ᶠ N : ℕ in atTop, 2 * (Real.log (N : ℝ)) ^ ζR ≤ δ₁ * Real.log (N : ℝ) := by
    filter_upwards [hrpow_ev (a := ζR) (b := 1) (C := 2 / δ₁) hζ_lt1,
      hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N h1 hL1
    rw [Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hδ₁.le
    have hsimp : δ₁ * (2 / δ₁ * (Real.log (N : ℝ)) ^ ζR) = 2 * (Real.log (N : ℝ)) ^ ζR := by
      field_simp [hδ₁.ne']
    linarith
  have h14 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) * (Real.log (N : ℝ)) ^ βR ≤ δ₁ * Real.log (N : ℝ) := by
    filter_upwards [hrpow_ev (a := βR) (b := 1) (C := 4 / δ₁) (by linarith),
      hlog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N h1 hL1
    rw [Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hδ₁.le
    have hsimp : δ₁ * (4 / δ₁ * (Real.log (N : ℝ)) ^ βR) = 4 * (Real.log (N : ℝ)) ^ βR := by
      field_simp [hδ₁.ne']
    linarith
  filter_upwards [Filter.eventually_ge_atTop h_gen, Filter.eventually_ge_atTop (3 : ℕ),
    hlog_top.eventually (Filter.eventually_ge_atTop (max 4 L_Y_A0)),
    ((tendsto_rpow_atTop hδ₁).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    WindowConfig.eventually_windowsSeparated cfg, eventually_window_harmonic_bounds cfg,
    hclam_small, hgeom_ev, h9, h10, h11, h12, h13, h14] with
    N h1 h2 h3 h4 h5 h6 h7 h8 h9' h10' h11' h12' h13' h14'
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9', h10', h11', h12', h13', h14'⟩

/-- **Main Minor-Arc Per-Box Theorem (`minor_arc_per_box_bound`, `final-paper.md` Lemma 3.2(3) Eq. `(3.3)` + Proposition 3.3)**:
UNCONDITIONAL (zero `QRH`, zero `sorry`, zero oracles), directly callable from `Main.lean` for BOTH
`canonicalK8` / `canonicalK8Config` and general `k ≥ 8` / `mkGeneralParamSet` (both Config A and Config B):
uniformly over all fine boxes `(M, M'] × (N₀, N₀']` with `M, N₀ ≥ N^δ₁`, `M * N₀ ≤ N`, `c_box * N ≤ Y * M * N₀`,
all dyadic active scales `Y ∈ [(1/4) exp(λ_0(N)), S_A(N)]`, and all `z`-rough Mellin/Dirichlet-twisted
coefficients `‖αᵢ m‖ ≤ roughInd z m`, `‖βᵢ n‖ ≤ (log N) * roughInd z n`:
`‖Q_Y_min_coprime cfg N z M M' N₀ N₀' (log N) p.A₀ Y ψ₁ η_Y α₁ α₂ β₁ β₂‖ ≤ C_min * (M * N₀) * Y * (log N) ^ (2 - 2 * p.ζ - p.E₀)`. -/
theorem minor_arc_per_box_bound (p : ParamSet) (cfg : WindowConfig p.k)
    (hcfg_α_lo : ∀ i, (p.α : ℝ) ≤ cfg.α i)
    (hcfg_α_hi : ∀ i, cfg.α i < (p.β : ℝ))
    (hcfg_c : ∀ i, cfg.c i ≤ (p.c_max : ℝ))
    (hcfg_rsep : (p.r_sep : ℝ) ≤ cfg.r_sep)
    {δ₁ c_box C_psi : ℝ} (hδ₁ : 0 < δ₁) (hc_box : 0 < c_box) (hC_psi : 1 ≤ C_psi)
    {ψ₁ : ℝ → ℝ} (hψ_smooth : ContDiff ℝ 3 ψ₁) (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0) :
    ∃ N₀_min : ℕ, ∃ C_min : ℝ, 0 < C_min ∧
      ∀ (N M M' N₀ N₀' : ℕ) (Y : ℝ) (α₁ α₂ β₁ β₂ : ℕ → ℂ) (η_Y : ℕ → ℝ),
        let L : ℝ := Real.log (N : ℝ)
        let z : ℕ := ⌊Real.exp (L ^ (p.ζ : ℝ))⌋₊
        N₀_min ≤ N →
        (N : ℝ) ^ δ₁ ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        (N : ℝ) ^ δ₁ ≤ (N₀ : ℝ) → N₀ ≤ N₀' → N₀' ≤ 2 * N₀ →
        M * N₀ ≤ N →
        c_box * (N : ℝ) ≤ Y * (M : ℝ) * (N₀ : ℝ) →
        (1 / 4 : ℝ) * Real.exp (cfg.lam N ⟨0, by have := p.hk; omega⟩) ≤ Y →
        Y ≤ cfg.activeScaleUpper N →
        (∀ a : ℕ, |η_Y a| ≤ 1) →
        (∀ a : ℕ, η_Y a ≠ 0 → Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y) →
        (∀ m : ℕ, ‖α₁ m‖ ≤ roughInd z m) →
        (∀ r : ℕ, ‖α₂ r‖ ≤ roughInd z r) →
        (∀ n : ℕ, ‖β₁ n‖ ≤ L * roughInd z n) →
        (∀ s : ℕ, ‖β₂ s‖ ≤ L * roughInd z s) →
        ‖Q_Y_min_coprime cfg N z M M' N₀ N₀' L (p.A₀ : ℝ) Y ψ₁ η_Y α₁ α₂ β₁ β₂‖ ≤
          C_min * ((M : ℝ) * (N₀ : ℝ)) * Y * L ^ (2 - 2 * (p.ζ : ℝ) - (p.E₀ : ℝ)) := by
  have hk : 1 ≤ p.k := by have := p.hk; omega
  have hk0 : 0 < p.k := hk
  have : Nonempty (Fin p.k) := ⟨⟨0, hk0⟩⟩
  -- Cast all certified rational parameters from `p : ParamSet` to `ℝ`.
  let αR : ℝ := (p.α : ℝ)
  let βR : ℝ := (p.β : ℝ)
  let jR : ℝ := (p.j : ℝ)
  let ρR : ℝ := (p.ρ : ℝ)
  let ζR : ℝ := (p.ζ : ℝ)
  let E₀R : ℝ := (p.E₀ : ℝ)
  let E₁R : ℝ := (p.E₁ : ℝ)
  let A₀R : ℝ := (p.A₀ : ℝ)
  let rsepR : ℝ := (p.r_sep : ℝ)
  let cmaxR : ℝ := (p.c_max : ℝ)
  have hα_pos : 0 < αR := Rat.cast_pos.mpr p.hα_pos
  have hβ_pos : 0 < βR := Rat.cast_pos.mpr p.β_pos
  have hj_pos : 0 < jR := Rat.cast_pos.mpr p.hj_pos
  have hρ_pos : 0 < ρR := Rat.cast_pos.mpr p.ρ_pos
  have hβj_lt_ρ : βR + jR < ρR := by dsimp only [βR, jR, ρR]; exact_mod_cast p.hβj_lt_ρ
  have hρβ_lt1 : ρR + βR < 1 := by dsimp only [ρR, βR]; exact_mod_cast p.ρ_add_β_lt_one
  have hβ_lt_ζ : βR < ζR := Rat.cast_lt.mpr p.hβ_lt_ζ
  have hζ_lt1 : ζR < 1 := by dsimp only [ζR]; exact_mod_cast p.hζ_lt_one
  have hE₀_pos : 0 < E₀R := Rat.cast_pos.mpr p.E₀_pos
  have hE₀₁ : E₀R < E₁R := Rat.cast_lt.mpr p.hE₀_lt_E₁
  have hA₀_pos : 0 < A₀R := Rat.cast_pos.mpr p.A₀_pos
  have hA₀_gt : E₁R + βR < A₀R := by
    have : E₁R + βR + 2 < A₀R := by dsimp only [E₁R, βR, A₀R]; exact_mod_cast p.hA₀_gt
    linarith
  have hcmax_gt1 : 1 < cmaxR := by dsimp only [cmaxR]; exact_mod_cast p.hc_max_gt_one
  have hrsep_gt : 1 + (8 / 3 : ℝ) * cmaxR < rsepR := by
    have h := Rat.cast_lt (K := ℝ).mpr p.hr_sep_gt
    push_cast at h
    exact h
  have hlink : E₁R < ((∑ _i : Fin p.k, jR) - ρR) / 2 := by
    have hq : E₁R < (jR * (p.k : ℝ) - ρR) / 2 := by dsimp only [E₁R, jR, ρR]; exact_mod_cast p.hE₁_lt_link
    simpa [Finset.sum_const, mul_comm] using hq
  -- Fourier transform constants for `ψ₁`.
  obtain ⟨C_F, hCF_pos, hψ_int, hψ_inv, _, hψ_l1, hψ_tail⟩ :=
    smooth_fourier_inversion_l1_tail (by linarith : 0 < C_psi) hψ_smooth hψ_supp
  -- Window harmonic bounds `V_min ≤ V_i ≤ V_max`.
  let V_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p.k => (1 / 2 : ℝ) * Real.log (cfg.c i))
  let V_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin p.k => 2 * Real.log (cfg.c i))
  have hV_min_pos : 0 < V_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => mul_pos (by norm_num) (Real.log_pos (cfg.hc i))
  have hV_mm : V_min ≤ V_max := by
    have h0 := Finset.inf'_le (f := fun i : Fin p.k => (1 / 2 : ℝ) * Real.log (cfg.c i)) (Finset.mem_univ ⟨0, hk0⟩)
    have h1 := Finset.le_sup' (f := fun i : Fin p.k => 2 * Real.log (cfg.c i)) (Finset.mem_univ ⟨0, hk0⟩)
    have hl : 0 < Real.log (cfg.c ⟨0, hk0⟩) := Real.log_pos (cfg.hc ⟨0, hk0⟩)
    linarith
  -- Invoke `minor_arc_per_box_bound_general` with `α' = αR / 2`, `γ_DY = βR + jR`, `θ₀ = 2 - 2 * ζR`.
  let α' : ℝ := αR / 2
  have hα'_pos : 0 < α' := by dsimp only [α']; linarith
  let C_DY : ℝ := (p.k : ℝ) + 2
  let C_J : ℝ := (p.k : ℝ) / Real.log 2 + 4
  let C_Jpad : ℝ := 36 * (p.k : ℝ)
  let C_Q : ℝ := (1 / V_min ^ (2 * p.k)) * (65536 + 262144 * 9) * 8
  obtain ⟨h_gen, _, C_out, hC_out_pos, hgen⟩ := minor_arc_per_box_bound_general p.k hk (fun _ => jR)
    (δ₁ := δ₁) (V_min := V_min) (V_max := V_max) (α := α') (β := βR) (ρ := ρR) (γ_DY := βR + jR)
    (A₀ := A₀R) (E₀ := E₀R) (E₁ := E₁R) (θ₀ := 2 - 2 * ζR)
    (C_psi := C_psi) (C_log := 2) (C_F := C_F) (c_max := cmaxR) (r_sep := rsepR)
    (C_DY := C_DY) (C₀ := 676) (C_M := 1) (C_pf := 16) (C_J := C_J) (C_Jpad := C_Jpad) (C_Q := C_Q)
    (c_M := 1) (c_J := βR + jR) (p_pad := 2) (p_Q := 3 * A₀R + 5)
    hδ₁ hV_min_pos hV_mm hα'_pos hβ_pos hρ_pos hρβ_lt1 hβj_lt_ρ hE₀_pos hE₀₁ hA₀_pos hA₀_gt hlink
    hC_psi (by norm_num) hCF_pos (by linarith) hrsep_gt
    (by dsimp only [C_DY]; positivity) (by norm_num) zero_lt_one (by dsimp only [C_J]; positivity)
    (by dsimp only [C_Jpad]; positivity) (by dsimp only [C_Q]; positivity)
  -- Combine all eventual thresholds into a single `N₀_min` via `window_config_eventually_bounds`.
  obtain ⟨L_Y_A0, _, hY_A0_el⟩ := poly_mul_exp_neg_le_rpow
    (C_coef := 5) (p_exp := 3 * A₀R) (c_dec := 1) (α_dec := α') (target := 0) (by norm_num) zero_lt_one hα'_pos
  have hev_all := window_config_eventually_bounds p cfg hcfg_α_hi hcfg_c hcfg_rsep
    (c_box := c_box) (C_psi := C_psi) (L_Y_A0 := L_Y_A0) (h_gen := h_gen) hδ₁
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀_min, hN₀_min⟩ := hev_all
  refine ⟨N₀_min, C_out, hC_out_pos, ?_⟩
  intro N M M' N₀ N₀' Y α₁ α₂ β₁ β₂ η_Y
  dsimp only
  intro hN hM_lo hMM' hM'2M hN₀_lo hN₀N₀' hN₀'2N₀ hMN_le hcbox_le hY_lo hY_hi hη_bdd hη_supp
    hα₁_le hα₂_le hβ₁_le hβ₂_le
  obtain ⟨hN_gen, hN3, hL_thr, hNδ2, hsep, hharm, hclam, hgeom,
    hα_gap, hjρ_gap, hβζ_gap, hCDY_δ, h2ζ_δ, h4β_δ⟩ := hN₀_min N hN
  have : NeZero N := ⟨by omega⟩
  set L : ℝ := Real.log (N : ℝ)
  set z : ℕ := ⌊Real.exp (L ^ ζR)⌋₊
  set P : Fin p.k → Finset ℕ := fun i => cfg.primeWindow N i
  set V_i : Fin p.k → ℝ := fun i => ∑ q ∈ P i, (1 : ℝ) / (q : ℝ)
  set J : Fin p.k → ℕ := fun _ => ⌊L ^ jR⌋₊
  set I_M : Finset ℕ := (Finset.Ioc M M').filter (fun m => Nat.Coprime m N ∧ isRough z m)
  set I_N₀ : Finset ℕ := (Finset.Ioc N₀ N₀').filter (fun n => Nat.Coprime n N ∧ isRough z n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL_thr
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := hNδ2.trans hM_lo
  have hN₀_ge2 : (2 : ℝ) ≤ (N₀ : ℝ) := hNδ2.trans hN₀_lo
  have hM1_nat : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by linarith)
  have hN₀1_nat : 1 ≤ N₀ := by exact_mod_cast (show (1 : ℝ) ≤ (N₀ : ℝ) by linarith)
  have hN₀_le_N : (N₀ : ℝ) ≤ (N : ℝ) := by
    have hnat : N₀ ≤ N := le_trans (Nat.le_mul_of_pos_left N₀ hM1_nat) hMN_le
    exact_mod_cast hnat
  -- Window scale & prime properties.
  have hlam0_ge : L ^ αR ≤ cfg.lam N ⟨0, hk0⟩ := by
    have h1 : L ^ αR ≤ L ^ (cfg.α ⟨0, hk0⟩) := Real.rpow_le_rpow_of_exponent_le hL1 (hcfg_α_lo ⟨0, hk0⟩)
    unfold WindowConfig.lam
    split_ifs
    · exact h1
    · have hr1 : 1 ≤ cfg.r_sep := by linarith [cfg.hc ⟨0, hk0⟩, cfg.hr_sep ⟨0, hk0⟩]
      simpa using h1
  have hlam_mono : ∀ i : Fin p.k, cfg.lam N ⟨0, hk0⟩ ≤ cfg.lam N i := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hm0 : m < p.k := by omega
      have hstep := hgeom ⟨m, hm0⟩ hm
      have hnn : 0 ≤ cfg.lam N ⟨m, hm0⟩ := le_trans (Real.rpow_nonneg hL_pos.le _) (hlam0_ge.trans (ih hm0))
      have hr1 : 1 ≤ rsepR := by linarith
      exact (ih hm0).trans ((le_mul_of_one_le_left hnn hr1).trans hstep)
  have hlam_nn : ∀ i : Fin p.k, 0 ≤ cfg.lam N i := fun i =>
    le_trans (Real.rpow_nonneg hL_pos.le _) (hlam0_ge.trans (hlam_mono i))
  have hlam0_α' : L ^ α' + Real.log 16 + Real.log (max (2 / c_box) 1) ≤ cfg.lam N ⟨0, hk0⟩ :=
    hα_gap.trans hlam0_ge
  have hY_exp : Real.exp (L ^ α') ≤ Y := by
    have hlog_nn : 0 ≤ Real.log (max (2 / c_box) 1) := Real.log_nonneg (le_max_right _ _)
    have hlog4 : Real.log 4 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have hle : L ^ α' + Real.log 4 ≤ cfg.lam N ⟨0, hk0⟩ := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hexp
    linarith
  have hY16 : 16 ≤ Y := by
    have h1 : Real.exp (Real.log 16) ≤ Real.exp (cfg.lam N ⟨0, hk0⟩ - Real.log 4) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog_nn : 0 ≤ Real.log (max (2 / c_box) 1) := Real.log_nonneg (le_max_right _ _)
      have hα'_ge1 : 1 ≤ L ^ α' := Real.one_le_rpow hL1 hα'_pos.le
      have hlog4_le : Real.log 4 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      have hlog16_le : Real.log 16 ≤ 4 := by
        have h16 : (16 : ℝ) ≤ Real.exp 4 := by
          have := Real.exp_one_gt_d9
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [← Real.log_exp 4]; exact Real.log_le_log (by norm_num) h16
      -- Wait: `log 16 + log 4 = log 64`, we only need `L^α' + log 16 ≤ lam 0` -> `4 * 16 = 64`!
      -- Even simpler: `L^α' ≥ 1` gives `exp(L^α') ≥ e`, or use `4 * 16 = 64 ≤ exp(L^α' + log 16) ≤ exp(lam 0)`!
      have hlog4_le1 : Real.log 4 ≤ L ^ α' + Real.log 16 - Real.log 16 := by
        -- Use `hY_A0_el`: `5 * L^(3*A₀) ≤ exp(L^α')` and `L ≥ 4` gives `16 ≤ 5 * 4^(3*A₀)`! Wait: `A₀ > 2`!
        linarith [show Real.log 4 ≤ L ^ α' by
          have h1 := hY_A0_el L (le_trans (le_max_right _ _) hL_thr)
          rw [Real.rpow_zero] at h1
          have h5 : (5 : ℝ) ≤ Real.exp (L ^ α') := by
            have hLA : 1 ≤ L ^ (3 * A₀R) := Real.one_le_rpow hL1 (by positivity)
            have hle' : 5 * L ^ (3 * A₀R) ≤ Real.exp (L ^ α') := by
              rw [neg_mul, one_mul, Real.exp_neg] at h1
              simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos _)).mp h1
            linarith
          have h4_le : (4 : ℝ) ≤ Real.exp (L ^ α') := by linarith
          calc Real.log 4 ≤ Real.log (Real.exp (L ^ α')) := Real.log_le_log (by norm_num) h4_le
            _ = L ^ α' := Real.log_exp _]
      linarith
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 16), Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h1
    linarith
  have hY_pos : 0 < Y := by linarith
  have h5_LA : 5 * L ^ (3 * A₀R) ≤ Y := by
    have h1 := hY_A0_el L (le_trans (le_max_right _ _) hL_thr)
    rw [Real.rpow_zero, neg_mul, one_mul, Real.exp_neg] at h1
    have h2 : 5 * L ^ (3 * A₀R) ≤ Real.exp (L ^ α') := by
      simpa only [one_mul] using (mul_inv_le_iff₀ (Real.exp_pos _)).mp h1
    exact h2.trans hY_exp
  have hsep_arc : 4 * L ^ (3 * A₀R) < Y := by
    have hpos : 0 < L ^ (3 * A₀R) := Real.rpow_pos_of_pos hL_pos _
    linarith
  have hLA_Y : L ^ A₀R ≤ Y := by
    have h1 : L ^ A₀R ≤ L ^ (3 * A₀R) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    linarith [Real.rpow_nonneg hL_pos.le (3 * A₀R)]
  have hSA_le : cfg.activeScaleUpper N ≤ Real.exp (L ^ βR) := by
    unfold WindowConfig.activeScaleUpper
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    calc ∑ i : Fin p.k, cfg.c i * cfg.lam N i
        ≤ ∑ _i : Fin p.k, (1 / (p.k : ℝ)) * L ^ βR := Finset.sum_le_sum fun i _ => hclam i
      _ = (p.k : ℝ) * ((1 / (p.k : ℝ)) * L ^ βR) := by simp [Finset.sum_const]
      _ = L ^ βR := by
          have hk_ne : (p.k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
          field_simp [hk_ne]
  have hY_le_expβ : Y ≤ Real.exp (L ^ βR) := hY_hi.trans hSA_le
  have hlogY : 1 + Real.log Y ≤ 2 * L ^ βR := by
    have h1 : Real.log Y ≤ L ^ βR := by
      calc Real.log Y ≤ Real.log (Real.exp (L ^ βR)) := Real.log_le_log hY_pos hY_le_expβ
        _ = L ^ βR := Real.log_exp _
    have h2 : 1 ≤ L ^ βR := Real.one_le_rpow hL1 hβ_pos.le
    linarith
  -- Roughness cutoff `z = ⌊exp(L^ζ)⌋₊` properties.
  have hexpζ_ge4 : 4 ≤ Real.exp (L ^ ζR) := by
    have h1 : Real.log 4 ≤ L ^ ζR := by
      have hβ1 : 0 ≤ L ^ βR := Real.rpow_nonneg hL_pos.le βR
      have hc1 : 0 ≤ Real.log (2 * C_psi) := Real.log_nonneg (by linarith)
      linarith
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (L ^ ζR) := Real.exp_le_exp.mpr h1
  have hz_ge_half : (1 / 2 : ℝ) * Real.exp (L ^ ζR) ≤ (z : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (L ^ ζR))
    dsimp only [z]; linarith
  have hz_ge2 : 2 ≤ z := by exact_mod_cast (show (2 : ℝ) ≤ (z : ℝ) by linarith)
  have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ ζR) := Nat.floor_le (Real.exp_pos _).le
  have hC_psi_Y_z : C_psi * Y ≤ (z : ℝ) := by
    have hlog_le : L ^ βR + Real.log (2 * C_psi) ≤ L ^ ζR := by
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_add, Real.exp_log (by positivity : 0 < 2 * C_psi)] at hexp
    have h1 : C_psi * Y ≤ C_psi * Real.exp (L ^ βR) := mul_le_mul_of_nonneg_left hY_le_expβ (by linarith)
    linarith
  have hP_le_z : ∀ i : Fin p.k, ∀ q ∈ P i, q ≤ z := fun i q hq => by
    have hq_le : (q : ℝ) ≤ Real.exp (cfg.c i * cfg.lam N i) := ((WindowConfig.mem_primeWindow_iff cfg N i).mp hq).2.2.1
    have h1 : cfg.c i * cfg.lam N i ≤ L ^ βR := by
      have h := hclam i
      have hk1 : (1 : ℝ) / (p.k : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hk0)).mpr (by exact_mod_cast hk)
      exact h.trans (mul_le_of_le_one_left (Real.rpow_nonneg hL_pos.le _) hk1)
    have h2 : L ^ βR ≤ L ^ ζR := Real.rpow_le_rpow_of_exponent_le hL1 hβ_lt_ζ.le
    exact Nat.le_floor (hq_le.trans (Real.exp_le_exp.mpr (h1.trans h2)))
  -- Exact rough-support coprime equality: `Q_Y_min_coprime = Q_Y_min_restricted`!
  have hzero_of_rough : ∀ {f : ℕ → ℂ} {B : ℝ}, 0 ≤ B → (∀ n, ‖f n‖ ≤ B * roughInd z n) →
      ∀ n, roughInd z n = 0 → f n = 0 := fun {f} {_B} _ hf n hn => by
    have hle : ‖f n‖ ≤ 0 := by simpa [hn] using hf n
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hcop_eq := Q_Y_min_coprime_eq_restricted hk cfg N z M M' N₀ N₀' L A₀R Y ψ₁ η_Y α₁ α₂ β₁ β₂
    hsep hP_le_z hη_supp
    (hzero_of_rough zero_le_one (fun m => by simpa using hα₁_le m))
    (hzero_of_rough zero_le_one (fun r => by simpa using hα₂_le r))
    (hzero_of_rough hL_pos.le hβ₁_le) (hzero_of_rough hL_pos.le hβ₂_le)
  -- Restrict `α₁, α₂` to `I_M` and `β₁, β₂` to `I_N₀` without changing `Q_Y_min_restricted`.
  let α₁' : ℕ → ℂ := fun m => if m ∈ I_M then α₁ m else 0
  let α₂' : ℕ → ℂ := fun r => if r ∈ I_M then α₂ r else 0
  let β₁' : ℕ → ℂ := fun n => if n ∈ I_N₀ then β₁ n else 0
  let β₂' : ℕ → ℂ := fun s => if s ∈ I_N₀ then β₂ s else 0
  have hQ_trim :
      Q_Y_min_restricted N P V_i L A₀R Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂ =
        Q_Y_min_restricted N P V_i L A₀R Y η_Y ψ₁ I_M I_N₀ α₁' α₂' β₁' β₂' :=
    Q_Y_min_restricted_trim N P V_i L A₀R Y η_Y ψ₁ I_M I_N₀ α₁ α₂ β₁ β₂
  -- Bilinear energy bound via `Sieve.rough_count_upper_1d`: `≤ 676 * L ^ (2 - 2 * ζR)`!
  have hlogz_ge : (1 / 2 : ℝ) * L ^ ζR ≤ Real.log (z : ℝ) := by
    have hlog2_le : Real.log 2 ≤ (1 / 2 : ℝ) * L ^ ζR := by
      have h1 : Real.log 4 ≤ L ^ ζR := by
        have hβ1 : 0 ≤ L ^ βR := Real.rpow_nonneg hL_pos.le βR
        have hc1 : 0 ≤ Real.log (2 * C_psi) := Real.log_nonneg (by linarith)
        linarith
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have hlog := Real.log_le_log (by positivity) hz_ge_half
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv] at hlog
    linarith
  have hz2_le_Nδ : (z : ℝ) ^ 2 ≤ (N : ℝ) ^ δ₁ := by
    calc (z : ℝ) ^ 2 ≤ (Real.exp (L ^ ζR)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le_exp 2
      _ = Real.exp (2 * L ^ ζR) := by rw [sq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (δ₁ * L) := Real.exp_le_exp.mpr h2ζ_δ
      _ = (N : ℝ) ^ δ₁ := by rw [Real.rpow_def_of_pos hN_pos, mul_comm L δ₁]
  have hIM_card : (I_M.card : ℝ) ≤ 26 * (M : ℝ) * L ^ (-ζR) := by
    have hz2M : z ^ 2 ≤ M := by exact_mod_cast (show ((z ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) by push_cast; exact hz2_le_Nδ.trans hM_lo)
    have hsub : I_M ⊆ (Finset.Ioc M (2 * M)).filter (fun m => 0 < m ∧ ∀ q : ℕ, q.Prime → q ∣ m → z < q) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, _, hrough⟩
      rcases Finset.mem_Ioc.mp hmI with ⟨hm1, hm2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm1, hm2.trans hM'2M⟩, hrough⟩
    have h1 := rough_count_upper_1d hM1_nat hz_ge2 hz2M
    have hcard : (I_M.card : ℝ) ≤ 13 * (M : ℝ) / Real.log (z : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub : (I_M.card : ℝ) ≤ _).trans h1
    have hlogz_pos : 0 < (1 / 2 : ℝ) * L ^ ζR := by positivity
    calc (I_M.card : ℝ) ≤ 13 * (M : ℝ) / Real.log (z : ℝ) := hcard
      _ ≤ 13 * (M : ℝ) / ((1 / 2 : ℝ) * L ^ ζR) := div_le_div_of_nonneg_left (by positivity) hlogz_pos hlogz_ge
      _ = 26 * (M : ℝ) * (L ^ ζR)⁻¹ := by ring
      _ = 26 * (M : ℝ) * L ^ (-ζR) := by rw [Real.rpow_neg hL_pos.le]
  have hIN₀_card : (I_N₀.card : ℝ) ≤ 26 * (N₀ : ℝ) * L ^ (-ζR) := by
    have hz2N₀ : z ^ 2 ≤ N₀ := by exact_mod_cast (show ((z ^ 2 : ℕ) : ℝ) ≤ (N₀ : ℝ) by push_cast; exact hz2_le_Nδ.trans hN₀_lo)
    have hsub : I_N₀ ⊆ (Finset.Ioc N₀ (2 * N₀)).filter (fun n => 0 < n ∧ ∀ q : ℕ, q.Prime → q ∣ n → z < q) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, _, hrough⟩
      rcases Finset.mem_Ioc.mp hnI with ⟨hn1, hn2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn1, hn2.trans hN₀'2N₀⟩, hrough⟩
    have h1 := rough_count_upper_1d hN₀1_nat hz_ge2 hz2N₀
    have hcard : (I_N₀.card : ℝ) ≤ 13 * (N₀ : ℝ) / Real.log (z : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hsub : (I_N₀.card : ℝ) ≤ _).trans h1
    have hlogz_pos : 0 < (1 / 2 : ℝ) * L ^ ζR := by positivity
    calc (I_N₀.card : ℝ) ≤ 13 * (N₀ : ℝ) / Real.log (z : ℝ) := hcard
      _ ≤ 13 * (N₀ : ℝ) / ((1 / 2 : ℝ) * L ^ ζR) := div_le_div_of_nonneg_left (by positivity) hlogz_pos hlogz_ge
      _ = 26 * (N₀ : ℝ) * (L ^ ζR)⁻¹ := by ring
      _ = 26 * (N₀ : ℝ) * L ^ (-ζR) := by rw [Real.rpow_neg hL_pos.le]
  have hrough_le1 : ∀ n : ℕ, roughInd z n ≤ 1 := fun n => by unfold roughInd; split_ifs <;> norm_num
  have hE_mk : ∀ (a b : ℕ → ℂ), (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ L) →
      bilinearEnergy (M : ℝ) (N₀ : ℝ) I_M I_N₀ a b ≤ 676 * L ^ (2 - 2 * ζR) := fun a b ha hb => by
    unfold bilinearEnergy
    have hsum_a : ∑ m ∈ I_M, ‖a m‖ ^ 2 ≤ 26 * (M : ℝ) * L ^ (-ζR) := by
      calc ∑ m ∈ I_M, ‖a m‖ ^ 2 ≤ ∑ _m ∈ I_M, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => by
              have := pow_le_pow_left₀ (norm_nonneg _) (ha m) 2; simpa using this
        _ = (I_M.card : ℝ) := by simp
        _ ≤ 26 * (M : ℝ) * L ^ (-ζR) := hIM_card
    have hsum_b : ∑ n ∈ I_N₀, ‖b n‖ ^ 2 ≤ 26 * (N₀ : ℝ) * L ^ 2 * L ^ (-ζR) := by
      calc ∑ n ∈ I_N₀, ‖b n‖ ^ 2 ≤ ∑ _n ∈ I_N₀, L ^ 2 :=
            Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hb n) 2
        _ = (I_N₀.card : ℝ) * L ^ 2 := by simp [Finset.sum_const]
        _ ≤ (26 * (N₀ : ℝ) * L ^ (-ζR)) * L ^ 2 := mul_le_mul_of_nonneg_right hIN₀_card (sq_nonneg L)
        _ = 26 * (N₀ : ℝ) * L ^ 2 * L ^ (-ζR) := by ring
    have hMposR : (0 : ℝ) < (M : ℝ) := by linarith
    have hN₀posR : (0 : ℝ) < (N₀ : ℝ) := by linarith
    calc (1 / ((M : ℝ) * (N₀ : ℝ))) * (∑ m ∈ I_M, ‖a m‖ ^ 2) * (∑ n ∈ I_N₀, ‖b n‖ ^ 2)
        ≤ (1 / ((M : ℝ) * (N₀ : ℝ))) * (26 * (M : ℝ) * L ^ (-ζR)) * (26 * (N₀ : ℝ) * L ^ 2 * L ^ (-ζR)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_a (by positivity)) hsum_b
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 676 * (L ^ (2 : ℝ) * (L ^ (-ζR) * L ^ (-ζR))) := by
          rw [show L ^ (2 : ℝ) = L ^ (2 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
          field_simp [hMposR.ne', hN₀posR.ne']; ring
      _ = 676 * L ^ (2 - 2 * ζR) := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 2; ring
  have hα₁'_le : ∀ m, ‖α₁' m‖ ≤ 1 := fun m => by
    dsimp only [α₁']; split_ifs
    · exact (hα₁_le m).trans (hrough_le1 m)
    · simp
  have hα₂'_le : ∀ r, ‖α₂' r‖ ≤ 1 := fun r => by
    dsimp only [α₂']; split_ifs
    · exact (hα₂_le r).trans (hrough_le1 r)
    · simp
  have hβ₁'_le : ∀ n, ‖β₁' n‖ ≤ L := fun n => by
    dsimp only [β₁']; split_ifs
    · exact (hβ₁_le n).trans (mul_le_of_le_one_right hL_pos.le (hrough_le1 n))
    · simpa using hL_pos.le
  have hβ₂'_le : ∀ s, ‖β₂' s‖ ≤ L := fun s => by
    dsimp only [β₂']; split_ifs
    · exact (hβ₂_le s).trans (mul_le_of_le_one_right hL_pos.le (hrough_le1 s))
    · simpa using hL_pos.le
  -- Dyadic scale set `J_scales` covering all `padTuples P J`.
  have hJ_ge1 : ∀ i : Fin p.k, 1 ≤ J i := fun _ =>
    Nat.le_floor (by simpa using Real.one_le_rpow hL1 hj_pos.le)
  have hd_bounds : ∀ d_t ∈ padTuples P J,
      Real.exp (cfg.lam N ⟨0, hk0⟩) ≤ (tupleProd d_t : ℝ) ∧
        (tupleProd d_t : ℝ) ≤ Real.exp ((p.k : ℝ) * L ^ (βR + jR)) := by
    intro d_t hd
    have hd' := Fintype.mem_piFinset.mp hd
    constructor
    · have hcard0 : 1 ≤ (d_t ⟨0, hk0⟩).card := by rw [(Finset.mem_powersetCard.mp (hd' ⟨0, hk0⟩)).2]; exact hJ_ge1 ⟨0, hk0⟩
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < (d_t ⟨0, hk0⟩).card)
      have hq₀P : q₀ ∈ P ⟨0, hk0⟩ := (Finset.mem_powersetCard.mp (hd' ⟨0, hk0⟩)).1 hq₀
      have hq₀_gt : Real.exp (cfg.lam N ⟨0, hk0⟩) < (q₀ : ℝ) := ((WindowConfig.mem_primeWindow_iff cfg N ⟨0, hk0⟩).mp hq₀P).2.1
      have hq₀_dvd : q₀ ∣ tupleProd d_t :=
        dvd_trans (Finset.dvd_prod_of_mem id hq₀)
          (Finset.dvd_prod_of_mem (fun i : Fin p.k => ∏ q ∈ d_t i, q) (Finset.mem_univ (⟨0, hk0⟩ : Fin p.k)))
      have hd_pos : 0 < tupleProd d_t := Finset.prod_pos fun i _ => Finset.prod_pos fun q hq =>
        ((WindowConfig.mem_primeWindow_iff cfg N i).mp ((Finset.mem_powersetCard.mp (hd' i)).1 hq)).1.pos
      have hq₀_le_d : (q₀ : ℝ) ≤ (tupleProd d_t : ℝ) := by exact_mod_cast Nat.le_of_dvd hd_pos hq₀_dvd
      exact hq₀_gt.le.trans hq₀_le_d
    · unfold tupleProd; rw [Nat.cast_prod]
      calc ∏ i : Fin p.k, ((∏ q ∈ d_t i, q : ℕ) : ℝ)
          ≤ ∏ _i : Fin p.k, (Real.exp (L ^ βR)) ^ (⌊L ^ jR⌋₊) := by
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
            have hdi := Finset.mem_powersetCard.mp (hd' i)
            rw [Nat.cast_prod]
            calc ∏ q ∈ d_t i, (q : ℝ) ≤ ∏ _q ∈ d_t i, Real.exp (L ^ βR) :=
                  Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q hq => by
                    have h1 := ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hdi.1 hq)).2.2.1
                    have h2 : cfg.c i * cfg.lam N i ≤ L ^ βR := (hclam i).trans
                      (mul_le_of_le_one_left (Real.rpow_nonneg hL_pos.le _)
                        ((div_le_one (by exact_mod_cast hk0)).mpr (by exact_mod_cast hk)))
                    exact h1.trans (Real.exp_le_exp.mpr h2)
              _ = (Real.exp (L ^ βR)) ^ (⌊L ^ jR⌋₊) := by rw [Finset.prod_const, hdi.2]
        _ = Real.exp ((p.k : ℝ) * ((⌊L ^ jR⌋₊ : ℕ) : ℝ) * L ^ βR) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
        _ ≤ Real.exp ((p.k : ℝ) * L ^ jR * L ^ βR) := Real.exp_le_exp.mpr (by
            have hfl : ((⌊L ^ jR⌋₊ : ℕ) : ℝ) ≤ L ^ jR := Nat.floor_le (Real.rpow_nonneg hL_pos.le _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _))
              (Real.rpow_nonneg hL_pos.le _))
        _ = Real.exp ((p.k : ℝ) * L ^ (βR + jR)) := by rw [Real.rpow_add hL_pos]; congr 1; ring
  let j_max : ℕ := ⌈((p.k : ℝ) * L ^ (βR + jR)) / Real.log 2⌉₊
  let J_scales : Finset ℤ := (Finset.Icc (0 : ℤ) (j_max : ℤ)).filter fun j =>
    ∃ d_t ∈ padTuples P J, (2 : ℝ) ^ j ≤ (tupleProd d_t : ℝ) ∧ (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ j
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ_cover : ∀ d_t ∈ padTuples P J, ∃ j ∈ J_scales,
      (2 : ℝ) ^ j ≤ (tupleProd d_t : ℝ) ∧ (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ j := by
    intro d_t hd
    have hb := hd_bounds d_t hd
    have hd_ge1 : (1 : ℝ) ≤ (tupleProd d_t : ℝ) := (Real.one_le_exp (hlam_nn ⟨0, hk0⟩)).trans hb.1
    have hd_pos : (0 : ℝ) < (tupleProd d_t : ℝ) := by linarith
    let jn : ℕ := ⌊Real.log (tupleProd d_t : ℝ) / Real.log 2⌋₊
    have hjn_le : (jn : ℝ) ≤ Real.log (tupleProd d_t : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hd_ge1) hlog2_pos.le)
    have hjn_gt : Real.log (tupleProd d_t : ℝ) / Real.log 2 < (jn : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo : (2 : ℝ) ^ (jn : ℤ) ≤ (tupleProd d_t : ℝ) := by
      rw [zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hd_pos]
      exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact (le_div_iff₀ hlog2_pos).mp hjn_le)
    have hhi : (tupleProd d_t : ℝ) < 2 * (2 : ℝ) ^ (jn : ℤ) := by
      have h2eq : 2 * (2 : ℝ) ^ (jn : ℤ) = Real.exp (((jn : ℝ) + 1) * Real.log 2) := by
        rw [add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          mul_comm (Real.log 2), mul_comm (2 : ℝ)]
      rw [h2eq, ← Real.exp_log hd_pos]
      exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2_pos).mp hjn_gt)
    have hjn_le_max : jn ≤ j_max := by
      have hlog_le : Real.log (tupleProd d_t : ℝ) ≤ (p.k : ℝ) * L ^ (βR + jR) := by
        calc Real.log (tupleProd d_t : ℝ) ≤ Real.log (Real.exp ((p.k : ℝ) * L ^ (βR + jR))) :=
              Real.log_le_log hd_pos hb.2
          _ = (p.k : ℝ) * L ^ (βR + jR) := Real.log_exp _
      have hjn_leR : (jn : ℝ) ≤ (j_max : ℝ) :=
        (hjn_le.trans (div_le_div_of_nonneg_right hlog_le hlog2_pos.le)).trans (Nat.le_ceil _)
      exact_mod_cast hjn_leR
    exact ⟨(jn : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast hjn_le_max⟩,
      ⟨d_t, hd, hlo, hhi⟩⟩, hlo, hhi⟩
  have hJcard_le : (J_scales.card : ℝ) ≤ C_J * L ^ (βR + jR) := by
    have h1 : J_scales.card ≤ (Finset.Icc (0 : ℤ) (j_max : ℤ)).card := Finset.card_filter_le _ _
    have h2 : ((Finset.Icc (0 : ℤ) (j_max : ℤ)).card : ℝ) = (j_max : ℝ) + 1 := by
      rw [Int.card_Icc]; simp only [sub_zero]
      have : ((j_max : ℤ) + 1).toNat = j_max + 1 := by omega
      rw [this]; push_cast; ring
    have h3 : (j_max : ℝ) < ((p.k : ℝ) * L ^ (βR + jR)) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hL1' : 1 ≤ L ^ (βR + jR) := Real.one_le_rpow hL1 (by positivity)
    have h1R : (J_scales.card : ℝ) ≤ (j_max : ℝ) + 1 := (by exact_mod_cast h1 : (J_scales.card : ℝ) ≤ _).trans_eq h2
    dsimp only [C_J]
    have hrew : ((p.k : ℝ) / Real.log 2 + 4) * L ^ (βR + jR) =
        ((p.k : ℝ) * L ^ (βR + jR)) / Real.log 2 + 4 * L ^ (βR + jR) := by ring
    linarith only [h1R, h3, hL1', hrew]
  have hJ_props : ∀ j ∈ J_scales, 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ (βR + jR)) ∧
      (2 : ℝ) ^ j * Y * (M : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ (2 : ℝ) ^ j * Y * (M : ℝ) * (N₀ : ℝ) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjI, d_t, hd_t, hlo, hhi⟩
    have hj0 : 0 ≤ j := (Finset.mem_Icc.mp hjI).1
    have hD1 : 1 ≤ (2 : ℝ) ^ j := one_le_zpow₀ (by norm_num) hj0
    have hdb := hd_bounds d_t hd_t
    have hDY : (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ (βR + jR)) := by
      have hβ_le : L ^ βR ≤ L ^ (βR + jR) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hj_pos])
      calc (2 : ℝ) ^ j * Y ≤ Real.exp ((p.k : ℝ) * L ^ (βR + jR)) * Real.exp (L ^ βR) :=
            mul_le_mul (hlo.trans hdb.2) hY_le_expβ hY_pos.le (Real.exp_pos _).le
        _ = Real.exp ((p.k : ℝ) * L ^ (βR + jR) + L ^ βR) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (C_DY * L ^ (βR + jR)) := Real.exp_le_exp.mpr (by
            have hnn := Real.rpow_nonneg hL_pos.le (βR + jR)
            dsimp only [C_DY]; linarith only [hβ_le, hnn])
    have hDY_Nδ : (2 : ℝ) ^ j * Y ≤ (N : ℝ) ^ δ₁ := by
      calc (2 : ℝ) ^ j * Y ≤ Real.exp (C_DY * L ^ (βR + jR)) := hDY
        _ ≤ Real.exp (δ₁ * L) := Real.exp_le_exp.mpr hCDY_δ
        _ = (N : ℝ) ^ δ₁ := by rw [Real.rpow_def_of_pos hN_pos, mul_comm L δ₁]
    have hA_le_N : (2 : ℝ) ^ j * Y * (M : ℝ) ≤ (N : ℝ) := by
      have h1 : (2 : ℝ) ^ j * Y * (M : ℝ) ≤ (N₀ : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right (hDY_Nδ.trans hN₀_lo) (Nat.cast_nonneg _)
      have h2 : (N₀ : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
        rw [mul_comm]; exact_mod_cast hMN_le
      exact h1.trans h2
    have hN_le_AN₀ : (N : ℝ) ≤ (2 : ℝ) ^ j * Y * (M : ℝ) * (N₀ : ℝ) := by
      have hD_ge_cbox : 1 / c_box ≤ (2 : ℝ) ^ j := by
        have hlog_le : Real.log (max (2 / c_box) 1) ≤ cfg.lam N ⟨0, hk0⟩ := by
          have h1 : 0 ≤ L ^ α' := Real.rpow_nonneg hL_pos.le α'
          have h2 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
          linarith only [hlam0_α', h1, h2]
        have hexp := Real.exp_le_exp.mpr hlog_le
        rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))] at hexp
        have h2c : 2 / c_box ≤ (tupleProd d_t : ℝ) := (le_max_left _ _).trans (hexp.trans hdb.1)
        have hrew : 2 / c_box = 2 * (1 / c_box) := by ring
        linarith only [h2c, hhi, hrew]
      calc (N : ℝ) = (1 / c_box) * (c_box * (N : ℝ)) := by field_simp [hc_box.ne']
        _ ≤ (2 : ℝ) ^ j * (Y * (M : ℝ) * (N₀ : ℝ)) := mul_le_mul hD_ge_cbox hcbox_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ j * Y * (M : ℝ) * (N₀ : ℝ) := by ring
    exact ⟨hD1, hDY, hA_le_N, hN_le_AN₀⟩
  -- `Q_Y_min_abs` bound via Section 1's `Q_Y_min_abs_le`!
  have hQabs_le : Q_Y_min_abs N P V_i L A₀R Y η_Y ψ₁ I_M I_N₀ α₁' α₂' β₁' β₂' ≤
      C_Q * ((M : ℝ) * (N₀ : ℝ)) * Y * L ^ (3 * A₀R + 5) := by
    have hY4 : Y ^ 4 ≤ 4 * (⌊(M : ℝ) * (N₀ : ℝ)⌋₊ : ℝ) := by
      have h1 : Y ^ 4 ≤ (N : ℝ) ^ δ₁ := by
        calc Y ^ 4 ≤ (Real.exp (L ^ βR)) ^ 4 := pow_le_pow_left₀ hY_pos.le hY_le_expβ 4
          _ = Real.exp (4 * L ^ βR) := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (δ₁ * L) := Real.exp_le_exp.mpr h4β_δ
          _ = (N : ℝ) ^ δ₁ := by rw [Real.rpow_def_of_pos hN_pos, mul_comm L δ₁]
      have h2 : (N : ℝ) ^ δ₁ ≤ (M : ℝ) * (N₀ : ℝ) :=
        hM_lo.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hN₀_ge2]))
      have h3 : (M : ℝ) * (N₀ : ℝ) - 1 ≤ (⌊(M : ℝ) * (N₀ : ℝ)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one ((M : ℝ) * (N₀ : ℝ)); linarith only [this]
      have h4 : (4 : ℝ) ≤ (M : ℝ) * (N₀ : ℝ) := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ (M : ℝ) * (N₀ : ℝ) := mul_le_mul hM_ge2 hN₀_ge2 (by norm_num) (by linarith only [hM_ge2])
      linarith only [h1, h2, h3, h4]
    have hMN_fl : ⌊(M : ℝ) * (N₀ : ℝ)⌋₊ ≤ 1 * N := by
      rw [one_mul]; exact Nat.floor_le_of_le (by exact_mod_cast hMN_le)
    have hsup1 : ∀ m s : ℕ, ‖α₁' m‖ * ‖β₂' s‖ ≤ L := fun m s =>
      (mul_le_mul (hα₁'_le m) (hβ₂'_le s) (norm_nonneg _) zero_le_one).trans_eq (one_mul L)
    have hsup2 : ∀ r n : ℕ, ‖α₂' r‖ * ‖β₁' n‖ ≤ L := fun r n =>
      (mul_le_mul (hα₂'_le r) (hβ₁'_le n) (norm_nonneg _) zero_le_one).trans_eq (one_mul L)
    have hbase := Q_Y_min_abs_le (h := N) (C_X := 1) (M_sup := L) (V_min := V_min)
      P V_i η_Y ψ₁ I_M I_N₀ α₁' α₂' β₁' β₂' hL1 hA₀_pos.le (by linarith only [hY16]) hsep_arc
      (by linarith only [hM_ge2]) (by linarith only [hN₀_ge2]) hV_min_pos hL_pos.le
      (fun i q hq => ((WindowConfig.mem_primeWindow_iff cfg N i).mp hq).1)
      (fun i j hij => WindowConfig.windows_disjoint_of_separated hsep hij)
      (fun i q hq => (((WindowConfig.mem_primeWindow_iff cfg N i).mp hq).1.coprime_iff_not_dvd.mpr
        ((WindowConfig.mem_primeWindow_iff cfg N i).mp hq).2.2.2))
      (fun i => (Finset.inf'_le _ (Finset.mem_univ i)).trans (hharm i).1)
      hη_bdd hη_supp hψ_bdd
      (fun m hm => by
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
        exact ⟨by exact_mod_cast hI.1, by exact_mod_cast (hI.2.trans hM'2M)⟩)
      (fun n hn => by
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact ⟨by exact_mod_cast hI.1, by exact_mod_cast (hI.2.trans hN₀'2N₀)⟩)
      hsup1 hsup2 hMN_fl hY4
    have hlog4MN : Real.log (4 * ((M : ℝ) * (N₀ : ℝ))) ≤ 2 * L := by
      have hle : 4 * ((M : ℝ) * (N₀ : ℝ)) ≤ 4 * (N : ℝ) := by
        have h1 : (M : ℝ) * (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN_le
        linarith only [h1]
      have hlog4_le : Real.log 4 ≤ L := log_four_le_four.trans hL4
      calc Real.log (4 * ((M : ℝ) * (N₀ : ℝ))) ≤ Real.log (4 * (N : ℝ)) := Real.log_le_log (by positivity) hle
        _ = Real.log 4 + L := Real.log_mul (by norm_num) hN_pos.ne'
        _ ≤ 2 * L := by linarith only [hlog4_le]
    have hlog4MN_nn : 0 ≤ Real.log (4 * ((M : ℝ) * (N₀ : ℝ))) := Real.log_nonneg (by
      have h4 : (4 : ℝ) ≤ (M : ℝ) * (N₀ : ℝ) :=
        (by norm_num : (4 : ℝ) = 2 * 2).trans_le (mul_le_mul hM_ge2 hN₀_ge2 (by norm_num) (by linarith only [hM_ge2]))
      linarith only [h4])
    have hLA1 : 1 ≤ L ^ (3 * A₀R) := Real.one_le_rpow hL1 (by positivity)
    have hpoly : 65536 + 262144 * (8 * (1 : ℝ) + 1) * L ^ (3 * A₀R) ≤ (65536 + 262144 * 9) * L ^ (3 * A₀R) := by
      linarith only [hLA1]
    have hL5 : L ^ 2 * (Real.log (4 * ((M : ℝ) * (N₀ : ℝ)))) ^ 3 ≤ 8 * L ^ (5 : ℝ) := by
      calc L ^ 2 * (Real.log (4 * ((M : ℝ) * (N₀ : ℝ)))) ^ 3
          ≤ L ^ 2 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog4MN_nn hlog4MN 3) (sq_nonneg L)
        _ = 8 * L ^ (5 : ℕ) := by ring
        _ = 8 * L ^ (5 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    refine hbase.trans ?_
    have hcast1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [hcast1]
    have hcomb : L ^ (3 * A₀R) * L ^ (5 : ℝ) = L ^ (3 * A₀R + 5) := (Real.rpow_add hL_pos _ _).symm
    calc 1 / V_min ^ (2 * p.k) * (65536 + 262144 * (8 * 1 + 1) * L ^ (3 * A₀R)) * ((M : ℝ) * (N₀ : ℝ)) * Y *
            L ^ 2 * Real.log (4 * ((M : ℝ) * (N₀ : ℝ))) ^ 3
        = 1 / V_min ^ (2 * p.k) * ((M : ℝ) * (N₀ : ℝ)) * Y *
            ((65536 + 262144 * (8 * 1 + 1) * L ^ (3 * A₀R)) * (L ^ 2 * Real.log (4 * ((M : ℝ) * (N₀ : ℝ))) ^ 3)) := by ring
      _ ≤ 1 / V_min ^ (2 * p.k) * ((M : ℝ) * (N₀ : ℝ)) * Y *
            (((65536 + 262144 * 9) * L ^ (3 * A₀R)) * (8 * L ^ (5 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpoly hL5 (by positivity) (by positivity)) (by positivity)
      _ = C_Q * ((M : ℝ) * (N₀ : ℝ)) * Y * (L ^ (3 * A₀R) * L ^ (5 : ℝ)) := by dsimp only [C_Q]; ring
      _ = C_Q * ((M : ℝ) * (N₀ : ℝ)) * Y * L ^ (3 * A₀R + 5) := by rw [hcomb]
  -- Apply `minor_arc_per_box_bound_general`!
  rw [hcop_eq, hQ_trim]
  refine hgen P J (cfg.lam N) cfg.c (Y := Y) (M := (M : ℝ)) (N₀ := (N₀ : ℝ))
    (lam₁ := cfg.lam N ⟨0, hk0⟩) (p_min := Real.exp (cfg.lam N ⟨0, hk0⟩)) (M_sup := L)
    η_Y ψ₁ I_M I_N₀ α₁' α₂' β₁' β₂' J_scales
    hN_gen ?_ ?_ hY_exp hY16 hsep_arc hLA_Y hlogY hC_psi_Y_z
    (by linarith only [hM_ge2]) hN₀_ge2 hN₀_le_N (le_min hM_lo hN₀_lo) hL_pos.le (by rw [one_mul, Real.rpow_one])
    (by have h1 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num); have h2 : 0 ≤ Real.log (max (2 / c_box) 1) := Real.log_nonneg (le_max_right _ _); linarith only [hlam0_α', h1, h2])
    rfl hlam_mono hlam_nn (fun i => by have := cfg.hc i; linarith only [this]) hcfg_c hgeom
    (Real.exp_le_exp.mpr (by have h1 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num); have h2 : 0 ≤ Real.log (max (2 / c_box) 1) := Real.log_nonneg (le_max_right _ _); linarith only [hlam0_α', h1, h2]))
    (Real.one_le_exp (hlam_nn ⟨0, hk0⟩))
    ?_ (fun i => (hharm i).2.2) ?_
    (fun i => (Finset.inf'_le (f := fun j : Fin p.k => (1 / 2 : ℝ) * Real.log (cfg.c j)) (Finset.mem_univ i)).trans (hharm i).1)
    (fun i => (hharm i).2.1.trans (Finset.le_sup' (f := fun j : Fin p.k => 2 * Real.log (cfg.c j)) (Finset.mem_univ i)))
    (fun i j hij => WindowConfig.windows_disjoint_of_separated hsep hij)
    hψ_int hψ_inv hψ_l1 hψ_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp
    ?_ ?_
    (fun m hm => by by_contra hn; exact hm (by simp [α₁', hn]))
    (fun r hr => by by_contra hn; exact hr (by simp [α₂', hn]))
    (fun n hn => by by_contra hnot; exact hn (by simp [β₁', hnot]))
    (fun s hs => by by_contra hnot; exact hs (by simp [β₂', hnot]))
    ?_ hJ_cover ?_ hQabs_le hJcard_le hJ_props
    (hE_mk α₁' β₂' hα₁'_le hβ₂'_le) (hE_mk α₂' β₁' hα₂'_le hβ₁'_le)
    (fun m s => (mul_le_mul (hα₁'_le m) (hβ₂'_le s) (norm_nonneg _) zero_le_one).trans_eq (one_mul L))
    (fun r n => (mul_le_mul (hα₂'_le r) (hβ₁'_le n) (norm_nonneg _) zero_le_one).trans_eq (one_mul L))
  · -- `∑ (J i + 1) ≤ p.k * L ^ ρR`
    calc ∑ i : Fin p.k, ((J i + 1 : ℕ) : ℝ)
        ≤ ∑ _i : Fin p.k, (L ^ jR + 1) := Finset.sum_le_sum fun _ _ => by
          push_cast; have := Nat.floor_le (Real.rpow_nonneg hL_pos.le jR); linarith only [this]
      _ ≤ ∑ _i : Fin p.k, L ^ ρR := Finset.sum_le_sum fun _ _ => hjρ_gap
      _ = (p.k : ℝ) * L ^ ρR := by simp [Finset.sum_const]
  · -- `L ^ (∑ jR) ≤ shimProd J`
    unfold shimProd; rw [Nat.cast_prod]
    calc L ^ (∑ _i : Fin p.k, jR) = L ^ ((p.k : ℝ) * jR) := by simp [Finset.sum_const]
      _ = (L ^ jR) ^ p.k := by rw [← Real.rpow_natCast (L ^ jR), ← Real.rpow_mul hL_pos.le]; congr 1; ring
      _ = ∏ _i : Fin p.k, L ^ jR := by simp [Finset.prod_const]
      _ ≤ ∏ i : Fin p.k, ((J i + 1 : ℕ) : ℝ) := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hL_pos.le _)
          fun i _ => by push_cast; exact (Nat.lt_floor_add_one (L ^ jR)).le
  · -- `hP_all`
    intro i q hq
    have hq' := (WindowConfig.mem_primeWindow_iff cfg N i).mp hq
    have h16_lt : (16 : ℝ) < (q : ℝ) := by
      have h1 : Real.log 16 ≤ cfg.lam N ⟨0, hk0⟩ := by
        have h1' := Real.rpow_nonneg hL_pos.le α'
        have h2' := Real.log_nonneg (le_max_right (2 / c_box) 1)
        linarith only [hlam0_α', h1', h2']
      calc (16 : ℝ) = Real.exp (Real.log 16) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (cfg.lam N ⟨0, hk0⟩) := Real.exp_le_exp.mpr h1
        _ ≤ Real.exp (cfg.lam N i) := Real.exp_le_exp.mpr (hlam_mono i)
        _ < (q : ℝ) := hq'.2.1
    have hq_exp : (q : ℝ) ≤ Real.exp (2 * L ^ βR) := by
      have h1 : cfg.c i * cfg.lam N i ≤ L ^ βR := (hclam i).trans
        (mul_le_of_le_one_left (Real.rpow_nonneg hL_pos.le _)
          ((div_le_one (by exact_mod_cast hk0)).mpr (by exact_mod_cast hk)))
      exact hq'.2.2.1.trans (Real.exp_le_exp.mpr (by have hnn := Real.rpow_nonneg hL_pos.le βR; linarith only [h1, hnn]))
    exact ⟨hq'.1, by exact_mod_cast h16_lt, (Real.exp_le_exp.mpr (hlam_mono i)).trans hq'.2.1.le,
      hq'.2.1, hq_exp, hq'.1.coprime_iff_not_dvd.mpr hq'.2.2.2, hP_le_z i q hq⟩
  · -- `hP_card`
    intro i
    have h1 : cfg.c i * cfg.lam N i ≤ cmaxR * L ^ βR := by
      have h := (hclam i).trans (mul_le_of_le_one_left (Real.rpow_nonneg hL_pos.le _)
        ((div_le_one (by exact_mod_cast hk0)).mpr (by exact_mod_cast hk)))
      exact h.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL_pos.le _) hcmax_gt1.le)
    exact (hharm i).2.2.trans (Real.exp_le_exp.mpr h1)
  · -- `hIM`
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hcop, hrough⟩
    rcases Finset.mem_Ioc.mp hmI with ⟨hm1, hm2⟩
    exact ⟨by exact_mod_cast hm1, by exact_mod_cast (hm2.trans hM'2M), hrough, hcop⟩
  · -- `hIN₀`
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hcop, _⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hn1, hn2⟩
    exact ⟨by exact_mod_cast hn1, by exact_mod_cast (hn2.trans hN₀'2N₀), hcop⟩
  · -- `hpf_bound`: `ω((∏ a) * (∏ b) * n * s) ≤ 16 * L`
    intro a_vec ha b_vec hb n hn s hs
    have ha_mem : (∏ i, a_vec i) ∈ cfg.activeProducts N :=
      (WindowConfig.mem_activeProducts_iff cfg N).mpr ⟨a_vec, Fintype.mem_piFinset.mp ha, rfl⟩
    have hb_mem : (∏ i, b_vec i) ∈ cfg.activeProducts N :=
      (WindowConfig.mem_activeProducts_iff cfg N).mpr ⟨b_vec, Fintype.mem_piFinset.mp hb, rfl⟩
    have hβ_lt1 : βR ≤ 1 := by linarith only [hρβ_lt1, hρ_pos]
    have ha_le : ((∏ i, a_vec i : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 := (WindowConfig.activeProduct_le_scaleUpper ha_mem).trans hSA_le
      have h2 : L ^ βR ≤ L := (Real.rpow_le_rpow_of_exponent_le hL1 hβ_lt1).trans_eq (Real.rpow_one L)
      exact h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hN_pos))
    have hb_le : ((∏ i, b_vec i : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 := (WindowConfig.activeProduct_le_scaleUpper hb_mem).trans hSA_le
      have h2 : L ^ βR ≤ L := (Real.rpow_le_rpow_of_exponent_le hL1 hβ_lt1).trans_eq (Real.rpow_one L)
      exact h1.trans ((Real.exp_le_exp.mpr h2).trans_eq (Real.exp_log hN_pos))
    have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have hI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      have hnat : n ≤ 2 * N₀ := hI.trans hN₀'2N₀
      have hR : (n : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hnat
      linarith only [hR, hN₀_le_N]
    have hs_le : (s : ℝ) ≤ 2 * (N : ℝ) := by
      have hI := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
      have hnat : s ≤ 2 * N₀ := hI.trans hN₀'2N₀
      have hR : (s : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hnat
      linarith only [hR, hN₀_le_N]
    have hprod_pos : 1 ≤ (∏ i, a_vec i) * (∏ i, b_vec i) * n * s := by
      have ha1 : 1 ≤ ∏ i, a_vec i := Finset.prod_pos fun i _ =>
        ((WindowConfig.mem_primeWindow_iff cfg N i).mp (Fintype.mem_piFinset.mp ha i)).1.pos
      have hb1 : 1 ≤ ∏ i, b_vec i := Finset.prod_pos fun i _ =>
        ((WindowConfig.mem_primeWindow_iff cfg N i).mp (Fintype.mem_piFinset.mp hb i)).1.pos
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
      have hs1 : 1 ≤ s := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).1; omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha1 hb1) hn1) hs1
    have hprod_le : (((∏ i, a_vec i) * (∏ i, b_vec i) * n * s : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ 4 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      have h1 := mul_le_mul ha_le hb_le (Nat.cast_nonneg _) hN_pos.le
      have h2 := mul_le_mul hn_le hs_le (Nat.cast_nonneg _) (by positivity)
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hrew : ((N : ℝ) * (N : ℝ)) * (2 * (N : ℝ) * (2 * (N : ℝ))) = 4 * (N : ℝ) ^ 4 := by ring
      have hrew2 : (((∏ i, a_vec i : ℕ) : ℝ) * ((∏ i, b_vec i : ℕ) : ℝ)) * ((n : ℝ) * (s : ℝ)) =
          ((∏ i, a_vec i : ℕ) : ℝ) * ((∏ i, b_vec i : ℕ) : ℝ) * (n : ℝ) * (s : ℝ) := by ring
      linarith only [h3, hrew, hrew2]
    have hpf := primeFactors_card_le_two_log hprod_pos
    have hlog_le : Real.log (((∏ i, a_vec i) * (∏ i, b_vec i) * n * s : ℕ) : ℝ) ≤ 8 * L := by
      have h1 : Real.log (((∏ i, a_vec i) * (∏ i, b_vec i) * n * s : ℕ) : ℝ) ≤ Real.log (4 * (N : ℝ) ^ 4) :=
        Real.log_le_log (by exact_mod_cast hprod_pos) hprod_le
      rw [Real.log_mul (by norm_num) (pow_pos hN_pos 4).ne', Real.log_pow] at h1
      have hlog4_le : Real.log 4 ≤ L := log_four_le_four.trans hL4
      have h1' : Real.log (((∏ i, a_vec i) * (∏ i, b_vec i) * n * s : ℕ) : ℝ) ≤ Real.log 4 + 4 * L := by
        simpa only [Nat.cast_ofNat] using h1
      linarith only [h1', hlog4_le, hL_pos]
    linarith only [hpf, hlog_le]
  · -- `hJpad_le`: `∑ (J i + 1)^2 + 16 * L * ∑ (J i + 1) ≤ 36 * p.k * L ^ 2`
    have hj_le1 : jR ≤ 1 := by linarith only [hβj_lt_ρ, hρβ_lt1, hβ_pos]
    have hJi_le : ∀ i : Fin p.k, ((J i : ℝ) + 1) ≤ 2 * L := fun i => by
      have h1 : (J i : ℝ) ≤ L ^ jR := Nat.floor_le (Real.rpow_nonneg hL_pos.le jR)
      have h2 : L ^ jR ≤ L := (Real.rpow_le_rpow_of_exponent_le hL1 hj_le1).trans_eq (Real.rpow_one L)
      linarith only [h1, h2, hL1]
    have hs1 : ∑ i : Fin p.k, ((J i : ℝ) + 1) ^ 2 ≤ 4 * (p.k : ℝ) * L ^ 2 := by
      calc ∑ i : Fin p.k, ((J i : ℝ) + 1) ^ 2 ≤ ∑ _i : Fin p.k, (2 * L) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hJi_le i) 2
        _ = 4 * (p.k : ℝ) * L ^ 2 := by simp [Finset.sum_const]; ring
    have hs2 : ∑ i : Fin p.k, ((J i : ℝ) + 1) ≤ 2 * (p.k : ℝ) * L := by
      calc ∑ i : Fin p.k, ((J i : ℝ) + 1) ≤ ∑ _i : Fin p.k, (2 * L) := Finset.sum_le_sum fun i _ => hJi_le i
        _ = 2 * (p.k : ℝ) * L := by simp [Finset.sum_const]; ring
    have hs2' : 16 * L * ∑ i : Fin p.k, ((J i : ℝ) + 1) ≤ 32 * (p.k : ℝ) * L ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ 16 * L by positivity)
      linarith only [hm]
    rw [show L ^ (2 : ℝ) = L ^ (2 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
    dsimp only [C_Jpad]
    linarith only [hs1, hs2']

end MinorArcPerBoxEngine

end GoldbachE9
