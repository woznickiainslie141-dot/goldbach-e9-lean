import GoldbachE9.MinorArc.ModelStepNorm

/-!
# Open-Endpoint Birth-Distinct Möbius Inversion and Continuous Model Moment Bound

Submodule of the Minor-Arc Per-Box Engine (`final-paper.md` Proposition 3.3, Model Part):
- Permutation fixing-edge decomposition, cycle minima, and finite character orthogonality.
- Exact open-endpoint birth-distinct lifetime trace identity (`contModelMoment_eq_birthDistinct_trace`).
- Low-rank decoupling (`mobius_term_low_rank_bound`) and high-rank pinning (`mobius_term_high_rank_bound`).
- Complete continuous model moment bound (`continuous_model_moment_bound`):
  `‖contModelMoment‖ ≤ L ^ (-2 * R * E₀)`.
-/

set_option Elab.async false

open scoped BigOperators Classical ENNReal FourierTransform
open Finset Filter Topology MeasureTheory

namespace GoldbachE9

/-! ## Section 3B: Open-Endpoint Birth-Distinct Möbius Inversion & `continuous_model_moment_bound` -/

section OpenEndpointMobius

/-! ### 3B.1 Permutation Fixing-Edge Lists, Cycle-Minima, and Finite Character Orthogonality -/

private lemma disjoint_pow_apply_left {α : Type*} {σ τ : Equiv.Perm α}
    (hd : Equiv.Perm.Disjoint σ τ) {x : α} (hx : σ x ≠ x) :
    ∀ n : ℕ, ((σ * τ) ^ n) x = (σ ^ n) x
  | 0 => rfl
  | n + 1 => by
    have ih := disjoint_pow_apply_left hd hx n
    have hmem : σ ((σ ^ n) x) ≠ (σ ^ n) x := by
      intro hfix
      apply hx
      apply (σ ^ n).injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
      exact hfix
    have hτ : τ ((σ ^ n) x) = (σ ^ n) x := (hd ((σ ^ n) x)).resolve_left hmem
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, hτ, ← Equiv.Perm.mul_apply,
      ← pow_succ']

private lemma disjoint_sameCycle_mul {α : Type*} [Finite α] {σ τ : Equiv.Perm α}
    (hd : Equiv.Perm.Disjoint σ τ) (x y : α) :
    (σ * τ).SameCycle x y ↔ (σ.SameCycle x y ∨ τ.SameCycle x y) := by
  by_cases hxσ : σ x ≠ x
  · have hτx : τ x = x := (hd x).resolve_left hxσ
    constructor
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rw [disjoint_pow_apply_left hd hxσ n] at hn
      exact Or.inl ⟨(n : ℤ), by simpa [zpow_natCast] using hn⟩
    · rintro (h | h)
      · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        exact ⟨(n : ℤ), by simpa [zpow_natCast, disjoint_pow_apply_left hd hxσ n] using hn⟩
      · have hxy : x = y := h.eq_of_left hτx
        subst hxy; exact Equiv.Perm.SameCycle.rfl
  · push Not at hxσ
    by_cases hxτ : τ x ≠ x
    · have hcomm : σ * τ = τ * σ := hd.commute.eq
      constructor
      · intro h
        rw [hcomm] at h
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        rw [disjoint_pow_apply_left hd.symm hxτ n] at hn
        exact Or.inr ⟨(n : ℤ), by simpa [zpow_natCast] using hn⟩
      · rintro (h | h)
        · have hxy : x = y := h.eq_of_left hxσ
          subst hxy; exact Equiv.Perm.SameCycle.rfl
        · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          rw [hcomm]
          exact ⟨(n : ℤ), by simpa [zpow_natCast, disjoint_pow_apply_left hd.symm hxτ n] using hn⟩
    · push Not at hxτ
      have hfix : (σ * τ) x = x := by simp [Equiv.Perm.mul_apply, hxτ, hxσ]
      constructor
      · intro h; have hxy := h.eq_of_left hfix; subst hxy; exact Or.inl Equiv.Perm.SameCycle.rfl
      · rintro (h | h)
        · have hxy := h.eq_of_left hxσ; subst hxy; exact Equiv.Perm.SameCycle.rfl
        · have hxy := h.eq_of_left hxτ; subst hxy; exact Equiv.Perm.SameCycle.rfl

private lemma isCycle_exists_fixing_edges {α : Type*} [DecidableEq α] [Fintype α]
    {f : Equiv.Perm α} (hf : f.IsCycle) :
    ∃ L : List (α × α), L.length = #f.support - 1 ∧
      (∀ e ∈ L, f.SameCycle e.1 e.2) ∧
      f = (L.map fun p => Equiv.swap p.1 p.2).prod := by
  have ⟨x, hx_ne, _⟩ := hf
  by_cases h1 : f (f x) = x
  · refine ⟨[(x, f x)], ?_, ?_, ?_⟩
    · have hswap := hf.eq_swap_of_apply_apply_eq_self hx_ne h1
      rw [hswap, Equiv.Perm.card_support_swap hx_ne.symm]; rfl
    · intro e he
      rw [List.mem_singleton] at he; subst he
      exact ⟨1, by simp⟩
    · simpa using hf.eq_swap_of_apply_apply_eq_self hx_ne h1
  · have hcard : #(Equiv.swap x (f x) * f).support + 1 = #f.support := by
      rw [← Finset.insert_erase (Equiv.Perm.mem_support.2 hx_ne),
        Equiv.Perm.support_swap_mul_eq _ _ h1,
        Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.sdiff_singleton_eq_erase]
    have hlt : #(Equiv.swap x (f x) * f).support < #f.support := by omega
    have hcyc' : (Equiv.swap x (f x) * f).IsCycle := hf.swap_mul hx_ne h1
    obtain ⟨L, hLlen, hLcyc, hLprod⟩ := isCycle_exists_fixing_edges hcyc'
    have hsub : (Equiv.swap x (f x) * f).support ⊆ f.support := by
      rw [Equiv.Perm.support_swap_mul_eq _ _ h1]
      exact Finset.sdiff_subset
    refine ⟨(x, f x) :: L, ?_, ?_, ?_⟩
    · have h2 : 2 ≤ #f.support := hf.two_le_card_support
      simp only [List.length_cons]; omega
    · intro e he
      rcases List.mem_cons.mp he with rfl | heL
      · exact ⟨1, by simp⟩
      · have hsc := hLcyc e heL
        by_cases hfix : (Equiv.swap x (f x) * f) e.1 = e.1
        · have heq := hsc.eq_of_left hfix
          rw [heq]
        · have he2_ne : (Equiv.swap x (f x) * f) e.2 ≠ e.2 := by
            intro hfix2; exact hfix (hsc.apply_eq_self_iff.mpr hfix2)
          have h1f : f e.1 ≠ e.1 := Equiv.Perm.mem_support.mp (hsub (Equiv.Perm.mem_support.mpr hfix))
          have h2f : f e.2 ≠ e.2 := Equiv.Perm.mem_support.mp (hsub (Equiv.Perm.mem_support.mpr he2_ne))
          exact hf.sameCycle h1f h2f
    · simp only [List.map_cons, List.prod_cons]
      rw [← hLprod, ← mul_assoc, Equiv.swap_mul_self, one_mul]
termination_by #f.support

/-- Every permutation `σ` admits a list `L` of `permRank σ` transpositions whose product is `σ`
and whose endpoints lie in the same cycle of `σ`. -/
lemma perm_exists_fixing_edges {α : Type*} [DecidableEq α] [Fintype α] (σ : Equiv.Perm α) :
    ∃ L : List (α × α), L.length = permRank σ ∧
      (∀ e ∈ L, σ.SameCycle e.1 e.2) ∧
      σ = (L.map fun p => Equiv.swap p.1 p.2).prod := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    refine ⟨[], ?_, by simp, by simp⟩
    rw [permRank_eq_sum_sub_card]; simp
  | base_cycles σ hσ =>
    obtain ⟨L, hLlen, hLcyc, hLprod⟩ := isCycle_exists_fixing_edges hσ
    refine ⟨L, ?_, hLcyc, hLprod⟩
    rw [permRank_eq_sum_sub_card, hσ.cycleType]
    simpa using hLlen
  | induction_disjoint σ τ hd _ hσ hτ =>
    obtain ⟨L₁, hL₁len, hL₁cyc, hL₁prod⟩ := hσ
    obtain ⟨L₂, hL₂len, hL₂cyc, hL₂prod⟩ := hτ
    refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
    · have hrank : permRank (σ * τ) = permRank σ + permRank τ := by
        rw [permRank_eq_sum_sub_card, permRank_eq_sum_sub_card, permRank_eq_sum_sub_card,
          hd.cycleType_mul, Multiset.sum_add, Multiset.card_add]
        have h1 := card_cycleType_le_sum_cycleType σ
        have h2 := card_cycleType_le_sum_cycleType τ
        omega
      rw [List.length_append, hL₁len, hL₂len, hrank]
    · intro e he
      rw [disjoint_sameCycle_mul hd]
      rcases List.mem_append.mp he with h1 | h2
      · exact Or.inl (hL₁cyc e h1)
      · exact Or.inr (hL₂cyc e h2)
    · rw [List.map_append, List.prod_append, ← hL₁prod, ← hL₂prod]

/-- A function `f` is `σ`-invariant iff it equates the endpoints of every edge in a fixing-edge list. -/
lemma forall_apply_eq_iff_forall_edges {α β : Type*} [DecidableEq α]
    {σ : Equiv.Perm α} {L : List (α × α)}
    (hLcyc : ∀ e ∈ L, σ.SameCycle e.1 e.2)
    (hLprod : σ = (L.map fun p => Equiv.swap p.1 p.2).prod)
    (f : α → β) :
    (∀ z, f (σ z) = f z) ↔ (∀ e ∈ L, f e.1 = f e.2) := by
  constructor
  · intro hfix e he
    obtain ⟨n, hn⟩ := hLcyc e he
    have hzpow : ∀ m : ℤ, ∀ z, f ((σ ^ m) z) = f z := by
      intro m
      induction m using Int.induction_on with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix]
        exact ih z
      | pred k ih =>
        intro z
        have hinv : ∀ w, f (σ⁻¹ w) = f w := fun w => by
          have := hfix (σ⁻¹ w); simpa using this.symm
        rw [show -(k : ℤ) - 1 = (-1 : ℤ) + (-(k : ℤ)) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, hinv]
        exact ih z
    rw [← hn, hzpow n e.1]
  · intro hedges z
    rw [hLprod]
    have haux : ∀ M : List (α × α), (∀ e ∈ M, f e.1 = f e.2) →
        ∀ w, f ((M.map fun p => Equiv.swap p.1 p.2).prod w) = f w := by
      intro M
      induction M with
      | nil => intro _ w; simp
      | cons e M ih =>
        intro hM w
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        have he := hM e List.mem_cons_self
        have hswap : ∀ u, f (Equiv.swap e.1 e.2 u) = f u := fun u => by
          by_cases h1 : u = e.1
          · subst h1; simp [he]
          · by_cases h2 : u = e.2
            · subst h2; simp [he]
            · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hswap, ih (fun e' he' => hM e' (List.mem_cons_of_mem e he'))]
    exact haux L hedges z

/-- Minimum element of the `σ`-cycle containing `u : Fin M`. -/
noncomputable def cycMin {M : ℕ} (σ : Equiv.Perm (Fin M)) (u : Fin M) : Fin M :=
  (Finset.univ.filter fun v : Fin M => σ.SameCycle u v).min'
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩⟩

lemma cycMin_le {M : ℕ} (σ : Equiv.Perm (Fin M)) (u : Fin M) : cycMin σ u ≤ u :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.rfl⟩)

lemma cycMin_sameCycle {M : ℕ} (σ : Equiv.Perm (Fin M)) (u : Fin M) :
    σ.SameCycle u (cycMin σ u) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

lemma cycMin_eq_of_fixed {M : ℕ} {σ : Equiv.Perm (Fin M)} {u : Fin M} (hu : σ u = u) :
    cycMin σ u = u := by
  have hsc := cycMin_sameCycle σ u
  exact (hsc.eq_of_left hu).symm

/-- Exact count of non-cycle-minimal slots equals `permRank σ = M - cycleCount σ`. -/
lemma card_not_cycMin_eq_permRank {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    (Finset.univ.filter fun u : Fin M => cycMin σ u ≠ u).card = permRank σ := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    have hemp : (Finset.univ.filter fun u : Fin M => cycMin (1 : Equiv.Perm (Fin M)) u ≠ u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ hne; exact hne (cycMin_eq_of_fixed rfl)
    rw [hemp, Finset.card_empty, permRank_eq_sum_sub_card]; simp
  | base_cycles σ hσ =>
    have hne : σ.support.Nonempty := by
      obtain ⟨x, hx, _⟩ := hσ
      exact ⟨x, Equiv.Perm.mem_support.mpr hx⟩
    let u₀ := σ.support.min' hne
    have hu₀_mem : u₀ ∈ σ.support := Finset.min'_mem _ hne
    have hset : (Finset.univ.filter fun u : Fin M => cycMin σ u ≠ u) = σ.support.erase u₀ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Equiv.Perm.mem_support]
      constructor
      · intro hne_min
        have hu_supp : σ u ≠ u := fun hfix => hne_min (cycMin_eq_of_fixed hfix)
        refine ⟨?_, hu_supp⟩
        intro hu_eq
        subst hu_eq
        apply hne_min
        refine le_antisymm (cycMin_le σ u₀) ?_
        have hsc := cycMin_sameCycle σ u₀
        have hm_supp : cycMin σ u₀ ∈ σ.support := by
          rw [Equiv.Perm.mem_support]
          intro hfix; exact hu_supp (hsc.apply_eq_self_iff.mpr hfix)
        exact Finset.min'_le _ _ hm_supp
      · rintro ⟨hu_ne, hu_supp⟩
        have hsc : σ.SameCycle u u₀ := hσ.sameCycle hu_supp (Equiv.Perm.mem_support.mp hu₀_mem)
        have hle : cycMin σ u ≤ u₀ :=
          Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩)
        have hu₀_le : u₀ ≤ u := Finset.min'_le _ _ (Equiv.Perm.mem_support.mpr hu_supp)
        have hlt : u₀ < u := lt_of_le_of_ne hu₀_le (Ne.symm hu_ne)
        exact ne_of_lt (lt_of_le_of_lt hle hlt)
    rw [hset, Finset.card_erase_of_mem hu₀_mem, permRank_eq_sum_sub_card, hσ.cycleType]
    simp
  | induction_disjoint σ τ hd _ hσ hτ =>
    have hset : (Finset.univ.filter fun u : Fin M => cycMin (σ * τ) u ≠ u) =
        (Finset.univ.filter fun u : Fin M => cycMin σ u ≠ u) ∪
          (Finset.univ.filter fun u : Fin M => cycMin τ u ≠ u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hfilt_eq : ∀ {π₁ π₂ : Equiv.Perm (Fin M)}, Equiv.Perm.Disjoint π₁ π₂ → π₁ u ≠ u →
          (Finset.univ.filter fun v : Fin M => (π₁ * π₂).SameCycle u v) =
            (Finset.univ.filter fun v : Fin M => π₁.SameCycle u v) := by
        intro π₁ π₂ hdisj hne
        have h2u : π₂ u = u := (hdisj u).resolve_left hne
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjoint_sameCycle_mul hdisj]
        constructor
        · rintro (h | h)
          · exact h
          · have huv := h.eq_of_left h2u; subst huv; exact Equiv.Perm.SameCycle.rfl
        · exact Or.inl
      by_cases h1 : σ u ≠ u
      · have h2 : τ u = u := (hd u).resolve_left h1
        have hcm : cycMin (σ * τ) u = cycMin σ u := by
          unfold cycMin; simp_rw [hfilt_eq hd h1]
        rw [hcm, cycMin_eq_of_fixed h2]; simp
      · push Not at h1
        by_cases h2 : τ u ≠ u
        · have hcm : cycMin (σ * τ) u = cycMin τ u := by
            unfold cycMin
            have hcomm : σ * τ = τ * σ := hd.commute.eq
            simp_rw [hcomm, hfilt_eq hd.symm h2]
          rw [hcm, cycMin_eq_of_fixed h1]; simp
        · push Not at h2
          have h12 : (σ * τ) u = u := by simp [Equiv.Perm.mul_apply, h1, h2]
          rw [cycMin_eq_of_fixed h12, cycMin_eq_of_fixed h1, cycMin_eq_of_fixed h2]; simp
    have hdisj_sets : Disjoint
        (Finset.univ.filter fun u : Fin M => cycMin σ u ≠ u)
        (Finset.univ.filter fun u : Fin M => cycMin τ u ≠ u) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 : σ u ≠ u := fun hfix => (Finset.mem_filter.mp hu1).2 (cycMin_eq_of_fixed hfix)
      have h2 : τ u ≠ u := fun hfix => (Finset.mem_filter.mp hu2).2 (cycMin_eq_of_fixed hfix)
      exact (hd u).elim h1 h2
    have hrank : permRank (σ * τ) = permRank σ + permRank τ := by
      rw [permRank_eq_sum_sub_card, permRank_eq_sum_sub_card, permRank_eq_sum_sub_card,
        hd.cycleType_mul, Multiset.sum_add, Multiset.card_add]
      have h1 := card_cycleType_le_sum_cycleType σ
      have h2 := card_cycleType_le_sum_cycleType τ
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj_sets, hσ, hτ, hrank]

/-- Finite character orthogonality on `Fin Q` for bounded integers `n.natAbs < Q`. -/
private lemma avg_fin_eReal_int {Q : ℕ} (hQ : 1 ≤ Q) {n : ℤ} (hn : n.natAbs < Q) :
    ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ ξ : Fin Q, eReal (((ξ.val : ℝ) * (n : ℝ)) / (Q : ℝ)) =
      if n = 0 then 1 else 0 := by
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h0 : n = 0
  · subst h0; simp [eReal_zero, hQ0]
  · rw [ite_eq_right h0]
    let z : ℂ := eReal ((n : ℝ) / (Q : ℝ))
    have hz_pow : ∀ j : ℕ, eReal (((j : ℝ) * (n : ℝ)) / (Q : ℝ)) = z ^ j := fun j => by
      dsimp only [z]; unfold eReal; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzQ : z ^ Q = 1 := by
      rw [← hz_pow Q, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), eReal_int]
    have hz_ne1 : z ≠ 1 := by
      intro h1
      dsimp only [z] at h1
      have hcd := four_mul_circDist_le_norm_eReal_sub_one ((n : ℝ) / (Q : ℝ))
      rw [h1, sub_self, norm_zero] at hcd
      have hcd0 : circDist ((n : ℝ) / (Q : ℝ)) = 0 := le_antisymm (by linarith) (circDist_nonneg _)
      have hint : ((n : ℝ) / (Q : ℝ)) = (round ((n : ℝ) / (Q : ℝ)) : ℝ) :=
        sub_eq_zero.mp (abs_eq_zero.mp hcd0)
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul : (n : ℝ) = (Q : ℝ) * (round ((n : ℝ) / (Q : ℝ)) : ℝ) := by
        rw [← hint, mul_div_cancel₀ _ hQ_pos.ne']
      have hmulZ : n = (Q : ℤ) * round ((n : ℝ) / (Q : ℝ)) := by exact_mod_cast hmul
      have hdvd : Q ∣ n.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr ⟨round ((n : ℝ) / (Q : ℝ)), hmulZ⟩
        simpa using this
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr h0
      exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hn)
    have hsum : ∑ ξ : Fin Q, eReal (((ξ.val : ℝ) * (n : ℝ)) / (Q : ℝ)) = 0 := by
      calc ∑ ξ : Fin Q, eReal (((ξ.val : ℝ) * (n : ℝ)) / (Q : ℝ))
          = ∑ j ∈ Finset.range Q, z ^ j := by
              rw [Fin.sum_univ_eq_sum_range (fun j => eReal (((j : ℝ) * (n : ℝ)) / (Q : ℝ)))]
              exact Finset.sum_congr rfl fun j _ => hz_pow j
        _ = (z ^ Q - 1) / (z - 1) := geom_sum_eq hz_ne1 Q
        _ = 0 := by rw [hzQ, sub_self, zero_div]
    rw [hsum, mul_zero]

/-- Fast finite `Fin n`-indexed product-of-sums identity (avoids `Fintype.prod_sum` `isDefEq` overhead). -/
private lemma prod_fin_sum {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (g : Fin n → α → ℂ),
      (∏ t : Fin n, ∑ a : α, g t a) = ∑ f : Fin n → α, ∏ t : Fin n, g t (f t)
  | 0, _ => by
    have huniq : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by ext f; simp [funext_iff]
    rw [huniq, Finset.sum_singleton]; simp
  | n + 1, g => by
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun t => f t.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by ext t; cases t using Fin.cases <;> simp }
    rw [Fin.prod_univ_succ, prod_fin_sum (fun t a => g t.succ a), Finset.sum_mul_sum,
      ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_succ]; simp [e]

/-- Product character orthogonality over `l` integer equalities `∀ j : Fin l, n j = 0`. -/
private lemma avg_fin_eReal_pi {l Q : ℕ} (hQ : 1 ≤ Q) {n : Fin l → ℤ}
    (hn : ∀ j : Fin l, (n j).natAbs < Q) :
    ((1 / (Q : ℝ) ^ l : ℝ) : ℂ) *
        ∑ ξ : Fin l → Fin Q, ∏ j : Fin l, eReal ((((ξ j).val : ℝ) * (n j : ℝ)) / (Q : ℝ)) =
      if ∀ j : Fin l, n j = 0 then 1 else 0 := by
  rw [← prod_fin_sum (fun j (q : Fin Q) => eReal (((q.val : ℝ) * (n j : ℝ)) / (Q : ℝ)))]
  have hpref : ((1 / (Q : ℝ) ^ l : ℝ) : ℂ) = ∏ _j : Fin l, ((1 / (Q : ℝ) : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [one_div, one_div, inv_pow]
  rw [hpref, ← Finset.prod_mul_distrib]
  have hterm : ∀ j : Fin l,
      ((1 / (Q : ℝ) : ℝ) : ℂ) * ∑ q : Fin Q, eReal (((q.val : ℝ) * (n j : ℝ)) / (Q : ℝ)) =
        if n j = 0 then 1 else 0 := fun j => avg_fin_eReal_int hQ (hn j)
  simp_rw [hterm]
  by_cases hall : ∀ j : Fin l, n j = 0
  · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun j _ => ite_eq_left (hall j)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-! ### 3B.2 Single-Prime Transition Recovery & Open-Endpoint Per-Window Lifetimes -/

/-- Entering prime `a_i = ∑ p ∈ c'_i \ c_i, p` (equals `a` when `c'_i = insert a (c_i.erase b)`). -/
def enteredPrime (c_i c'_i : Finset ℕ) : ℕ := ∑ p ∈ c'_i \ c_i, p

/-- Leaving prime `b_i = ∑ p ∈ c_i \ c'_i, p` (equals `b` when `c'_i = insert a (c_i.erase b)`). -/
def leftPrime (c_i c'_i : Finset ℕ) : ℕ := ∑ p ∈ c_i \ c'_i, p

lemma enteredPrime_leftPrime_unique {c_i c'_i : Finset ℕ} {a b : ℕ}
    (hb : b ∈ c_i) (ha : a ∉ c_i) (hc' : c'_i = insert a (c_i.erase b)) :
    c'_i \ c_i = {a} ∧ c_i \ c'_i = {b} ∧
    enteredPrime c_i c'_i = a ∧ leftPrime c_i c'_i = b := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  have h1 : c'_i \ c_i = {a} := by
    rw [hc']; ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hp⟩, hnot⟩
      · rfl
      · exact absurd hp hnot
    · rintro rfl; exact ⟨Or.inl rfl, ha⟩
  have h2 : c_i \ c'_i = {b} := by
    rw [hc']; ext p
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hnot⟩
      by_contra hpb
      exact hnot (Or.inr ⟨hpb, hp⟩)
    · rintro rfl
      refine ⟨hb, ?_⟩
      rintro (h | ⟨hne, _⟩)
      · exact hab h.symm
      · exact hne rfl
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold enteredPrime; rw [h1, Finset.sum_singleton]
  · unfold leftPrime; rw [h2, Finset.sum_singleton]

/-- Valid single-step active-tuple transition predicate across all `k` windows. -/
def isActiveStep {k : ℕ} (P : Fin k → Finset ℕ) (c c' : Fin k → Finset ℕ) : Prop :=
  ∀ i : Fin k,
    leftPrime (c i) (c' i) ∈ c i ∧
    enteredPrime (c i) (c' i) ∈ P i \ c i ∧
    c' i = insert (enteredPrime (c i) (c' i)) ((c i).erase (leftPrime (c i) (c' i)))

lemma active_step_unique_iff {k : ℕ} (P : Fin k → Finset ℕ) {c c' : Fin k → Finset ℕ}
    {b_vec a_vec : Fin k → ℕ}
    (hb : ∀ i, b_vec i ∈ c i) (ha : ∀ i, a_vec i ∈ P i \ c i) :
    (c' = fun i => insert (a_vec i) ((c i).erase (b_vec i))) ↔
      (isActiveStep P c c' ∧
        b_vec = (fun i => leftPrime (c i) (c' i)) ∧
        a_vec = (fun i => enteredPrime (c i) (c' i))) := by
  constructor
  · intro hc'
    have huniq : ∀ i, enteredPrime (c i) (c' i) = a_vec i ∧ leftPrime (c i) (c' i) = b_vec i := fun i => by
      have h := enteredPrime_leftPrime_unique (hb i) (Finset.mem_sdiff.mp (ha i)).2 (congrFun hc' i)
      exact ⟨h.2.2.1, h.2.2.2⟩
    refine ⟨fun i => ?_, funext fun i => (huniq i).2.symm, funext fun i => (huniq i).1.symm⟩
    rw [(huniq i).1, (huniq i).2]
    exact ⟨hb i, ha i, congrFun hc' i⟩
  · rintro ⟨hstep, rfl, rfl⟩
    exact funext fun i => (hstep i).2.2

/-- Open-endpoint single-window active prime path of length `n` (NO `c n = c 0` closure required!). -/
private structure OpenWinPath (n : ℕ) where
  c : Fin (n + 1) → Finset ℕ
  a : Fin n → ℕ
  b : Fin n → ℕ
  hb_mem : ∀ t, b t ∈ c t.castSucc
  ha_notMem : ∀ t, a t ∉ c t.castSucc
  hstep : ∀ t, c t.succ = insert (a t) ((c t.castSucc).erase (b t))

namespace OpenWinPath

variable {n : ℕ} (Q : OpenWinPath n)

lemma a_ne_b (t : Fin n) : Q.a t ≠ Q.b t := fun h => Q.ha_notMem t (h ▸ Q.hb_mem t)

lemma a_mem_succ (t : Fin n) : Q.a t ∈ Q.c t.succ := by
  rw [Q.hstep]; exact Finset.mem_insert_self _ _

lemma b_notMem_succ (t : Fin n) : Q.b t ∉ Q.c t.succ := by
  rw [Q.hstep, Finset.mem_insert, Finset.mem_erase]; push Not
  exact ⟨(Q.a_ne_b t).symm, fun h => (h rfl).elim⟩

lemma mem_succ_iff (t : Fin n) (p : ℕ) :
    p ∈ Q.c t.succ ↔ p = Q.a t ∨ (p ≠ Q.b t ∧ p ∈ Q.c t.castSucc) := by
  rw [Q.hstep, Finset.mem_insert, Finset.mem_erase]

def visited : Finset ℕ := Q.c 0 ∪ Finset.univ.image Q.a

lemma mem_visited_iff (p : ℕ) : p ∈ Q.visited ↔ ∃ t : Fin (n + 1), p ∈ Q.c t := by
  constructor
  · intro hp
    rw [visited, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with h0 | ⟨t, _, rfl⟩
    · exact ⟨0, h0⟩
    · exact ⟨t.succ, Q.a_mem_succ t⟩
  · rintro ⟨t, ht⟩
    induction t using Fin.induction with
    | zero => exact Finset.mem_union_left _ ht
    | succ t ih =>
      rcases (Q.mem_succ_iff t p).mp ht with rfl | ⟨_, hp⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
      · exact ih hp

def isStore (t : Fin n) : Prop := ∃ u : Fin (n + 1), t.succ.val < u.val ∧ Q.b t ∈ Q.c u

def isReturn (t : Fin n) : Prop := ∃ u : Fin (n + 1), u.val ≤ t.val ∧ Q.a t ∈ Q.c u

def memSet (t : Fin (n + 1)) : Finset ℕ :=
  Q.visited.filter fun p =>
    p ∉ Q.c t ∧ (∃ u : Fin (n + 1), u.val ≤ t.val ∧ p ∈ Q.c u) ∧
      (∃ v : Fin (n + 1), t.val ≤ v.val ∧ p ∈ Q.c v)

def runCount (p : ℕ) : ℕ :=
  (if p ∈ Q.c 0 then 1 else 0) + (Finset.univ.filter fun t : Fin n => Q.a t = p).card

lemma memSet_zero : Q.memSet 0 = ∅ := by
  ext p; simp only [memSet, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_, hnot0, ⟨u, hu, hmem⟩, _⟩
  exact hnot0 ((Fin.ext (by simpa using hu) : u = 0) ▸ hmem)

lemma memSet_last : Q.memSet (Fin.last n) = ∅ := by
  ext p; simp only [memSet, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_, hnotL, _, ⟨v, hv, hmem⟩⟩
  exact hnotL ((Fin.ext (by simp [Fin.val_last] at hv ⊢; omega) : v = Fin.last n) ▸ hmem)

lemma memSet_disjoint (t : Fin (n + 1)) : Disjoint (Q.c t) (Q.memSet t) :=
  Finset.disjoint_left.mpr fun _ hpc hpm => (Finset.mem_filter.mp hpm).2.1 hpc

lemma isReturn_iff_mem_memSet (t : Fin n) : Q.isReturn t ↔ Q.a t ∈ Q.memSet t.castSucc := by
  simp only [isReturn, memSet, Finset.mem_filter]
  constructor
  · rintro ⟨u, hu, hmem⟩
    exact ⟨(Q.mem_visited_iff _).mpr ⟨t.succ, Q.a_mem_succ t⟩, Q.ha_notMem t,
      ⟨u, by simpa using hu, hmem⟩, ⟨t.succ, by simp, Q.a_mem_succ t⟩⟩
  · rintro ⟨_, _, ⟨u, hu, hmem⟩, _⟩; exact ⟨u, by simpa using hu, hmem⟩

lemma memSet_succ (t : Fin n) :
    Q.memSet t.succ =
      (if Q.isStore t then insert (Q.b t) else id)
        (if Q.isReturn t then (Q.memSet t.castSucc).erase (Q.a t) else Q.memSet t.castSucc) := by
  ext p
  have hmem_rhs : p ∈ (if Q.isStore t then insert (Q.b t) else id)
      (if Q.isReturn t then (Q.memSet t.castSucc).erase (Q.a t) else Q.memSet t.castSucc) ↔
      (p = Q.b t ∧ Q.isStore t) ∨ (p ≠ Q.a t ∧ p ∈ Q.memSet t.castSucc) := by
    by_cases hS : Q.isStore t <;> by_cases hI : Q.isReturn t <;> simp [hS, hI]
    · have ha_not : Q.a t ∉ Q.memSet t.castSucc := fun h => hI ((Q.isReturn_iff_mem_memSet t).mpr h)
      exact ⟨fun h => h.elim Or.inl (fun hm => Or.inr ⟨fun heq => ha_not (heq ▸ hm), hm⟩),
        fun h => h.elim Or.inl (fun hm => Or.inr hm.2)⟩
    · have ha_not : Q.a t ∉ Q.memSet t.castSucc := fun h => hI ((Q.isReturn_iff_mem_memSet t).mpr h)
      exact fun hm heq => ha_not (heq ▸ hm)
  rw [hmem_rhs]
  by_cases hpa : p = Q.a t
  · subst hpa
    simp only [Q.a_ne_b t, false_and, ne_eq, not_true_eq_false, or_self, iff_false]
    exact fun h => (Finset.mem_filter.mp h).2.1 (Q.a_mem_succ t)
  · by_cases hpb : p = Q.b t
    · subst hpb
      have hb_not_m : Q.b t ∉ Q.memSet t.castSucc :=
        Finset.disjoint_left.mp (Q.memSet_disjoint t.castSucc) (Q.hb_mem t)
      simp only [true_and, hb_not_m, and_false, or_false]
      simp only [memSet, isStore, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, ⟨v, hv, hmem⟩⟩
        refine ⟨v, ?_, hmem⟩
        have hne : v.val ≠ t.succ.val := fun h => Q.b_notMem_succ t ((Fin.ext h : v = t.succ) ▸ hmem)
        omega
      · rintro ⟨u, hu, hmem⟩
        exact ⟨(Q.mem_visited_iff _).mpr ⟨t.castSucc, Q.hb_mem t⟩, Q.b_notMem_succ t,
          ⟨t.castSucc, by simp, Q.hb_mem t⟩, ⟨u, le_of_lt hu, hmem⟩⟩
    · simp only [hpb, false_and, false_or, ne_eq, hpa, not_false_eq_true, true_and, memSet, Finset.mem_filter]
      have hc_iff : p ∈ Q.c t.succ ↔ p ∈ Q.c t.castSucc := by rw [Q.mem_succ_iff]; simp [hpa, hpb]
      constructor
      · rintro ⟨hv, hns, ⟨u, hu, hmu⟩, ⟨v, hvge, hmv⟩⟩
        have hnc : p ∉ Q.c t.castSucc := fun h => hns (hc_iff.mpr h)
        refine ⟨hv, hnc, ⟨u, ?_, hmu⟩, ⟨v, by simp only [Fin.val_castSucc, Fin.val_succ] at hvge ⊢; omega, hmv⟩⟩
        have hne : u.val ≠ t.succ.val := fun h => hns ((Fin.ext h : u = t.succ) ▸ hmu)
        simp only [Fin.val_castSucc, Fin.val_succ] at hu hne ⊢; omega
      · rintro ⟨hv, hnc, ⟨u, hu, hmu⟩, ⟨v, hvge, hmv⟩⟩
        have hns : p ∉ Q.c t.succ := fun h => hnc (hc_iff.mp h)
        refine ⟨hv, hns, ⟨u, by simp only [Fin.val_castSucc, Fin.val_succ] at hu ⊢; omega, hmu⟩, ⟨v, ?_, hmv⟩⟩
        have hne : v.val ≠ t.castSucc.val := fun h => hnc ((Fin.ext h : v = t.castSucc) ▸ hmv)
        simp only [Fin.val_castSucc, Fin.val_succ] at hvge hne ⊢; omega

lemma memSet_card_le (t : Fin (n + 1)) : (Q.memSet t).card ≤ min t.val (n - t.val) := by
  have h1 : ∀ s : Fin (n + 1), (Q.memSet s).card ≤ s.val := by
    intro s
    induction s using Fin.induction with
    | zero => simp [Q.memSet_zero]
    | succ s ih =>
      have hsub : Q.memSet s.succ ⊆ insert (Q.b s) (Q.memSet s.castSucc) := by
        rw [Q.memSet_succ]; intro p hp
        by_cases hS : Q.isStore s <;> by_cases hI : Q.isReturn s <;> simp [hS, hI] at hp ⊢
        · rcases hp with rfl | ⟨_, hm⟩ <;> [exact Or.inl rfl; exact Or.inr hm]
        · exact hp
        · exact Or.inr hp.2
        · exact Or.inr hp
      have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
  have h2 : ∀ s : Fin (n + 1), (Q.memSet s).card ≤ n - s.val := by
    intro s
    induction s using Fin.reverseInduction with
    | last => simp [Q.memSet_last]
    | cast s ih =>
      have hsub : Q.memSet s.castSucc ⊆ insert (Q.a s) (Q.memSet s.succ) := by
        intro p hp
        by_cases hpa : p = Q.a s
        · exact Finset.mem_insert.mpr (Or.inl hpa)
        · refine Finset.mem_insert_of_mem ?_
          rw [Q.memSet_succ]
          by_cases hS : Q.isStore s <;> by_cases hI : Q.isReturn s <;> simp [hS, hI, hpa, hp]
      have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
  exact le_min (h1 t) (h2 t)

lemma freshBirth_bijection :
    let F := Finset.univ.filter fun t : Fin n => ¬ Q.isReturn t
    Set.InjOn Q.a (F : Set (Fin n)) ∧
    Disjoint (Q.c 0) (F.image Q.a) ∧
    Q.c 0 ∪ F.image Q.a = Q.visited := by
  intro F
  have hinj : Set.InjOn Q.a (F : Set (Fin n)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ¬ Q.isReturn t₁ := (Finset.mem_filter.mp ht₁).2
    have h2 : ¬ Q.isReturn t₂ := (Finset.mem_filter.mp ht₂).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h2 ⟨t₁.succ, by show t₁.val + 1 ≤ t₂.val; omega, heq ▸ Q.a_mem_succ t₁⟩
    · exact h1 ⟨t₂.succ, by show t₂.val + 1 ≤ t₁.val; omega, heq.symm ▸ Q.a_mem_succ t₂⟩
  have hdisj : Disjoint (Q.c 0) (F.image Q.a) := by
    rw [Finset.disjoint_left]
    intro p hp0 hpimg
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hpimg
    exact (Finset.mem_filter.mp htF).2 ⟨0, Nat.zero_le _, hp0⟩
  have hunion : Q.c 0 ∪ F.image Q.a = Q.visited := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h0 | ⟨t, _, rfl⟩)
      · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    · intro hv
      by_cases h0 : p ∈ Q.c 0
      · exact Or.inl h0
      · right
        have hex : (Finset.univ.filter fun t : Fin n => Q.a t = p).Nonempty := by
          rcases Finset.mem_union.mp hv with h0' | himg
          · exact absurd h0' h0
          · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp himg
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
        let S := Finset.univ.filter fun t : Fin n => Q.a t = p
        let t₀ := S.min' hex
        have ht₀_eq : Q.a t₀ = p := (Finset.mem_filter.mp (Finset.min'_mem S hex)).2
        refine ⟨t₀, ?_, ht₀_eq⟩
        rintro ⟨u, hu_le, hu_mem⟩
        rw [ht₀_eq] at hu_mem
        let U := Finset.univ.filter fun v : Fin (n + 1) => v.val ≤ t₀.val ∧ p ∈ Q.c v
        have hU : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_le, hu_mem⟩⟩
        let u₀ := U.min' hU
        have hu₀_m := Finset.mem_filter.mp (Finset.min'_mem U hU)
        have hu₀_pos : 0 < u₀.val := by
          by_contra hz
          exact h0 ((Fin.ext (by simp only [Fin.val_zero]; omega) : u₀ = 0) ▸ hu₀_m.2.2)
        let s : Fin n := ⟨u₀.val - 1, by omega⟩
        have hs_succ : s.succ = u₀ := Fin.ext (by simp [s]; omega)
        have hs_not : p ∉ Q.c s.castSucc := fun hp => by
          have hle := Finset.min'_le U s.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s]; omega, hp⟩)
          have : u₀.val ≤ s.castSucc.val := hle
          simp [s] at this; omega
        rcases (Q.mem_succ_iff s p).mp (hs_succ ▸ hu₀_m.2.2) with ha_eq | ⟨_, hp⟩
        · have hle := Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq.symm⟩)
          have : t₀.val ≤ s.val := hle
          simp [s] at this; omega
        · exact hs_not hp
  exact ⟨hinj, hdisj, hunion⟩

lemma sum_runCount : ∑ p ∈ Q.visited, Q.runCount p = (Q.c 0).card + n := by
  unfold runCount
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => Finset.mem_union_left _ h
  · have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin n)), Q.a t ∈ Q.visited := fun t _ =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : Fin n => (1 : ℕ))
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using hfib

lemma window_weight_identity {V : ℝ} (_hV : V ≠ 0) :
    (∏ p ∈ Q.c 0, primeWeight V p) *
      (∏ t : Fin n, if Q.isReturn t then V⁻¹ else primeWeight V (Q.a t)) =
    (1 / V ^ (Q.c 0).card) * (1 / V) ^ n * ∏ p ∈ Q.visited, (1 : ℝ) / ((p : ℝ) + 1) := by
  let Isteps := Finset.univ.filter fun t : Fin n => Q.isReturn t
  let Fsteps := Finset.univ.filter fun t : Fin n => ¬ Q.isReturn t
  have hsplit : (∏ t : Fin n, if Q.isReturn t then V⁻¹ else primeWeight V (Q.a t)) =
      (∏ _t ∈ Isteps, V⁻¹) * (∏ t ∈ Fsteps, primeWeight V (Q.a t)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => Q.isReturn t)]
    congr 1
    · exact Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
    · exact Finset.prod_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
  have hfresh := Q.freshBirth_bijection
  have hvis_prod : (∏ p ∈ Q.c 0, primeWeight V p) * (∏ t ∈ Fsteps, primeWeight V (Q.a t)) =
      ∏ p ∈ Q.visited, primeWeight V p := by
    have himg : ∏ t ∈ Fsteps, primeWeight V (Q.a t) = ∏ p ∈ Fsteps.image Q.a, primeWeight V p :=
      (Finset.prod_image (f := primeWeight V) (g := Q.a) hfresh.1).symm
    rw [himg, ← Finset.prod_union hfresh.2.1, hfresh.2.2]
  have hcard_F : Fsteps.card + (Q.c 0).card = Q.visited.card := by
    rw [← hfresh.2.2, Finset.card_union_of_disjoint hfresh.2.1,
      Finset.card_image_of_injOn hfresh.1, add_comm]
  have hcard_IF : Isteps.card + Fsteps.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun t => Q.isReturn t)
    simpa [Isteps, Fsteps] using h
  have hV_vis : ∏ p ∈ Q.visited, primeWeight V p =
      (V⁻¹) ^ Q.visited.card * ∏ p ∈ Q.visited, (1 : ℝ) / ((p : ℝ) + 1) := by
    simp_rw [primeWeight, show ∀ p : ℕ, V⁻¹ / ((p : ℝ) + 1) = V⁻¹ * ((1 : ℝ) / ((p : ℝ) + 1)) by intro p; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hI_prod : ∏ _t ∈ Isteps, V⁻¹ = (V⁻¹) ^ Isteps.card := Finset.prod_const _
  calc (∏ p ∈ Q.c 0, primeWeight V p) * (∏ t : Fin n, if Q.isReturn t then V⁻¹ else primeWeight V (Q.a t))
      = ((∏ p ∈ Q.c 0, primeWeight V p) * (∏ t ∈ Fsteps, primeWeight V (Q.a t))) * (∏ _t ∈ Isteps, V⁻¹) := by
          rw [hsplit]; ring
    _ = ((V⁻¹) ^ Q.visited.card * (V⁻¹) ^ Isteps.card) * ∏ p ∈ Q.visited, (1 : ℝ) / ((p : ℝ) + 1) := by
          rw [hvis_prod, hV_vis, hI_prod]; ring
    _ = (V⁻¹) ^ ((Q.c 0).card + n) * ∏ p ∈ Q.visited, (1 : ℝ) / ((p : ℝ) + 1) := by
          rw [← pow_add, show Q.visited.card + Isteps.card = (Q.c 0).card + n by omega]
    _ = (1 / V ^ (Q.c 0).card) * (1 / V) ^ n * ∏ p ∈ Q.visited, (1 : ℝ) / ((p : ℝ) + 1) := by
          rw [pow_add, one_div, one_div, inv_pow]

end OpenWinPath

/-! ### 3B.3 Continuous Model Moment, Birth-Slot Index & Exact Birth-Distinct Trace Identity -/

/-- Visited primes in window `i` along a tuple sequence `c : Fin (n + 1) → Fin k → Finset ℕ`. -/
def pathVisitedPrimes {k n : ℕ} (c : Fin (n + 1) → Fin k → Finset ℕ) (i : Fin k) : Finset ℕ :=
  Finset.univ.biUnion fun t : Fin (n + 1) => c t i

/-- Per-path complex weight of a closed active relative walk `(w, c)` (WITHOUT the local
`∏ (p + 1)⁻¹` Euler product and WITHOUT the `(s, t₀, r̃)` box/good-state indicator, so the
EXACT same weight is used in `TransferOperator.lemma21_root_average_error`!). -/
noncomputable def closedRelPathWeight {k R : ℕ} (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (w : Fin (2 * R + 1) → Vec2) (c : Fin (2 * R + 1) → Fin k → Finset ℕ) : ℂ :=
  let V : ℝ := ∏ i : Fin k, V_i i
  ((kappaJHetero J V_i : ℝ) : ℂ) *
    ∏ t : Fin (2 * R),
      let b_vec := fun i => leftPrime (c t.castSucc i) (c t.succ i)
      let a_vec := fun i => enteredPrime (c t.castSucc i) (c t.succ i)
      let d := tupleProd (fun i => (c t.castSucc i).erase (b_vec i))
      ((1 / (shimProd J : ℝ) * (1 / V) * (D / (d : ℝ)) *
        (η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i)) : ℝ) : ℂ) *
        H_min L_val A₀ Y ψ₁ (det2 (w t.castSucc) (w t.succ) / (d : ℤ))
          ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)

/-- Closed, line-consistent, good-state relative walk predicate inside `W_set`. -/
def isValidClosedRelWalk {k R : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (W_set : Finset Vec2) (V_i lam : Fin k → ℝ) (Y D rTilde : ℝ)
    (w : Fin (2 * R + 1) → Vec2) (c : Fin (2 * R + 1) → Fin k → Finset ℕ) : Prop :=
  w 0 = (1, 0) ∧ w (Fin.last (2 * R)) = (1, 0) ∧
  (∀ t : Fin (2 * R + 1), w t ∈ W_set ∧ c t ∈ activeTuples P J ∧
    isGoodPhase P V_i lam Y (c t) (rhoRatio (w t) (bezoutComp (w t)) rTilde)) ∧
  (∀ t : Fin (2 * R),
    isActiveStep P (c t.castSucc) (c t.succ) ∧
    (let d := tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i)))
     D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 (w t.castSucc) (w t.succ))) ∧
  (∀ (i : Fin k) (p : ℕ) (t₁ t₂ : Fin (2 * R + 1)),
    p ∈ c t₁ i → p ∈ c t₂ i → lineCode p (w t₁) = lineCode p (w t₂))

/-- Continuous prime-lifetime model `2R`-step moment `M_R^{(h)}(W_set, r̃)`. -/
noncomputable def contModelMoment {k R : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (W_set : Finset Vec2) (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) : ℂ :=
  ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_set),
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J),
      if isValidClosedRelWalk P J W_set V_i lam Y D rTilde w c then
        closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ w c *
          ((∏ i : Fin k, ∏ p ∈ pathVisitedPrimes c i, (1 : ℝ) / ((p : ℝ) + 1) : ℝ) : ℂ)
      else 0

lemma closedRelPathWeight_im_eq_zero {k R : ℕ} (J : Fin k → ℕ) (V_i : Fin k → ℝ)
    (L_val A₀ Y D : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (w : Fin (2 * R + 1) → Vec2) (c : Fin (2 * R + 1) → Fin k → Finset ℕ) :
    (closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ w c).im = 0 := by
  unfold closedRelPathWeight
  have hprod_im : ∀ (s : Finset (Fin (2 * R))) (f : Fin (2 * R) → ℂ),
      (∀ t ∈ s, (f t).im = 0) → (∏ t ∈ s, f t).im = 0 := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Complex.mul_im, hf a (Finset.mem_insert_self a t),
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
      ring
  have hstep : ∀ t : Fin (2 * R),
      (((1 / (shimProd J : ℝ) * (1 / ∏ i, V_i i) *
          (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
          (η_Y (∏ i, enteredPrime (c t.castSucc i) (c t.succ i)) *
           η_Y (∏ i, leftPrime (c t.castSucc i) (c t.succ i))) : ℝ) : ℂ) *
        H_min L_val A₀ Y ψ₁
          (det2 (w t.castSucc) (w t.succ) /
            (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
          ((∏ i, enteredPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)
          ((∏ i, leftPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)).im = 0 := fun t => by
    rw [Complex.mul_im, Complex.ofReal_im, H_min_im_eq_zero]; ring
  rw [Complex.mul_im, Complex.ofReal_im, hprod_im _ _ (fun t _ => hstep t)]; ring

lemma contModelMoment_im_eq_zero {k R : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (W_set : Finset Vec2) (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ)
    (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ) :
    (contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁).im = 0 := by
  unfold contModelMoment
  simp only [Complex.im_sum]
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun c _ => ?_
  split_ifs
  · rw [Complex.mul_im, Complex.ofReal_im, closedRelPathWeight_im_eq_zero]; ring
  · simp

/-- Total number of initial birth slots `∑_i (J i + 1)`. -/
def initSlotCount {k : ℕ} (J : Fin k → ℕ) : ℕ := ∑ i : Fin k, (J i + 1)

/-- Total number of birth slots `M_tot = ∑_i (J i + 1) + 2 * R * k`. -/
def totalBirthSlots (k R : ℕ) (J : Fin k → ℕ) : ℕ := initSlotCount J + 2 * R * k

/-- Disjoint union of initial birth slots `(i, r)` and step birth slots `(t, i)`. -/
abbrev BirthSlot {k : ℕ} (J : Fin k → ℕ) (R : ℕ) :=
  ((i : Fin k) × Fin (J i + 1)) ⊕ (Fin (2 * R) × Fin k)

/-- Explicit chronological index of a `BirthSlot`: all `Init` slots precede all `Step (t, i)` slots,
and `Step (t₁, i₁)` precedes `Step (t₂, i₂)` lexicographically in `(t, i)`. -/
def birthSlotIdx {k R : ℕ} (J : Fin k → ℕ) : BirthSlot J R → ℕ
  | Sum.inl ⟨i, r⟩ => (∑ j ∈ Finset.univ.filter (· < i), (J j + 1)) + r.val
  | Sum.inr (t, i) => initSlotCount J + t.val * k + i.val

lemma birthSlotIdx_lt {k R : ℕ} (J : Fin k → ℕ) (u : BirthSlot J R) :
    birthSlotIdx J u < totalBirthSlots k R J := by
  cases u with
  | inl ir =>
    rcases ir with ⟨i, r⟩
    have hsplit : (∑ j ∈ Finset.univ.filter (· < i), (J j + 1)) + (J i + 1) ≤ initSlotCount J := by
      have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
      have hnot : i ∉ Finset.univ.filter (· < i) := by simp
      have hsum := Finset.sum_le_sum_of_subset hsub (f := fun j => J j + 1)
      rw [Finset.sum_insert hnot] at hsum
      unfold initSlotCount; omega
    simp only [birthSlotIdx, totalBirthSlots]; have := r.isLt; omega
  | inr ti =>
    rcases ti with ⟨t, i⟩
    simp only [birthSlotIdx, totalBirthSlots]
    have ht : t.val + 1 ≤ 2 * R := t.isLt
    have hi : i.val < k := i.isLt
    have hmul : (t.val + 1) * k ≤ (2 * R) * k := Nat.mul_le_mul_right k ht
    rw [add_mul, one_mul] at hmul; omega

lemma birthSlotIdx_inl_lt_init {k R : ℕ} (J : Fin k → ℕ) (ir : (i : Fin k) × Fin (J i + 1)) :
    birthSlotIdx (R := R) J (Sum.inl ir) < initSlotCount J := by
  rcases ir with ⟨i, r⟩
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum := Finset.sum_le_sum_of_subset hsub (f := fun j => J j + 1)
  rw [Finset.sum_insert hnot] at hsum
  simp only [birthSlotIdx, initSlotCount]; have := r.isLt; omega

lemma birthSlotIdx_injective {k R : ℕ} (J : Fin k → ℕ) :
    Function.Injective (birthSlotIdx (R := R) J) := by
  intro u v huv
  cases u with
  | inl ir₁ =>
    cases v with
    | inl ir₂ =>
      rcases ir₁ with ⟨i₁, r₁⟩; rcases ir₂ with ⟨i₂, r₂⟩
      have hi : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjf
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hjf).2 hlt⟩
          have hnot : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
          have hsum := Finset.sum_le_sum_of_subset hsub (f := fun j => J j + 1)
          rw [Finset.sum_insert hnot] at hsum
          simp only [birthSlotIdx] at huv; have := r₁.isLt; omega
        · have hsub : insert i₂ (Finset.univ.filter (· < i₂)) ⊆ Finset.univ.filter (· < i₁) := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjf
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hjf).2 hgt⟩
          have hnot : i₂ ∉ Finset.univ.filter (· < i₂) := by simp
          have hsum := Finset.sum_le_sum_of_subset hsub (f := fun j => J j + 1)
          rw [Finset.sum_insert hnot] at hsum
          simp only [birthSlotIdx] at huv; have := r₂.isLt; omega
      subst hi
      simp only [birthSlotIdx] at huv
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr; rfl
    | inr ti₂ =>
      have h1 := birthSlotIdx_inl_lt_init (R := R) J ir₁
      simp only [birthSlotIdx] at huv h1; omega
  | inr ti₁ =>
    cases v with
    | inl ir₂ =>
      have h2 := birthSlotIdx_inl_lt_init (R := R) J ir₂
      simp only [birthSlotIdx] at huv h2; omega
    | inr ti₂ =>
      rcases ti₁ with ⟨t₁, i₁⟩; rcases ti₂ with ⟨t₂, i₂⟩
      simp only [birthSlotIdx] at huv
      have hti : t₁.val * k + i₁.val = t₂.val * k + i₂.val := by omega
      have ht : t₁ = t₂ := Fin.ext (by
        have h1 := i₁.isLt; have h2 := i₂.isLt
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (t₁.val + 1) * k ≤ t₂.val * k := Nat.mul_le_mul_right k (by omega)
          rw [add_mul, one_mul] at this; omega
        · have : (t₂.val + 1) * k ≤ t₁.val * k := Nat.mul_le_mul_right k (by omega)
          rw [add_mul, one_mul] at this; omega)
      subst ht
      have hi : i₁ = i₂ := Fin.ext (by omega)
      subst hi; rfl

/-- Chronological bijection `BirthSlot J R ≃ Fin (totalBirthSlots k R J)`. -/
noncomputable def birthSlotEquiv {k R : ℕ} (J : Fin k → ℕ) :
    BirthSlot J R ≃ Fin (totalBirthSlots k R J) := by
  let f : BirthSlot J R → Fin (totalBirthSlots k R J) := fun u =>
    ⟨birthSlotIdx J u, birthSlotIdx_lt J u⟩
  have hcard : Fintype.card (BirthSlot J R) = Fintype.card (Fin (totalBirthSlots k R J)) := by
    rw [Fintype.card_fin]
    simp [BirthSlot, totalBirthSlots, initSlotCount, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin]
  have hinj : Function.Injective f := fun u v huv =>
    birthSlotIdx_injective J (congrArg Fin.val huv)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

lemma birthSlotEquiv_val {k R : ℕ} (J : Fin k → ℕ) (u : BirthSlot J R) :
    (birthSlotEquiv J u).val = birthSlotIdx J u := rfl

/-- Ordered listings `γ₀ : ∀ i, Fin (J i + 1) → c₀ i` (injective on each window). -/
def orderedTupleFinset {k : ℕ} (J : Fin k → ℕ) (c₀ : Fin k → Finset ℕ) :
    Finset (∀ i : Fin k, Fin (J i + 1) → ℕ) :=
  Fintype.piFinset fun i : Fin k =>
    (Fintype.piFinset fun _ : Fin (J i + 1) => c₀ i).filter Function.Injective

lemma card_orderedTupleFinset {k : ℕ} (J : Fin k → ℕ) {c₀ : Fin k → Finset ℕ}
    (hcard : ∀ i, (c₀ i).card = J i + 1) :
    (orderedTupleFinset J c₀).card = ∏ i : Fin k, (J i + 1).factorial := by
  unfold orderedTupleFinset
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcard_s : Fintype.card { p // p ∈ c₀ i } = J i + 1 := by
    rw [Fintype.card_coe, hcard i]
  let e : Fin (J i + 1) ≃ { p // p ∈ c₀ i } := (Fintype.equivFinOfCardEq hcard_s).symm
  have hbij : ((Fintype.piFinset fun _ : Fin (J i + 1) => c₀ i).filter Function.Injective).card =
      Fintype.card (Equiv.Perm (Fin (J i + 1))) := by
    refine Finset.card_bij (fun g hg => ?_) ?_ ?_ ?_
    · have hg' := Finset.mem_filter.mp hg
      have hmem : ∀ r, g r ∈ c₀ i := Fintype.mem_piFinset.mp hg'.1
      let g' : Fin (J i + 1) → Fin (J i + 1) := fun r => e.symm ⟨g r, hmem r⟩
      have hginj : Function.Injective g' := fun r₁ r₂ h =>
        hg'.2 (congrArg Subtype.val (e.symm.injective h))
      exact Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hginj)
    · intro _ _; exact Finset.mem_univ _
    · intro g₁ hg₁ g₂ hg₂ heq
      funext r
      have h1 := congrArg (fun π : Equiv.Perm (Fin (J i + 1)) => e (π r)) heq
      simpa using congrArg Subtype.val h1
    · intro π _
      refine ⟨fun r => (e (π r)).1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => (e (π r)).2, ?_⟩
        intro r₁ r₂ h
        exact π.injective (e.injective (Subtype.ext h))
      · ext r; simp
  rw [hbij, Fintype.card_perm, Fintype.card_fin]

/-- Birth-slot integer value `f(u)` of a model trajectory `(γ₀, x_seq, SI)`:
- `Init ⟨i, r⟩` takes `(γ₀ i r : ℤ)` (`> 0`),
- `Step (t, i)` takes `-(1 + t * k + i)` (`< 0`, pairwise distinct) if `i ∈ (SI t).2`,
  and `(enteredPrime (c_t i) (c_{t+1} i) : ℤ)` (`> 0`) if `i ∉ (SI t).2`. -/
noncomputable def birthSlotVal {k R : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (γ₀ : ∀ i : Fin k, Fin (J i + 1) → ℕ)
    (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
    (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k))
    (u : Fin (totalBirthSlots k R J)) : ℤ :=
  match (birthSlotEquiv J).symm u with
  | Sum.inl ⟨i, r⟩ => (γ₀ i r : ℤ)
  | Sum.inr (t, i) =>
    if i ∈ (SI t).2 then -(1 + ((t.val * k + i.val : ℕ) : ℤ))
    else (enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) : ℤ)

/-- Collapse of `modelKernelBlock` using uniqueness of `(b_vec, a_vec)` from `(c, c')`. -/
private lemma modelKernelBlock_eq_single {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (Y D rTilde : ℝ) (η_Y : ℕ → ℝ)
    (K_edge : ℤ → ℤ → ℤ → ℂ) (tw : Fin k → ℕ → ℂ)
    (S I : Finset (Fin k)) (x y : ModelState P J M₀_mem W_set) :
    let w := x.val.1
    let c := x.val.2.1
    let m := x.val.2.2
    let w' := y.val.1
    let c' := y.val.2.1
    let m' := y.val.2.2
    let b_vec := fun i => leftPrime (c i) (c' i)
    let a_vec := fun i => enteredPrime (c i) (c' i)
    let d_tuple := fun i => (c i).erase (b_vec i)
    let d := tupleProd d_tuple
    modelKernelBlock V_i lam Y D rTilde η_Y K_edge tw S I x y =
      if isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
         isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde) ∧
         isActiveStep P c c' ∧
         D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' ∧
         (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                       else a_vec i ∉ (m i).image Prod.fst) ∧
         (m' = fun i =>
           (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
           (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i)) then
        ((1 / (shimProd J : ℝ) : ℝ) : ℂ) * ((D / (d : ℝ) : ℝ) : ℂ) *
          (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
          ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
          ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
          K_edge (det2 w w' / (d : ℤ)) ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
      else 0 := by
  intro w c m w' c' m' b_vec a_vec d_tuple d
  unfold modelKernelBlock
  by_cases hgood :
      isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
      isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde)
  · rw [ite_eq_left hgood]
    by_cases hstep : isActiveStep P c c'
    · have hb_in : b_vec ∈ Fintype.piFinset c := Fintype.mem_piFinset.mpr fun i => (hstep i).1
      have ha_in : a_vec ∈ Fintype.piFinset (fun i => P i \ c i) :=
        Fintype.mem_piFinset.mpr fun i => (hstep i).2.1
      have hsum_b :
          (∑ b ∈ Fintype.piFinset c,
            let dt := fun i => (c i).erase (b i)
            let d' := tupleProd dt
            if D ≤ (d' : ℝ) ∧ (d' : ℝ) < 2 * D ∧ (d' : ℤ) ∣ det2 w w' then
              ((D / (d' : ℝ) : ℝ) : ℂ) *
                ∑ a ∈ Fintype.piFinset (fun i => P i \ c i),
                  if (c' = fun i => insert (a i) (dt i)) ∧
                     (∀ i : Fin k, if i ∈ I then (a i, lineCode (a i) w') ∈ m i
                                   else a i ∉ (m i).image Prod.fst) ∧
                     (m' = fun i =>
                       (if i ∈ S then insert (b i, lineCode (b i) w) else id)
                       (if i ∈ I then (m i).erase (a i, lineCode (a i) w') else m i)) then
                    (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a i)) *
                      ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a i) : ℝ) : ℂ) *
                      ((η_Y (∏ i, a i) * η_Y (∏ i, b i) : ℝ) : ℂ) *
                      K_edge (det2 w w' / (d' : ℤ)) ((∏ i, a i : ℕ) : ℤ) ((∏ i, b i : ℕ) : ℤ)
                  else 0
            else 0) =
          (if D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' then
            ((D / (d : ℝ) : ℝ) : ℂ) *
              if (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                               else a_vec i ∉ (m i).image Prod.fst) ∧
                 (m' = fun i =>
                   (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
                   (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i)) then
                (∏ i : Fin k, if i ∈ I then (1 : ℂ) else tw i (a_vec i)) *
                  ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ S) (i ∈ I) (a_vec i) : ℝ) : ℂ) *
                  ((η_Y (∏ i, a_vec i) * η_Y (∏ i, b_vec i) : ℝ) : ℂ) *
                  K_edge (det2 w w' / (d : ℤ)) ((∏ i, a_vec i : ℕ) : ℤ) ((∏ i, b_vec i : ℕ) : ℤ)
              else 0
           else 0) := by
        rw [Finset.sum_eq_single b_vec]
        · dsimp only
          by_cases hd_ok : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w'
          · rw [ite_eq_left hd_ok, ite_eq_left hd_ok]
            congr 1
            rw [Finset.sum_eq_single a_vec]
            · have hc'_eq : c' = fun i => insert (a_vec i) (d_tuple i) :=
                funext fun i => (hstep i).2.2
              dsimp only [d_tuple, d]
              rw [hc'_eq]
              simp only [d_tuple, true_and]
            · intro a ha hne
              by_cases hc : (c' = fun i => insert (a i) (d_tuple i)) ∧
                  (∀ i : Fin k, if i ∈ I then (a i, lineCode (a i) w') ∈ m i
                                else a i ∉ (m i).image Prod.fst) ∧
                  (m' = fun i =>
                    (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
                    (if i ∈ I then (m i).erase (a i, lineCode (a i) w') else m i))
              · exfalso
                have huniq := (active_step_unique_iff P (Fintype.mem_piFinset.mp hb_in)
                  (Fintype.mem_piFinset.mp ha)).mp hc.1
                exact hne huniq.2.2
              · exact ite_eq_right hc
            · intro hnot; exact absurd ha_in hnot
          · rw [ite_eq_right hd_ok, ite_eq_right hd_ok]
        · intro b hb hne
          dsimp only
          set dt := fun i => (c i).erase (b i)
          set d' := tupleProd dt
          by_cases hd_ok : D ≤ (d' : ℝ) ∧ (d' : ℝ) < 2 * D ∧ (d' : ℤ) ∣ det2 w w'
          · rw [ite_eq_left hd_ok, Finset.sum_eq_zero, mul_zero]
            intro a ha
            by_cases hc : (c' = fun i => insert (a i) (dt i)) ∧
                (∀ i : Fin k, if i ∈ I then (a i, lineCode (a i) w') ∈ m i
                              else a i ∉ (m i).image Prod.fst) ∧
                (m' = fun i =>
                  (if i ∈ S then insert (b i, lineCode (b i) w) else id)
                  (if i ∈ I then (m i).erase (a i, lineCode (a i) w') else m i))
            · exfalso
              have huniq := (active_step_unique_iff P (Fintype.mem_piFinset.mp hb)
                (Fintype.mem_piFinset.mp ha)).mp hc.1
              exact hne huniq.2.1
            · exact ite_eq_right hc
          · exact ite_eq_right hd_ok
        · intro hnot; exact absurd hb_in hnot
      rw [hsum_b]
      by_cases hrest :
          D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' ∧
          (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                        else a_vec i ∉ (m i).image Prod.fst) ∧
          (m' = fun i =>
            (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
            (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i))
      · rw [ite_eq_left ⟨hrest.1, hrest.2.1, hrest.2.2.1⟩,
          ite_eq_left ⟨hrest.2.2.2.1, hrest.2.2.2.2⟩,
          ite_eq_left ⟨hgood.1, hgood.2, hstep, hrest⟩]
        ring
      · have hnot : ¬ (isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
            isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde) ∧
            isActiveStep P c c' ∧
            D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' ∧
            (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                          else a_vec i ∉ (m i).image Prod.fst) ∧
            (m' = fun i =>
              (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
              (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i))) :=
          fun h => hrest h.2.2.2
        rw [ite_eq_right hnot]
        by_cases h1 : D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w'
        · have h2 : ¬ ((∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                          else a_vec i ∉ (m i).image Prod.fst) ∧
              (m' = fun i =>
                (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
                (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i))) :=
            fun h => hrest ⟨h1.1, h1.2.1, h1.2.2, h.1, h.2⟩
          rw [ite_eq_left h1, ite_eq_right h2, mul_zero, mul_zero]
        · rw [ite_eq_right h1, mul_zero]
    · have hnot : ¬ (isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
          isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde) ∧
          isActiveStep P c c' ∧
          D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' ∧
          (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                        else a_vec i ∉ (m i).image Prod.fst) ∧
          (m' = fun i =>
            (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
            (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i))) :=
        fun h => hstep h.2.2.1
      rw [ite_eq_right hnot, Finset.sum_eq_zero, mul_zero]
      intro b hb
      dsimp only
      split_ifs with hd_ok
      · rw [Finset.sum_eq_zero, mul_zero]
        intro a ha
        split_ifs with hc
        · exfalso
          exact hstep ((active_step_unique_iff P (Fintype.mem_piFinset.mp hb)
            (Fintype.mem_piFinset.mp ha)).mp hc.1).1
        · rfl
      · rfl
  · have hnot : ¬ (isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
        isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde) ∧
        isActiveStep P c c' ∧
        D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' ∧
        (∀ i : Fin k, if i ∈ I then (a_vec i, lineCode (a_vec i) w') ∈ m i
                      else a_vec i ∉ (m i).image Prod.fst) ∧
        (m' = fun i =>
          (if i ∈ S then insert (b_vec i, lineCode (b_vec i) w) else id)
          (if i ∈ I then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i))) :=
      fun h => hgood ⟨h.1, h.2.1⟩
    rw [ite_eq_right hgood, ite_eq_right hnot]

/-- Single-trajectory complex weight of a `ModelState` walk `(x_seq, SI)` with empty endpoint
memories and `w 0 = w (2R) = (1, 0)`. -/
noncomputable def modelTrajWeight {k R : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
    (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k)) : ℂ :=
  if (x_seq 0).val.1 = (1, 0) ∧ (x_seq 0).val.2.2 = (fun _ => ∅) ∧
     (x_seq (Fin.last (2 * R))).val.1 = (1, 0) ∧ (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅) then
    ((modelMeasure V_i (x_seq 0) : ℝ) : ℂ) *
      ∏ t : Fin (2 * R),
        modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
          (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ)
  else 0

/-- Canonical lifetime trajectory predicate for `(x_seq, SI)`: `(w, c)` is a valid closed
relative walk, endpoint memories vanish, `(SI t)` matches exact future-store / past-return,
and memory updates match `modelKernelBlock`. -/
private def isCanonModelTraj {k R : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2}
    (V_i lam : Fin k → ℝ) (Y D rTilde : ℝ)
    (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
    (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k)) : Prop :=
  let w := fun t => (x_seq t).val.1
  let c := fun t => (x_seq t).val.2.1
  isValidClosedRelWalk P J W_set V_i lam Y D rTilde w c ∧
  (x_seq 0).val.2.2 = (fun _ => ∅) ∧
  (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅) ∧
  (∀ (t : Fin (2 * R)) (i : Fin k),
    (i ∈ (SI t).1 ↔ ∃ u : Fin (2 * R + 1), t.succ.val < u.val ∧ leftPrime (c t.castSucc i) (c t.succ i) ∈ c u i) ∧
    (i ∈ (SI t).2 ↔ ∃ u : Fin (2 * R + 1), u.val ≤ t.val ∧ enteredPrime (c t.castSucc i) (c t.succ i) ∈ c u i)) ∧
  (∀ (t : Fin (2 * R)) (i : Fin k),
    (x_seq t.succ).val.2.2 i =
      (if i ∈ (SI t).1 then insert (leftPrime (c t.castSucc i) (c t.succ i),
          lineCode (leftPrime (c t.castSucc i) (c t.succ i)) (w t.castSucc)) else id)
      (if i ∈ (SI t).2 then ((x_seq t.castSucc).val.2.2 i).erase
          (enteredPrime (c t.castSucc i) (c t.succ i),
            lineCode (enteredPrime (c t.castSucc i) (c t.succ i)) (w t.succ))
       else (x_seq t.castSucc).val.2.2 i))

/-- Characterization of birth-slot injectivity on nonzero `ModelState` trajectories:
independent of `γ₀`, `Function.Injective (birthSlotVal γ₀ x_seq SI) ↔ isCanonModelTraj ... x_seq SI`. -/
private lemma birthSlotVal_injective_iff_isCanonModelTraj {k R : ℕ} (hR : 1 ≤ R)
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w)
    (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
    (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k))
    (hnz : modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI ≠ 0)
    (γ₀ : ∀ i : Fin k, Fin (J i + 1) → ℕ)
    (hγ₀ : γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1) :
    Function.Injective (birthSlotVal γ₀ x_seq SI) ↔ isCanonModelTraj V_i lam Y D rTilde x_seq SI := by
  unfold modelTrajWeight at hnz
  have hend : (x_seq 0).val.1 = (1, 0) ∧ (x_seq 0).val.2.2 = (fun _ => ∅) ∧
      (x_seq (Fin.last (2 * R))).val.1 = (1, 0) ∧ (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅) := by
    by_contra h; exact hnz (ite_eq_right h)
  rw [ite_eq_left hend] at hnz
  have hprod_nz : ∏ t : Fin (2 * R),
      modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
        (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ) ≠ 0 :=
    (mul_ne_zero_iff.mp hnz).2
  have hblk_cond : ∀ t : Fin (2 * R),
      let w := (x_seq t.castSucc).val.1
      let c := (x_seq t.castSucc).val.2.1
      let m := (x_seq t.castSucc).val.2.2
      let w' := (x_seq t.succ).val.1
      let c' := (x_seq t.succ).val.2.1
      let m' := (x_seq t.succ).val.2.2
      let b_vec := fun i => leftPrime (c i) (c' i)
      let a_vec := fun i => enteredPrime (c i) (c' i)
      let d := tupleProd (fun i => (c i).erase (b_vec i))
      isGoodPhase P V_i lam Y c (rhoRatio w (bezoutComp w) rTilde) ∧
      isGoodPhase P V_i lam Y c' (rhoRatio w' (bezoutComp w') rTilde) ∧
      isActiveStep P c c' ∧
      D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧ (d : ℤ) ∣ det2 w w' ∧
      (∀ i : Fin k, if i ∈ (SI t).2 then (a_vec i, lineCode (a_vec i) w') ∈ m i
                    else a_vec i ∉ (m i).image Prod.fst) ∧
      (m' = fun i =>
        (if i ∈ (SI t).1 then insert (b_vec i, lineCode (b_vec i) w) else id)
        (if i ∈ (SI t).2 then (m i).erase (a_vec i, lineCode (a_vec i) w') else m i)) := by
    intro t
    have htnz : modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
        (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hprod_nz t (Finset.mem_univ t)
    rw [modelKernelBlock_eq_single] at htnz
    by_contra h; exact htnz (ite_eq_right h)
  set w := fun t => (x_seq t).val.1
  set c := fun t => (x_seq t).val.2.1
  set m := fun t => (x_seq t).val.2.2
  let Qwin : Fin k → OpenWinPath (2 * R) := fun i =>
    { c := fun t => c t i
      a := fun t => enteredPrime (c t.castSucc i) (c t.succ i)
      b := fun t => leftPrime (c t.castSucc i) (c t.succ i)
      hb_mem := fun t => ((hblk_cond t).2.2.1 i).1
      ha_notMem := fun t => (Finset.mem_sdiff.mp ((hblk_cond t).2.2.1 i).2.1).2
      hstep := fun t => ((hblk_cond t).2.2.1 i).2.2 }
  have hm_earlier : ∀ (t : Fin (2 * R + 1)) (i : Fin k) (p : ℕ) (ℓ : Option ℕ),
      (p, ℓ) ∈ m t i → ∃ u : Fin (2 * R + 1), u.val < t.val ∧ p ∈ c u i := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro i p ℓ hmem
      rw [show m 0 i = ∅ from congrFun hend.2.1 i] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | succ t ih =>
      intro i p ℓ hmem
      have hmupd := congrFun (hblk_cond t).2.2.2.2.2.2.2 i
      rw [show m t.succ i = _ from hmupd] at hmem
      by_cases hS : i ∈ (SI t).1 <;> by_cases hI : i ∈ (SI t).2 <;> simp [hS, hI] at hmem
      · rcases hmem with ⟨rfl, _⟩ | ⟨_, hmprev⟩
        · exact ⟨t.castSucc, by simp, ((hblk_cond t).2.2.1 i).1⟩
        · obtain ⟨u, hu, hcu⟩ := ih i p ℓ hmprev
          exact ⟨u, by simp only [Fin.val_castSucc, Fin.val_succ] at hu ⊢; omega, hcu⟩
      · rcases hmem with ⟨rfl, _⟩ | hmprev
        · exact ⟨t.castSucc, by simp, ((hblk_cond t).2.2.1 i).1⟩
        · obtain ⟨u, hu, hcu⟩ := ih i p ℓ hmprev
          exact ⟨u, by simp only [Fin.val_castSucc, Fin.val_succ] at hu ⊢; omega, hcu⟩
      · obtain ⟨u, hu, hcu⟩ := ih i p ℓ hmem.2
        exact ⟨u, by simp only [Fin.val_castSucc, Fin.val_succ] at hu ⊢; omega, hcu⟩
      · obtain ⟨u, hu, hcu⟩ := ih i p ℓ hmem
        exact ⟨u, by simp only [Fin.val_castSucc, Fin.val_succ] at hu ⊢; omega, hcu⟩
  have hm_later : ∀ (t : Fin (2 * R + 1)) (i : Fin k) (p : ℕ) (ℓ : Option ℕ),
      (p, ℓ) ∈ m t i → ∃ s : Fin (2 * R), t.val ≤ s.val ∧ i ∈ (SI s).2 ∧
        (Qwin i).a s = p ∧ lineCode p (w s.succ) = ℓ := by
    intro t
    induction t using Fin.reverseInduction with
    | last =>
      intro i p ℓ hmem
      rw [show m (Fin.last (2 * R)) i = ∅ from congrFun hend.2.2.2 i] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | cast t ih =>
      intro i p ℓ hmem
      by_cases her : i ∈ (SI t).2 ∧ (Qwin i).a t = p ∧ lineCode p (w t.succ) = ℓ
      · exact ⟨t, le_rfl, her⟩
      · have hmem' : (p, ℓ) ∈ m t.succ i := by
          have hmupd := congrFun (hblk_cond t).2.2.2.2.2.2.2 i
          rw [show m t.succ i = _ from hmupd]
          have hne_pair : i ∈ (SI t).2 →
              p = (Qwin i).a t → ℓ ≠ lineCode ((Qwin i).a t) (w t.succ) := by
            intro hI hp hℓ; apply her
            exact ⟨hI, hp.symm, by rw [← hp] at hℓ; exact hℓ.symm⟩
          by_cases hS : i ∈ (SI t).1 <;> by_cases hI : i ∈ (SI t).2 <;> simp [hS, hI]
          · right; exact ⟨hne_pair hI, hmem⟩
          · right; exact hmem
          · exact ⟨hne_pair hI, hmem⟩
          · exact hmem
        obtain ⟨s, hs, hI, ha, hlc⟩ := ih i p ℓ hmem'
        exact ⟨s, by simp only [Fin.val_castSucc, Fin.val_succ] at hs ⊢; omega, hI, ha, hlc⟩
  have hγ₀_props : ∀ i : Fin k, (∀ r, γ₀ i r ∈ c 0 i) ∧ Function.Injective (γ₀ i) ∧
      (∀ p ∈ c 0 i, ∃ r : Fin (J i + 1), γ₀ i r = p) := by
    intro i
    have hmi := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hγ₀ i)
    have hmem : ∀ r, γ₀ i r ∈ c 0 i := Fintype.mem_piFinset.mp hmi.1
    refine ⟨hmem, hmi.2, fun p hp => ?_⟩
    have himg_sub : (Finset.univ : Finset (Fin (J i + 1))).image (γ₀ i) ⊆ c 0 i := by
      intro q hq; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq; exact hmem r
    have himg_eq : (Finset.univ : Finset (Fin (J i + 1))).image (γ₀ i) = c 0 i :=
      Finset.eq_of_subset_of_card_le himg_sub (by
        rw [Finset.card_image_of_injective _ hmi.2, Finset.card_univ, Fintype.card_fin,
          ((modelState_props (x_seq 0)).2.1 i).2])
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hp)
    exact ⟨r, hr⟩
  constructor
  · intro hinj
    have hI_eq : ∀ (t : Fin (2 * R)) (i : Fin k), i ∈ (SI t).2 ↔ (Qwin i).isReturn t := by
      intro t i
      constructor
      · intro hI
        have hm := (hblk_cond t).2.2.2.2.2.2.1 i
        rw [ite_eq_left hI] at hm
        obtain ⟨u, hu, hcu⟩ := hm_earlier t.castSucc i _ _ hm
        exact ⟨u, by simp only [Fin.val_castSucc] at hu; omega, hcu⟩
      · intro hret
        by_contra hnotI
        obtain ⟨u, hu, hcu⟩ := hret
        set p := (Qwin i).a t
        let U := Finset.univ.filter fun v : Fin (2 * R + 1) => v.val ≤ t.val ∧ p ∈ c v i
        have hU : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hcu⟩⟩
        let u₀ := U.min' hU
        have hu₀_m := Finset.mem_filter.mp (Finset.min'_mem U hU)
        have hu₀_le : u₀.val ≤ t.val := hu₀_m.2.1
        by_cases hu0 : u₀.val = 0
        · have hp0 : p ∈ c 0 i := (Fin.ext hu0 : u₀ = 0) ▸ hu₀_m.2.2
          obtain ⟨r, hr⟩ := (hγ₀_props i).2.2 p hp0
          have hval : birthSlotVal γ₀ x_seq SI (birthSlotEquiv J (Sum.inl ⟨i, r⟩)) =
              birthSlotVal γ₀ x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) := by
            unfold birthSlotVal
            simp only [Equiv.symm_apply_apply, hnotI, ↓reduceIte, hr]; rfl
          have hslot := (birthSlotEquiv J).injective (hinj hval)
          cases hslot
        · have hu₀_pos : 0 < u₀.val := Nat.pos_of_ne_zero hu0
          let s : Fin (2 * R) := ⟨u₀.val - 1, by omega⟩
          have hs_succ : s.succ = u₀ := Fin.ext (by simp [s]; omega)
          have hs_not : p ∉ c s.castSucc i := fun hp => by
            have hle := Finset.min'_le U s.castSucc
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s]; omega, hp⟩)
            have : u₀.val ≤ s.castSucc.val := hle
            simp [s] at this; omega
          rcases ((Qwin i).mem_succ_iff s p).mp (hs_succ ▸ hu₀_m.2.2) with ha_eq | ⟨_, hp⟩
          · have hs_notI : i ∉ (SI s).2 := by
              intro hsI
              have hm := (hblk_cond s).2.2.2.2.2.2.1 i
              rw [ite_eq_left hsI] at hm
              obtain ⟨v, hv, hcv⟩ := hm_earlier s.castSucc i _ _ hm
              have hle := Finset.min'_le U v
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s] at hv ⊢; omega, ha_eq ▸ hcv⟩)
              have : u₀.val ≤ v.val := hle
              simp [s] at hv; omega
            have hval : birthSlotVal γ₀ x_seq SI (birthSlotEquiv J (Sum.inr (s, i))) =
                birthSlotVal γ₀ x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) := by
              unfold birthSlotVal
              simp only [Equiv.symm_apply_apply, hs_notI, hnotI, ↓reduceIte]
              exact congrArg Nat.cast ha_eq.symm
            have hslot := (birthSlotEquiv J).injective (hinj hval)
            have hst : s = t := congrArg Prod.fst (Sum.inr.inj hslot)
            have : s.val < t.val := by simp [s]; omega
            omega
          · exact hs_not hp
    have hS_eq : ∀ (t : Fin (2 * R)) (i : Fin k), i ∈ (SI t).1 ↔ (Qwin i).isStore t := by
      intro t i
      constructor
      · intro hS
        have hmem' : ((Qwin i).b t, lineCode ((Qwin i).b t) (w t.castSucc)) ∈ m t.succ i := by
          have hmupd := congrFun (hblk_cond t).2.2.2.2.2.2.2 i
          rw [show m t.succ i = _ from hmupd, ite_eq_left hS]
          exact Finset.mem_insert_self _ _
        obtain ⟨s, hs, _, ha, _⟩ := hm_later t.succ i _ _ hmem'
        exact ⟨s.succ, by simp only [Fin.val_succ] at hs ⊢; omega, ha ▸ (Qwin i).a_mem_succ s⟩
      · intro hst
        obtain ⟨u, hu, hcu⟩ := hst
        set p := (Qwin i).b t
        let U := Finset.univ.filter fun v : Fin (2 * R + 1) => t.succ.val < v.val ∧ p ∈ c v i
        have hU : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hcu⟩⟩
        let u₀ := U.min' hU
        have hu₀_m := Finset.mem_filter.mp (Finset.min'_mem U hU)
        have hu₀_gt : t.succ.val < u₀.val := hu₀_m.2.1
        have hu₀_lt : u₀.val < 2 * R + 1 := u₀.isLt
        let s : Fin (2 * R) := ⟨u₀.val - 1, by omega⟩
        have hs_succ : s.succ = u₀ := Fin.ext (by simp [s]; omega)
        have hts : t.succ.val ≤ s.castSucc.val := by simp only [Fin.val_castSucc, s]; omega
        have hnot_mid : ∀ v : Fin (2 * R + 1), t.succ.val ≤ v.val → v.val ≤ s.castSucc.val → p ∉ c v i := by
          intro v hv1 hv2 hpv
          by_cases hveq : v.val = t.succ.val
          · exact (Qwin i).b_notMem_succ t ((Fin.ext hveq : v = t.succ) ▸ hpv)
          · have hle := Finset.min'_le U v
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hpv⟩)
            have : u₀.val ≤ v.val := hle
            simp only [Fin.val_castSucc, s] at hv2; omega
        have ha_s : (Qwin i).a s = p := by
          rcases ((Qwin i).mem_succ_iff s p).mp (hs_succ ▸ hu₀_m.2.2) with h | ⟨_, hp⟩
          · exact h.symm
          · exact absurd hp (hnot_mid s.castSucc hts le_rfl)
        have hsI : i ∈ (SI s).2 := (hI_eq s i).mpr ⟨t.castSucc, by
          simp only [Fin.val_castSucc, Fin.val_succ] at hu₀_gt ⊢; dsimp only [s]; omega,
          ha_s.symm ▸ (Qwin i).hb_mem t⟩
        have hpm_s : p ∈ (m s.castSucc i).image Prod.fst := by
          have hm := (hblk_cond s).2.2.2.2.2.2.1 i
          rw [ite_eq_left hsI] at hm
          exact Finset.mem_image.mpr ⟨(_, _), hm, ha_s⟩
        have hback : ∀ d : ℕ, d ≤ s.castSucc.val - t.succ.val →
            p ∈ (m ⟨s.castSucc.val - d, by omega⟩ i).image Prod.fst := by
          intro d
          induction d with
          | zero =>
            intro _
            have h0 : (⟨s.castSucc.val - 0, by omega⟩ : Fin (2 * R + 1)) = s.castSucc := Fin.ext (by simp)
            rw [h0]; exact hpm_s
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hs_lt : s.castSucc.val < 2 * R := s.isLt
            let r : Fin (2 * R) := ⟨s.castSucc.val - (d + 1), by omega⟩
            have hr_succ : r.succ = ⟨s.castSucc.val - d, by omega⟩ := Fin.ext (by
              simp only [Fin.val_succ, r]; omega)
            rw [← hr_succ] at hprev
            obtain ⟨⟨q, ℓ⟩, hq_mem, hq_eq⟩ := Finset.mem_image.mp hprev
            dsimp only at hq_eq; subst hq_eq
            have hmupd := congrFun (hblk_cond r).2.2.2.2.2.2.2 i
            rw [show m r.succ i = _ from hmupd] at hq_mem
            have hne_b : p ≠ (Qwin i).b r := fun h =>
              hnot_mid r.castSucc
                (by have hcs : s.castSucc.val = s.val := rfl; simp only [Fin.val_castSucc, r]; omega)
                (by have hcs : s.castSucc.val = s.val := rfl; simp only [Fin.val_castSucc, r]; omega)
                (h ▸ (Qwin i).hb_mem r)
            have hq_prev : (p, ℓ) ∈ m r.castSucc i := by
              by_cases hSr : i ∈ (SI r).1 <;> by_cases hIr : i ∈ (SI r).2 <;> simp [hSr, hIr] at hq_mem
              · exact (hq_mem.resolve_left fun h => hne_b h.1).2
              · exact hq_mem.resolve_left fun h => hne_b h.1
              · exact hq_mem.2
              · exact hq_mem
            have hrc : r.castSucc = ⟨s.castSucc.val - (d + 1), by omega⟩ := Fin.ext rfl
            rw [← hrc]
            exact Finset.mem_image.mpr ⟨(p, ℓ), hq_prev, rfl⟩
        have hpm_t : p ∈ (m t.succ i).image Prod.fst := by
          have h1 := hback (s.castSucc.val - t.succ.val) le_rfl
          have heq_idx : (⟨s.castSucc.val - (s.castSucc.val - t.succ.val), by omega⟩ : Fin (2 * R + 1)) = t.succ :=
            Fin.ext (Nat.sub_sub_self hts)
          rwa [heq_idx] at h1
        by_contra hnotS
        obtain ⟨⟨q, ℓ⟩, hq_mem, hq_eq⟩ := Finset.mem_image.mp hpm_t
        dsimp only at hq_eq; subst hq_eq
        have hmupd := congrFun (hblk_cond t).2.2.2.2.2.2.2 i
        rw [show m t.succ i = _ from hmupd, ite_eq_right hnotS, id_eq] at hq_mem
        have hpm_prev : p ∈ (m t.castSucc i).image Prod.fst := by
          by_cases hIt : i ∈ (SI t).2 <;> simp [hIt] at hq_mem
          · exact Finset.mem_image.mpr ⟨(p, ℓ), hq_mem.2, rfl⟩
          · exact Finset.mem_image.mpr ⟨(p, ℓ), hq_mem, rfl⟩
        exact Finset.disjoint_left.mp ((modelState_props (x_seq t.castSucc)).2.2.2.1 i)
          ((Qwin i).hb_mem t) hpm_prev
    have hline_cons : ∀ (i : Fin k) (p : ℕ) (t₁ t₂ : Fin (2 * R + 1)),
        p ∈ c t₁ i → p ∈ c t₂ i → lineCode p (w t₁) = lineCode p (w t₂) := by
      intro i p
      have hle_case : ∀ (d : ℕ) (t₁ t₂ : Fin (2 * R + 1)), t₁.val ≤ t₂.val → t₂.val - t₁.val ≤ d →
          p ∈ c t₁ i → p ∈ c t₂ i → lineCode p (w t₁) = lineCode p (w t₂) := by
        intro d
        induction d with
        | zero =>
          intro t₁ t₂ hle hd _ _
          rw [show t₁ = t₂ from Fin.ext (by omega)]
        | succ d ih =>
          intro t₁ t₂ hle hd hp1 hp2
          by_cases heq : t₁.val = t₂.val
          · rw [show t₁ = t₂ from Fin.ext heq]
          · have hlt : t₁.val < t₂.val := by omega
            let s : Fin (2 * R) := ⟨t₁.val, by omega⟩
            have hs_cast : s.castSucc = t₁ := Fin.ext rfl
            by_cases hpb : p = (Qwin i).b s
            · have hgt_succ : s.succ.val < t₂.val := by
                have hne_s : t₂.val ≠ s.succ.val := fun h =>
                  (Qwin i).b_notMem_succ s (hpb ▸ ((Fin.ext h : t₂ = s.succ) ▸ hp2))
                simp only [Fin.val_succ, s] at hne_s ⊢; omega
              have hSs : i ∈ (SI s).1 := (hS_eq s i).mpr ⟨t₂, hgt_succ, hpb ▸ hp2⟩
              have hmem_s : (p, lineCode p (w t₁)) ∈ m s.succ i := by
                have hmupd := congrFun (hblk_cond s).2.2.2.2.2.2.2 i
                rw [show m s.succ i = _ from hmupd, ite_eq_left hSs, hs_cast, hpb]
                exact Finset.mem_insert_self _ _
              let U := Finset.univ.filter fun v : Fin (2 * R + 1) => s.succ.val < v.val ∧ p ∈ c v i
              have hU : U.Nonempty := ⟨t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_succ, hp2⟩⟩
              let u₀ := U.min' hU
              have hu₀_m := Finset.mem_filter.mp (Finset.min'_mem U hU)
              have hu₀_gt : s.succ.val < u₀.val := hu₀_m.2.1
              have hu₀_lt : u₀.val < 2 * R + 1 := u₀.isLt
              have hu₀_le : u₀.val ≤ t₂.val :=
                Finset.min'_le U t₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt_succ, hp2⟩)
              let q : Fin (2 * R) := ⟨u₀.val - 1, by omega⟩
              have hq_succ : q.succ = u₀ := Fin.ext (by simp [q]; omega)
              have hq_not : p ∉ c q.castSucc i := fun hpq => by
                by_cases hqs : q.castSucc.val = s.succ.val
                · exact (Qwin i).b_notMem_succ s (hpb ▸ ((Fin.ext hqs : q.castSucc = s.succ) ▸ hpq))
                · have hle' := Finset.min'_le U q.castSucc
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      simp only [Fin.val_castSucc, q] at hqs ⊢; omega, hpq⟩)
                  have : u₀.val ≤ q.castSucc.val := hle'
                  simp only [Fin.val_castSucc, q] at this; omega
              have ha_q : (Qwin i).a q = p := by
                rcases ((Qwin i).mem_succ_iff q p).mp (hq_succ ▸ hu₀_m.2.2) with h | ⟨_, hp⟩
                · exact h.symm
                · exact absurd hp hq_not
              have hqI : i ∈ (SI q).2 :=
                (hI_eq q i).mpr ⟨t₁, by simp only [Fin.val_succ, s] at hu₀_gt; dsimp only [q]; omega, ha_q.symm ▸ hp1⟩
              have hq_mem_m := (hblk_cond q).2.2.2.2.2.2.1 i
              rw [ite_eq_left hqI] at hq_mem_m
              change ((Qwin i).a q, lineCode ((Qwin i).a q) (w q.succ)) ∈ m q.castSucc i at hq_mem_m
              rw [ha_q] at hq_mem_m
              have hmem_qc : (p, lineCode p (w t₁)) ∈ m q.castSucc i := by
                have hsq_le : s.succ.val ≤ q.castSucc.val := by simp only [Fin.val_castSucc, q]; omega
                have hqc_lt1 : q.castSucc.val < 2 * R + 1 := q.castSucc.isLt
                have hfwd : ∀ step : ℕ, ∀ hst : step ≤ q.castSucc.val - s.succ.val,
                    (p, lineCode p (w t₁)) ∈ m ⟨s.succ.val + step, by omega⟩ i := by
                  intro step
                  induction step with
                  | zero =>
                    intro _
                    have h0 : (⟨s.succ.val + 0, by omega⟩ : Fin (2 * R + 1)) = s.succ := Fin.ext (by simp)
                    rw [h0]; exact hmem_s
                  | succ step ihs =>
                    intro hstep
                    have hprev := ihs (by omega)
                    have hqc_lt : q.castSucc.val < 2 * R := q.isLt
                    let v : Fin (2 * R) := ⟨s.succ.val + step, by omega⟩
                    have hv_cast : v.castSucc = ⟨s.succ.val + step, by omega⟩ := Fin.ext rfl
                    have hv_succ : v.succ = ⟨s.succ.val + (step + 1), by omega⟩ := Fin.ext (by
                      simp only [Fin.val_succ, v]; omega)
                    rw [← hv_succ]
                    have hne_a : p ≠ (Qwin i).a v := fun h => by
                      have hmem_vs : p ∈ c v.succ i := h ▸ (Qwin i).a_mem_succ v
                      have hle' := Finset.min'_le U v.succ
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v], hmem_vs⟩)
                      have : u₀.val ≤ v.succ.val := hle'
                      simp only [Fin.val_succ, Fin.val_castSucc, q, v] at hstep this; omega
                    have hmupd := congrFun (hblk_cond v).2.2.2.2.2.2.2 i
                    rw [show m v.succ i = _ from hmupd]
                    have hne_pair : p = (Qwin i).a v → lineCode p (w t₁) ≠ lineCode ((Qwin i).a v) (w v.succ) :=
                      fun h _ => hne_a h
                    by_cases hSv : i ∈ (SI v).1 <;> by_cases hIv : i ∈ (SI v).2 <;> simp [hSv, hIv]
                    · right; exact ⟨hne_pair, hv_cast ▸ hprev⟩
                    · right; exact hv_cast ▸ hprev
                    · exact ⟨hne_pair, hv_cast ▸ hprev⟩
                    · exact hv_cast ▸ hprev
                have h1 := hfwd (q.castSucc.val - s.succ.val) le_rfl
                have heq_idx : (⟨s.succ.val + (q.castSucc.val - s.succ.val), by omega⟩ : Fin (2 * R + 1)) = q.castSucc :=
                  Fin.ext (Nat.add_sub_of_le hsq_le)
                rwa [heq_idx] at h1
              have hlc_eq : lineCode p (w t₁) = lineCode p (w q.succ) :=
                ((modelState_props (x_seq q.castSucc)).2.2.1 i).2.2 _ hmem_qc _ hq_mem_m rfl
              exact hlc_eq.trans (ih q.succ t₂ (hq_succ ▸ hu₀_le)
                (by simp only [Fin.val_succ, q, s] at hu₀_gt ⊢; omega)
                (hq_succ ▸ hu₀_m.2.2) hp2)
            · have hp_er : p ∈ (c s.castSucc i).erase ((Qwin i).b s) :=
                Finset.mem_erase.mpr ⟨hpb, hs_cast ▸ hp1⟩
              have hp_succ : p ∈ c s.succ i :=
                ((Qwin i).mem_succ_iff s p).mpr (Or.inr ⟨hpb, hs_cast ▸ hp1⟩)
              have hp_dvd_d : p ∣ tupleProd (fun j => (c s.castSucc j).erase (leftPrime (c s.castSucc j) (c s.succ j))) :=
                dvd_trans (Finset.dvd_prod_of_mem _ hp_er) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
              have hp_dvd_det : (p : ℤ) ∣ det2 (w t₁) (w s.succ) :=
                dvd_trans (Int.ofNat_dvd.mpr hp_dvd_d) (hs_cast ▸ (hblk_cond s).2.2.2.2.2.1)
              have hp_prime : p.Prime := hP_prime i p (((modelState_props (x_seq t₁)).2.1 i).1 hp1)
              have hlc_step : lineCode p (w t₁) = lineCode p (w s.succ) := by
                rw [lineCode_eq_iff_lineOfVec_eq hp_prime,
                  lineOfVec_eq_iff_dvd_det2 hp_prime (hW_prim _ (modelState_props (x_seq t₁)).1)
                    (hW_prim _ (modelState_props (x_seq s.succ)).1)]
                exact hp_dvd_det
              exact hlc_step.trans (ih s.succ t₂ (by simp [s]; omega) (by simp [s]; omega) hp_succ hp2)
      intro t₁ t₂ hp1 hp2
      rcases le_total t₁.val t₂.val with h | h
      · exact hle_case (t₂.val - t₁.val) t₁ t₂ h le_rfl hp1 hp2
      · exact (hle_case (t₁.val - t₂.val) t₂ t₁ h le_rfl hp2 hp1).symm
    refine ⟨⟨hend.1, hend.2.2.1, fun t => ?_, fun t => ?_, hline_cons⟩,
      hend.2.1, hend.2.2.2, fun t i => ⟨hS_eq t i, hI_eq t i⟩,
      fun t i => congrFun (hblk_cond t).2.2.2.2.2.2.2 i⟩
    · refine ⟨(modelState_props (x_seq t)).1, ?_, ?_⟩
      · unfold activeTuples; exact Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_powersetCard.mpr ((modelState_props (x_seq t)).2.1 i)
      · by_cases hlt : t.val < 2 * R
        · exact (hblk_cond ⟨t.val, hlt⟩).1
        · have hlast : t = Fin.last (2 * R) := Fin.ext (by simp [Fin.val_last]; omega)
          have hpred : (⟨2 * R - 1, by omega⟩ : Fin (2 * R)).succ = Fin.last (2 * R) :=
            Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast, ← hpred]; exact (hblk_cond ⟨2 * R - 1, by omega⟩).2.1
    · exact ⟨(hblk_cond t).2.2.1, (hblk_cond t).2.2.2.1, (hblk_cond t).2.2.2.2.1, (hblk_cond t).2.2.2.2.2.1⟩
  · rintro ⟨hval_walk, _, _, hSI_canon, _⟩
    intro u₁ u₂ heq
    apply (birthSlotEquiv J).symm.injective
    set b₁ := (birthSlotEquiv J).symm u₁
    set b₂ := (birthSlotEquiv J).symm u₂
    have heq' : (match b₁ with
          | Sum.inl ⟨i, r⟩ => (γ₀ i r : ℤ)
          | Sum.inr (t, i) =>
            if i ∈ (SI t).2 then -(1 + ((t.val * k + i.val : ℕ) : ℤ))
            else (enteredPrime (c t.castSucc i) (c t.succ i) : ℤ)) =
        (match b₂ with
          | Sum.inl ⟨i, r⟩ => (γ₀ i r : ℤ)
          | Sum.inr (t, i) =>
            if i ∈ (SI t).2 then -(1 + ((t.val * k + i.val : ℕ) : ℤ))
            else (enteredPrime (c t.castSucc i) (c t.succ i) : ℤ)) := heq
    have hpos_init : ∀ (i : Fin k) (r : Fin (J i + 1)), (0 : ℤ) < (γ₀ i r : ℤ) := fun i r => by
      exact_mod_cast (hP_prime i _ (((modelState_props (x_seq 0)).2.1 i).1 ((hγ₀_props i).1 r))).pos
    have hpos_a : ∀ (t : Fin (2 * R)) (i : Fin k), (0 : ℤ) < (enteredPrime (c t.castSucc i) (c t.succ i) : ℤ) := fun t i => by
      exact_mod_cast (hP_prime i _ (Finset.mem_sdiff.mp ((hblk_cond t).2.2.1 i).2.1).1).pos
    cases hb₁ : b₁ with
    | inl ir₁ =>
      rcases ir₁ with ⟨i₁, r₁⟩
      cases hb₂ : b₂ with
      | inl ir₂ =>
        rcases ir₂ with ⟨i₂, r₂⟩
        rw [hb₁, hb₂] at heq'; dsimp only at heq'
        have hnat : γ₀ i₁ r₁ = γ₀ i₂ r₂ := Int.ofNat.inj heq'
        have hi : i₁ = i₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj i₁ i₂ hne)
            (((modelState_props (x_seq 0)).2.1 i₁).1 ((hγ₀_props i₁).1 r₁))
            (hnat ▸ ((modelState_props (x_seq 0)).2.1 i₂).1 ((hγ₀_props i₂).1 r₂))
        subst hi
        rw [(hγ₀_props i₁).2.1 hnat]
      | inr ti₂ =>
        rcases ti₂ with ⟨t₂, i₂⟩
        rw [hb₁, hb₂] at heq'; dsimp only at heq'
        by_cases hI₂ : i₂ ∈ (SI t₂).2
        · rw [ite_eq_left hI₂] at heq'; linarith [hpos_init i₁ r₁]
        · rw [ite_eq_right hI₂] at heq'
          have hnat : γ₀ i₁ r₁ = (Qwin i₂).a t₂ := Int.ofNat.inj heq'
          have hi : i₁ = i₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hP_disj i₁ i₂ hne)
              (((modelState_props (x_seq 0)).2.1 i₁).1 ((hγ₀_props i₁).1 r₁))
              (hnat ▸ (Finset.mem_sdiff.mp ((hblk_cond t₂).2.2.1 i₂).2.1).1)
          subst hi
          have hnot_ret : ¬ (Qwin i₁).isReturn t₂ := fun h => hI₂ ((hSI_canon t₂ i₁).2.mpr h)
          exact absurd ⟨0, Nat.zero_le _, hnat ▸ (hγ₀_props i₁).1 r₁⟩ hnot_ret
    | inr ti₁ =>
      rcases ti₁ with ⟨t₁, i₁⟩
      cases hb₂ : b₂ with
      | inl ir₂ =>
        rcases ir₂ with ⟨i₂, r₂⟩
        rw [hb₁, hb₂] at heq'; dsimp only at heq'
        by_cases hI₁ : i₁ ∈ (SI t₁).2
        · rw [ite_eq_left hI₁] at heq'; linarith [hpos_init i₂ r₂]
        · rw [ite_eq_right hI₁] at heq'
          have hnat : (Qwin i₁).a t₁ = γ₀ i₂ r₂ := Int.ofNat.inj heq'
          have hi : i₁ = i₂ := by
            by_contra hne
            have h1 : (Qwin i₁).a t₁ ∈ P i₁ := (Finset.mem_sdiff.mp ((hblk_cond t₁).2.2.1 i₁).2.1).1
            have h2 : (Qwin i₁).a t₁ ∈ P i₂ :=
              hnat.symm ▸ ((modelState_props (x_seq 0)).2.1 i₂).1 ((hγ₀_props i₂).1 r₂)
            exact Finset.disjoint_left.mp (hP_disj i₁ i₂ hne) h1 h2
          subst hi
          have hnot_ret : ¬ (Qwin i₁).isReturn t₁ := fun h => hI₁ ((hSI_canon t₁ i₁).2.mpr h)
          exact absurd ⟨0, Nat.zero_le _, hnat.symm ▸ (hγ₀_props i₁).1 r₂⟩ hnot_ret
      | inr ti₂ =>
        rcases ti₂ with ⟨t₂, i₂⟩
        rw [hb₁, hb₂] at heq'; dsimp only at heq'
        by_cases hI₁ : i₁ ∈ (SI t₁).2 <;> by_cases hI₂ : i₂ ∈ (SI t₂).2
        · rw [ite_eq_left hI₁, ite_eq_left hI₂] at heq'
          have hnat : t₁.val * k + i₁.val = t₂.val * k + i₂.val := by omega
          have ht : t₁ = t₂ := Fin.ext (by
            have h1 := i₁.isLt; have h2 := i₂.isLt
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : (t₁.val + 1) * k ≤ t₂.val * k := Nat.mul_le_mul_right k (by omega)
              rw [add_mul, one_mul] at this; omega
            · have : (t₂.val + 1) * k ≤ t₁.val * k := Nat.mul_le_mul_right k (by omega)
              rw [add_mul, one_mul] at this; omega)
          subst ht
          have hi : i₁ = i₂ := Fin.ext (by omega)
          subst hi; rfl
        · rw [ite_eq_left hI₁, ite_eq_right hI₂] at heq'; linarith [hpos_a t₂ i₂]
        · rw [ite_eq_right hI₁, ite_eq_left hI₂] at heq'; linarith [hpos_a t₁ i₁]
        · rw [ite_eq_right hI₁, ite_eq_right hI₂] at heq'
          have hnat : (Qwin i₁).a t₁ = (Qwin i₂).a t₂ := Int.ofNat.inj heq'
          have hi : i₁ = i₂ := by
            by_contra hne
            have h1 : (Qwin i₁).a t₁ ∈ P i₁ := (Finset.mem_sdiff.mp ((hblk_cond t₁).2.2.1 i₁).2.1).1
            have h2 : (Qwin i₁).a t₁ ∈ P i₂ :=
              hnat.symm ▸ (Finset.mem_sdiff.mp ((hblk_cond t₂).2.2.1 i₂).2.1).1
            exact Finset.disjoint_left.mp (hP_disj i₁ i₂ hne) h1 h2
          subst hi
          have h1 : ¬ (Qwin i₁).isReturn t₁ := fun h => hI₁ ((hSI_canon t₁ i₁).2.mpr h)
          have h2 : ¬ (Qwin i₁).isReturn t₂ := fun h => hI₂ ((hSI_canon t₂ i₁).2.mpr h)
          have ht : t₁ = t₂ := (Qwin i₁).freshBirth_bijection.1
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) hnat
          subst ht; rfl

/-- Canonical lift of a valid closed relative walk `(w, c)` to `(x_can, SI_can)` with exact weight matching. -/
private lemma canonical_walk_lift_exists {k R : ℕ}
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {w : Fin (2 * R + 1) → Vec2} {c : Fin (2 * R + 1) → Fin k → Finset ℕ}
    (hval : isValidClosedRelWalk P J W_set V_i lam Y D rTilde w c) :
    let M₀_mem : ℕ := 2 * k * R + 1
    ∃ p : (Fin (2 * R + 1) → ModelState P J M₀_mem W_set) ×
          (Fin (2 * R) → Finset (Fin k) × Finset (Fin k)),
      (∀ t, (p.1 t).val.1 = w t ∧ (p.1 t).val.2.1 = c t) ∧
      isCanonModelTraj V_i lam Y D rTilde p.1 p.2 ∧
      closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ w c *
          ((∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ) =
        modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ p.1 p.2 := by
  intro M₀_mem
  let Qwin : Fin k → OpenWinPath (2 * R) := fun i =>
    { c := fun t => c t i
      a := fun t => enteredPrime (c t.castSucc i) (c t.succ i)
      b := fun t => leftPrime (c t.castSucc i) (c t.succ i)
      hb_mem := fun t => ((hval.2.2.2.1 t).1 i).1
      ha_notMem := fun t => (Finset.mem_sdiff.mp ((hval.2.2.2.1 t).1 i).2.1).2
      hstep := fun t => ((hval.2.2.2.1 t).1 i).2.2 }
  let lineOf : Fin k → ℕ → Option ℕ := fun i q =>
    if h : ∃ t : Fin (2 * R + 1), q ∈ c t i then lineCode q (w h.choose) else none
  have hlineOf_eq : ∀ (i : Fin k) (t : Fin (2 * R + 1)) (q : ℕ), q ∈ c t i →
      lineOf i q = lineCode q (w t) := fun i t q hq => by
    dsimp only [lineOf]
    have hex : ∃ u : Fin (2 * R + 1), q ∈ c u i := ⟨t, hq⟩
    rw [dite_eq_left hex]
    exact hval.2.2.2.2 i q hex.choose t hex.choose_spec hq
  let m_can : Fin (2 * R + 1) → Fin k → Finset (ℕ × Option ℕ) := fun t i =>
    ((Qwin i).memSet t).image fun q => (q, lineOf i q)
  let SI_can : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
    (Finset.univ.filter fun i => (Qwin i).isStore t,
     Finset.univ.filter fun i => (Qwin i).isReturn t)
  have hlineCode_in : ∀ (i : Fin k) (t : Fin (2 * R + 1)) (q : ℕ), q ∈ c t i →
      (q, lineCode q (w t)) ∈ lineCodeSet (P i) := by
    intro i t q hq
    have hc_sub := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hval.2.2.1 t).2.1 i)
    have hqP : q ∈ P i := hc_sub.1 hq
    have hq_pr : q.Prime := hP_prime i q hqP
    unfold lineCodeSet
    refine Finset.mem_biUnion.mpr ⟨q, hqP, Finset.mem_image.mpr ⟨lineCode q (w t), ?_, rfl⟩⟩
    unfold lineCode
    cases h : lineOfVec q (w t) with
    | none => exact Finset.mem_insert_self _ _
    | some v =>
      have : NeZero q := ⟨hq_pr.ne_zero⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v.val, Finset.mem_range.mpr (ZMod.val_lt v), rfl⟩)
  have hx_mem : ∀ t : Fin (2 * R + 1), (w t, c t, m_can t) ∈ modelStateFinset P J M₀_mem W_set := by
    intro t
    unfold modelStateFinset validMemWindow
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hval.2.2.1 t).1,
      Finset.mem_product.mpr ⟨(hval.2.2.1 t).2.1, Fintype.mem_piFinset.mpr fun i => ?_⟩⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun z hz => ?_, ?_, ?_⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨u, hu⟩ := ((Qwin i).mem_visited_iff q).mp (Finset.mem_filter.mp hq).1
        rw [hlineOf_eq i u q hu]; exact hlineCode_in i u q hu
      · have hminR : min t.val (2 * R - t.val) ≤ R := by
          rcases le_total t.val R with h | h
          · exact (Nat.min_le_left _ _).trans h
          · exact (Nat.min_le_right _ _).trans (by omega)
        have hRk : R ≤ 2 * k * R + 1 := by
          have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i)
          nlinarith
        calc (m_can t i).card ≤ ((Qwin i).memSet t).card := Finset.card_image_le
          _ ≤ min t.val (2 * R - t.val) := (Qwin i).memSet_card_le t
          _ ≤ M₀_mem := le_trans hminR hRk
      · intro x hx y hy hxy
        obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hy
        dsimp only at hxy ⊢; rw [hxy]
    · intro i
      have himg : (m_can t i).image Prod.fst = (Qwin i).memSet t := by
        dsimp only [m_can]; rw [Finset.image_image]; exact Finset.image_id
      rw [himg]; exact (Qwin i).memSet_disjoint t
    · calc ∑ i : Fin k, (m_can t i).card
          ≤ ∑ i : Fin k, ((Qwin i).memSet t).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _i : Fin k, R := Finset.sum_le_sum fun i _ => by
            have h1 := (Qwin i).memSet_card_le t
            rcases le_total t.val R with h | h
            · exact h1.trans ((Nat.min_le_left _ _).trans h)
            · exact h1.trans ((Nat.min_le_right _ _).trans (by omega))
        _ = k * R := by simp [Finset.sum_const]
        _ ≤ M₀_mem := by dsimp only [M₀_mem]; nlinarith
  let x_can : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t => ⟨(w t, c t, m_can t), hx_mem t⟩
  have hm0 : m_can 0 = fun _ => ∅ := funext fun i => by simp [m_can, (Qwin i).memSet_zero]
  have hmL : m_can (Fin.last (2 * R)) = fun _ => ∅ := funext fun i => by simp [m_can, (Qwin i).memSet_last]
  have hm_upd : ∀ (t : Fin (2 * R)) (i : Fin k),
      m_can t.succ i =
        (if i ∈ (SI_can t).1 then insert ((Qwin i).b t, lineCode ((Qwin i).b t) (w t.castSucc)) else id)
        (if i ∈ (SI_can t).2 then (m_can t.castSucc i).erase ((Qwin i).a t, lineCode ((Qwin i).a t) (w t.succ))
         else m_can t.castSucc i) := by
    intro t i
    have hS_iff : i ∈ (SI_can t).1 ↔ (Qwin i).isStore t := by simp [SI_can]
    have hI_iff : i ∈ (SI_can t).2 ↔ (Qwin i).isReturn t := by simp [SI_can]
    have hlb : lineOf i ((Qwin i).b t) = lineCode ((Qwin i).b t) (w t.castSucc) :=
      hlineOf_eq i t.castSucc _ ((Qwin i).hb_mem t)
    have hla : lineOf i ((Qwin i).a t) = lineCode ((Qwin i).a t) (w t.succ) :=
      hlineOf_eq i t.succ _ ((Qwin i).a_mem_succ t)
    have hinj_pair : Function.Injective (fun q => (q, lineOf i q)) := fun _ _ h => congrArg Prod.fst h
    dsimp only [m_can]
    rw [(Qwin i).memSet_succ t]
    simp only [hS_iff, hI_iff]
    by_cases hS : (Qwin i).isStore t <;> by_cases hI : (Qwin i).isReturn t <;>
      simp [hS, hI, Finset.image_insert, Finset.image_erase hinj_pair, hlb, hla]
  have hI_mem : ∀ (t : Fin (2 * R)) (i : Fin k),
      if i ∈ (SI_can t).2 then ((Qwin i).a t, lineCode ((Qwin i).a t) (w t.succ)) ∈ m_can t.castSucc i
      else (Qwin i).a t ∉ (m_can t.castSucc i).image Prod.fst := by
    intro t i
    have hI_iff : i ∈ (SI_can t).2 ↔ (Qwin i).isReturn t := by simp [SI_can]
    have himg : (m_can t.castSucc i).image Prod.fst = (Qwin i).memSet t.castSucc := by
      dsimp only [m_can]; rw [Finset.image_image]; exact Finset.image_id
    by_cases hI : i ∈ (SI_can t).2
    · rw [ite_eq_left hI]
      have hm := ((Qwin i).isReturn_iff_mem_memSet t).mp (hI_iff.mp hI)
      rw [← hlineOf_eq i t.succ _ ((Qwin i).a_mem_succ t)]
      exact Finset.mem_image.mpr ⟨(Qwin i).a t, hm, rfl⟩
    · rw [ite_eq_right hI, himg]
      exact fun hm => hI (hI_iff.mpr (((Qwin i).isReturn_iff_mem_memSet t).mpr hm))
  have hwt : closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ w c *
        ((∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ) =
      modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_can SI_can := by
    unfold modelTrajWeight
    rw [ite_eq_left ⟨hval.1, hm0, hval.2.1, hmL⟩]
    have hblk_val : ∀ t : Fin (2 * R),
        modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
          (SI_can t).1 (SI_can t).2 (x_can t.castSucc) (x_can t.succ) =
        ((1 / (shimProd J : ℝ) * (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
          (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t)) *
          (η_Y (∏ i, (Qwin i).a t) * η_Y (∏ i, (Qwin i).b t)) : ℝ) : ℂ) *
          H_min L_val A₀ Y ψ₁
            (det2 (w t.castSucc) (w t.succ) /
              (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
            ((∏ i, (Qwin i).a t : ℕ) : ℤ) ((∏ i, (Qwin i).b t : ℕ) : ℤ) := by
      intro t
      rw [modelKernelBlock_eq_single]
      have hcond :
          isGoodPhase P V_i lam Y (c t.castSucc) (rhoRatio (w t.castSucc) (bezoutComp (w t.castSucc)) rTilde) ∧
          isGoodPhase P V_i lam Y (c t.succ) (rhoRatio (w t.succ) (bezoutComp (w t.succ)) rTilde) ∧
          isActiveStep P (c t.castSucc) (c t.succ) ∧
          D ≤ (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ) ∧
          (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ) < 2 * D ∧
          (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ) ∣
            det2 (w t.castSucc) (w t.succ) ∧
          (∀ i : Fin k, if i ∈ (SI_can t).2 then ((Qwin i).a t, lineCode ((Qwin i).a t) (w t.succ)) ∈ m_can t.castSucc i
                        else (Qwin i).a t ∉ (m_can t.castSucc i).image Prod.fst) ∧
          (m_can t.succ = fun i =>
            (if i ∈ (SI_can t).1 then insert ((Qwin i).b t, lineCode ((Qwin i).b t) (w t.castSucc)) else id)
            (if i ∈ (SI_can t).2 then (m_can t.castSucc i).erase ((Qwin i).a t, lineCode ((Qwin i).a t) (w t.succ))
             else m_can t.castSucc i)) :=
        ⟨(hval.2.2.1 t.castSucc).2.2, (hval.2.2.1 t.succ).2.2, (hval.2.2.2.1 t).1,
          (hval.2.2.2.1 t).2.1, (hval.2.2.2.1 t).2.2.1, (hval.2.2.2.1 t).2.2.2,
          hI_mem t, funext (hm_upd t)⟩
      rw [ite_eq_left hcond]
      have htw1 : (∏ i : Fin k, if i ∈ (SI_can t).2 then (1 : ℂ) else (1 : ℂ)) = 1 := by simp
      rw [htw1, mul_one]; push_cast; ring
    simp_rw [hblk_val]
    have hreal_id :
        kappaJHetero J V_i *
            (∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1)) *
            ((1 / (∏ i : Fin k, V_i i)) ^ (2 * R)) =
          modelMeasure V_i (x_can 0) *
            ∏ t : Fin (2 * R), ∏ i : Fin k,
              windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t) := by
      have hmu0 : modelMeasure V_i (x_can 0) =
          (∏ i : Fin k, ((J i + 1).factorial : ℝ)) *
            ∏ i : Fin k, ∏ q ∈ c 0 i, primeWeight (V_i i) q := by
        unfold modelMeasure windowStateWeight
        simp only [x_can, hm0, Finset.image_empty, Finset.prod_empty, mul_one]
        rw [Finset.prod_mul_distrib]
      have hvis_eq : ∀ i, pathVisitedPrimes c i = (Qwin i).visited := fun i => by
        ext q; simp only [pathVisitedPrimes, Finset.mem_biUnion, Finset.mem_univ, true_and,
          (Qwin i).mem_visited_iff]; rfl
      have hc0_card : ∀ i, (c 0 i).card = J i + 1 := fun i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp (hval.2.2.1 0).2.1 i)).2
      rw [hmu0, Finset.prod_comm, mul_assoc (∏ i : Fin k, ((J i + 1).factorial : ℝ)),
        ← Finset.prod_mul_distrib]
      have hper_i : ∀ i : Fin k,
          (∏ q ∈ c 0 i, primeWeight (V_i i) q) *
              (∏ t : Fin (2 * R), windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t)) =
            (1 / (V_i i) ^ (J i + 1)) * (1 / V_i i) ^ (2 * R) *
              ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1) := by
        intro i
        have hrew : (∏ t : Fin (2 * R), windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t)) =
            ∏ t : Fin (2 * R), if (Qwin i).isReturn t then (V_i i)⁻¹ else primeWeight (V_i i) ((Qwin i).a t) :=
          Finset.prod_congr rfl fun t _ => by unfold windowStepWeight; simp [SI_can]
        rw [hrew, (Qwin i).window_weight_identity (hV_pos i).ne', hc0_card i, ← hvis_eq i]
      rw [Finset.prod_congr rfl fun i _ => hper_i i, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      unfold kappaJHetero
      rw [Finset.prod_div_distrib]
      have h1 : (∏ i : Fin k, (1 : ℝ) / (V_i i) ^ (J i + 1)) = 1 / ∏ i : Fin k, (V_i i) ^ (J i + 1) := by
        simp [one_div, Finset.prod_inv_distrib]
      have h2 : (∏ i : Fin k, ((1 : ℝ) / V_i i) ^ (2 * R)) = ((1 : ℝ) / ∏ i : Fin k, V_i i) ^ (2 * R) := by
        simp [one_div, inv_pow, Finset.prod_inv_distrib, Finset.prod_pow]
      rw [h1, h2]; ring
    unfold closedRelPathWeight
    dsimp only
    set rest : Fin (2 * R) → ℂ := fun t =>
      ((1 / (shimProd J : ℝ) *
        (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
        (η_Y (∏ i, (Qwin i).a t) * η_Y (∏ i, (Qwin i).b t)) : ℝ) : ℂ) *
        H_min L_val A₀ Y ψ₁
          (det2 (w t.castSucc) (w t.succ) /
            (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
          ((∏ i, (Qwin i).a t : ℕ) : ℤ) ((∏ i, (Qwin i).b t : ℕ) : ℤ)
    have hLHS : (∏ t : Fin (2 * R),
          ((1 / (shimProd J : ℝ) * (1 / ∏ i, V_i i) *
            (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
            (η_Y (∏ i, enteredPrime (c t.castSucc i) (c t.succ i)) *
             η_Y (∏ i, leftPrime (c t.castSucc i) (c t.succ i))) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁
              (det2 (w t.castSucc) (w t.succ) /
                (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
              ((∏ i, enteredPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)
              ((∏ i, leftPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)) =
        (((1 / ∏ i : Fin k, V_i i) ^ (2 * R) : ℝ) : ℂ) * ∏ t : Fin (2 * R), rest t := by
      have hrew : ∀ t : Fin (2 * R),
          ((1 / (shimProd J : ℝ) * (1 / ∏ i, V_i i) *
            (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
            (η_Y (∏ i, enteredPrime (c t.castSucc i) (c t.succ i)) *
             η_Y (∏ i, leftPrime (c t.castSucc i) (c t.succ i))) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁
              (det2 (w t.castSucc) (w t.succ) /
                (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
              ((∏ i, enteredPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ)
              ((∏ i, leftPrime (c t.castSucc i) (c t.succ i) : ℕ) : ℤ) =
          ((1 / ∏ i : Fin k, V_i i : ℝ) : ℂ) * rest t := fun t => by
        dsimp only [rest, Qwin]; push_cast; ring
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    have hRHS : (∏ t : Fin (2 * R),
          ((1 / (shimProd J : ℝ) *
            (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
            (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t)) *
            (η_Y (∏ i, (Qwin i).a t) * η_Y (∏ i, (Qwin i).b t)) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁
              (det2 (w t.castSucc) (w t.succ) /
                (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
              ((∏ i, (Qwin i).a t : ℕ) : ℤ) ((∏ i, (Qwin i).b t : ℕ) : ℤ)) =
        ((∏ t : Fin (2 * R), ∏ i : Fin k,
          windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t) : ℝ) : ℂ) *
          ∏ t : Fin (2 * R), rest t := by
      have hrew : ∀ t : Fin (2 * R),
          ((1 / (shimProd J : ℝ) *
            (D / (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℝ)) *
            (∏ i : Fin k, windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t)) *
            (η_Y (∏ i, (Qwin i).a t) * η_Y (∏ i, (Qwin i).b t)) : ℝ) : ℂ) *
            H_min L_val A₀ Y ψ₁
              (det2 (w t.castSucc) (w t.succ) /
                (tupleProd (fun i => (c t.castSucc i).erase (leftPrime (c t.castSucc i) (c t.succ i))) : ℤ))
              ((∏ i, (Qwin i).a t : ℕ) : ℤ) ((∏ i, (Qwin i).b t : ℕ) : ℤ) =
          ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t) : ℝ) : ℂ) *
            rest t := fun t => by
        dsimp only [rest]; push_cast; ring
      simp_rw [hrew, Finset.prod_mul_distrib]; push_cast; rfl
    rw [hLHS, hRHS]
    have hreal_C :
        ((kappaJHetero J V_i : ℝ) : ℂ) *
          (((1 / ∏ i : Fin k, V_i i) ^ (2 * R) : ℝ) : ℂ) *
          ((∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ) =
        ((modelMeasure V_i (x_can 0) : ℝ) : ℂ) *
          ((∏ t : Fin (2 * R), ∏ i : Fin k,
            windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t) : ℝ) : ℂ) := by
      exact_mod_cast (by linarith [hreal_id] :
        kappaJHetero J V_i * ((1 / ∏ i : Fin k, V_i i) ^ (2 * R)) *
          (∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1)) = _)
    calc ((kappaJHetero J V_i : ℝ) : ℂ) *
            ((((1 / ∏ i : Fin k, V_i i) ^ (2 * R) : ℝ) : ℂ) * ∏ t : Fin (2 * R), rest t) *
            ((∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ)
        = (((kappaJHetero J V_i : ℝ) : ℂ) * (((1 / ∏ i : Fin k, V_i i) ^ (2 * R) : ℝ) : ℂ) *
            ((∏ i : Fin k, ∏ q ∈ pathVisitedPrimes c i, (1 : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ)) *
            ∏ t : Fin (2 * R), rest t := by ring
      _ = (((modelMeasure V_i (x_can 0) : ℝ) : ℂ) *
            ((∏ t : Fin (2 * R), ∏ i : Fin k,
              windowStepWeight (V_i i) (i ∈ (SI_can t).1) (i ∈ (SI_can t).2) ((Qwin i).a t) : ℝ) : ℂ)) *
            ∏ t : Fin (2 * R), rest t := by rw [hreal_C]
      _ = _ := by ring
  exact ⟨(x_can, SI_can), fun _ => ⟨rfl, rfl⟩,
    ⟨hval, hm0, hmL, fun t i => by
      dsimp only [SI_can, x_can]
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [Qwin, OpenWinPath.isStore, OpenWinPath.isReturn], hm_upd⟩, hwt⟩

/-- **Exact Birth-Distinct Lifetime Identity**:
for `M₀_mem = 2 * k * R + 1` (never triggers) and `1 ≤ R`, `contModelMoment` equals the
birth-distinct sum over all `ModelState` trajectories `(x_seq, SI)` and initial orderings `γ₀`! -/
theorem contModelMoment_eq_birthDistinct_trace {k R : ℕ} (hR : 1 ≤ R)
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w) :
    let M₀_mem : ℕ := 2 * k * R + 1
    contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ =
      ∑ x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set,
        ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
          (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
            ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
              if Function.Injective (birthSlotVal γ₀ x_seq SI) then
                modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI
              else 0 := by
  intro M₀_mem
  have hfac_ne : ((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ => Nat.factorial_pos (J i + 1)).ne'
  have hRHS_simp :
      (∑ x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set,
        ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
          (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
            ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
              if Function.Injective (birthSlotVal γ₀ x_seq SI) then
                modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI
              else 0) =
      ∑ x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set,
        ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
          if isCanonModelTraj V_i lam Y D rTilde x_seq SI then
            modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI
          else 0 := by
    refine Finset.sum_congr rfl fun x_seq _ => Finset.sum_congr rfl fun SI _ => ?_
    by_cases hnz : modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI = 0
    · rw [hnz]; simp
    · have hsum : (∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
            if Function.Injective (birthSlotVal γ₀ x_seq SI) then
              modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI
            else 0) =
          ((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ) *
            (if isCanonModelTraj V_i lam Y D rTilde x_seq SI then
              modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI
            else 0) := by
        rw [Finset.sum_congr rfl fun γ₀ hγ₀ => if_congr
              (birthSlotVal_injective_iff_isCanonModelTraj hR hP_prime hP_disj hW_prim x_seq SI hnz γ₀ hγ₀) rfl rfl,
          Finset.sum_const, nsmul_eq_mul,
          card_orderedTupleFinset J (fun i => ((modelState_props (x_seq 0)).2.1 i).2)]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  rw [hRHS_simp]
  unfold contModelMoment
  rw [← Finset.sum_product', ← Finset.sum_product']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have huniq_canon : ∀ {p₁ p₂ : (Fin (2 * R + 1) → ModelState P J M₀_mem W_set) ×
        (Fin (2 * R) → Finset (Fin k) × Finset (Fin k))},
      isCanonModelTraj V_i lam Y D rTilde p₁.1 p₁.2 → isCanonModelTraj V_i lam Y D rTilde p₂.1 p₂.2 →
      (∀ t, (p₁.1 t).val.1 = (p₂.1 t).val.1 ∧ (p₁.1 t).val.2.1 = (p₂.1 t).val.2.1) →
      p₁ = p₂ := by
    rintro ⟨x₁, SI₁⟩ ⟨x₂, SI₂⟩ h1 h2 hwc
    dsimp only at h1 h2 hwc
    have hSI : SI₁ = SI₂ := funext fun t => Prod.ext
      (Finset.ext fun i => by
        rw [(h1.2.2.2.1 t i).1, (h2.2.2.2.1 t i).1]
        simp_rw [(hwc _).2])
      (Finset.ext fun i => by
        rw [(h1.2.2.2.1 t i).2, (h2.2.2.2.1 t i).2]
        simp_rw [(hwc _).2])
    have hx : x₁ = x₂ := funext fun t => by
      induction t using Fin.induction with
      | zero =>
        exact Subtype.ext (Prod.ext (hwc 0).1 (Prod.ext (hwc 0).2 (h1.2.1.trans h2.2.1.symm)))
      | succ t ih =>
        have hm_eq : (x₁ t.succ).val.2.2 = (x₂ t.succ).val.2.2 := funext fun i => by
          rw [h1.2.2.2.2 t i, h2.2.2.2.2 t i, hSI, ih]
          dsimp only
          rw [(hwc t.castSucc).1, (hwc t.castSucc).2, (hwc t.succ).1, (hwc t.succ).2]
        exact Subtype.ext (Prod.ext (hwc t.succ).1 (Prod.ext (hwc t.succ).2 hm_eq))
    exact Prod.ext hx hSI
  let lift : ∀ (wc : (Fin (2 * R + 1) → Vec2) × (Fin (2 * R + 1) → Fin k → Finset ℕ)),
      wc ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_set) ×ˢ
        Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J)).filter
        (fun wc => isValidClosedRelWalk P J W_set V_i lam Y D rTilde wc.1 wc.2) →
      ∃ p : (Fin (2 * R + 1) → ModelState P J M₀_mem W_set) ×
          (Fin (2 * R) → Finset (Fin k) × Finset (Fin k)),
        (∀ t, (p.1 t).val.1 = wc.1 t ∧ (p.1 t).val.2.1 = wc.2 t) ∧
        isCanonModelTraj V_i lam Y D rTilde p.1 p.2 ∧
        closedRelPathWeight J V_i L_val A₀ Y D η_Y ψ₁ wc.1 wc.2 *
            ((∏ i : Fin k, ∏ q ∈ pathVisitedPrimes wc.2 i, (1 : ℝ) / ((q : ℝ) + 1) : ℝ) : ℂ) =
          modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ p.1 p.2 :=
    fun _ hwc => canonical_walk_lift_exists (L_val := L_val) (A₀ := A₀) (η_Y := η_Y) (ψ₁ := ψ₁)
      hV_pos hP_prime (Finset.mem_filter.mp hwc).2
  refine Finset.sum_bij'
    (fun wc hwc => (lift wc hwc).choose)
    (fun p _ => (fun t => (p.1 t).val.1, fun t => (p.1 t).val.2.1))
    (fun wc hwc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lift wc hwc).choose_spec.2.1⟩)
    (fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun t =>
        (hp'.1.2.2.1 t).1, Fintype.mem_piFinset.mpr fun t => (hp'.1.2.2.1 t).2.1⟩, hp'.1⟩)
    (fun wc hwc => by
      have hspec := (lift wc hwc).choose_spec.1
      exact Prod.ext (funext fun t => (hspec t).1) (funext fun t => (hspec t).2))
    (fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).2
      have hmem : (fun t => (p.1 t).val.1, fun t => (p.1 t).val.2.1) ∈
          (Fintype.piFinset (fun _ : Fin (2 * R + 1) => W_set) ×ˢ
            Fintype.piFinset (fun _ : Fin (2 * R + 1) => activeTuples P J)).filter
            (fun wc => isValidClosedRelWalk P J W_set V_i lam Y D rTilde wc.1 wc.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun t =>
          (hp'.1.2.2.1 t).1, Fintype.mem_piFinset.mpr fun t => (hp'.1.2.2.1 t).2.1⟩, hp'.1⟩
      have hspec := (lift _ hmem).choose_spec
      exact huniq_canon hspec.2.1 hp' hspec.1)
    (fun wc hwc => (lift wc hwc).choose_spec.2.2)

/-! ### 3B.4 Low-Rank Decoupling Bound (`l < l₀`) -/

/-- Individual permutation term `F_ℂ(σ)` in the birth-distinct Möbius expansion of `contModelMoment`. -/
noncomputable def mobiusTermC {k R : ℕ} (P : Fin k → Finset ℕ) (J : Fin k → ℕ)
    (M₀_mem : ℕ) (W_set : Finset Vec2)
    (V_i lam : Fin k → ℝ) (L_val A₀ Y D rTilde : ℝ) (η_Y : ℕ → ℝ) (ψ₁ : ℝ → ℝ)
    (σ : Equiv.Perm (Fin (totalBirthSlots k R J))) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set,
      ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
        (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
          ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
            if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then
              modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI
            else 0

/-- Exact permutation Möbius expansion `contModelMoment = ∑ σ, mobiusTermC σ`. -/
lemma contModelMoment_eq_sum_mobiusTermC {k R : ℕ} (hR : 1 ≤ R)
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w) :
    let M₀_mem : ℕ := 2 * k * R + 1
    contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ =
      ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
        mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ := by
  intro M₀_mem
  rw [contModelMoment_eq_birthDistinct_trace hR hV_pos hP_prime hP_disj hW_prim]
  have hmob : ∀ (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
      (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k))
      (γ₀ : ∀ i : Fin k, Fin (J i + 1) → ℕ),
      (if Function.Injective (birthSlotVal γ₀ x_seq SI) then
          modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI else 0) =
      ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then
            modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI else 0) := by
    intro x_seq SI γ₀
    have hR_eq := perm_mobius_injective (birthSlotVal γ₀ x_seq SI)
    have hC_eq : (if Function.Injective (birthSlotVal γ₀ x_seq SI) then (1 : ℂ) else 0) =
        ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then (1 : ℂ) else 0) := by
      have := congrArg (Complex.ofReal) hR_eq
      push_cast at this
      simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using this
    have hmul := congrArg (· * modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI) hC_eq
    rw [Finset.sum_mul] at hmul
    convert hmul using 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
  simp_rw [hmob]
  unfold mobiusTermC
  simp_rw [Finset.mul_sum]
  have hstep1 : ∀ (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
      (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k)),
      ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
        ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
          (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then
                modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI else 0)) =
      ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
        ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
              (if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then
                modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI else 0)) := fun x_seq SI => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun γ₀ _ => by ring
  simp_rw [hstep1]
  have hstep2 : ∀ x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set,
      ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
        ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
          ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
                (if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then
                  modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI else 0)) =
      ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
        ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
          ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
                (if ∀ u, birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u then
                  modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI else 0)) := fun _ => Finset.sum_comm
  simp_rw [hstep2]
  exact Finset.sum_comm

/-- Empty-memory basepoint indicator `φ_end` has `weightedNormSq (modelMeasure V_i) ≤ 1`. -/
private lemma basepoint_vec_weightedNormSq_le_one {k : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ}
    {M₀_mem : ℕ} {W_set : Finset Vec2} {V_i : Fin k → ℝ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    {φ : ModelState P J M₀_mem W_set → ℂ}
    (hφ : ∀ x, ‖φ x‖ ≤ if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then 1 else 0) :
    weightedNormSq (modelMeasure V_i) φ ≤ 1 := by
  unfold weightedNormSq
  let S₀ : Finset (ModelState P J M₀_mem W_set) :=
    Finset.univ.filter fun x => x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅)
  have hle1 : ∑ x : ModelState P J M₀_mem W_set, modelMeasure V_i x * ‖φ x‖ ^ 2 ≤
      ∑ x ∈ S₀, modelMeasure V_i x := by
    calc ∑ x : ModelState P J M₀_mem W_set, modelMeasure V_i x * ‖φ x‖ ^ 2
        ≤ ∑ x : ModelState P J M₀_mem W_set,
            modelMeasure V_i x * (if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then (1 : ℝ) else 0) ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hφ x) 2) (modelMeasure_pos hV_pos x).le
      _ = ∑ x ∈ S₀, modelMeasure V_i x := by
          have hrew : ∑ x : ModelState P J M₀_mem W_set,
              modelMeasure V_i x * (if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then (1 : ℝ) else 0) ^ 2 =
              ∑ x : ModelState P J M₀_mem W_set,
                if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then modelMeasure V_i x else 0 :=
            Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          rw [hrew, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun x : ModelState P J M₀_mem W_set => x.val.2.1) (S₀ : Set _) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
    exact Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) (Prod.ext heq (h1.2.trans h2.2.symm)))
  have hsub : S₀.image (fun x : ModelState P J M₀_mem W_set => x.val.2.1) ⊆ activeTuples P J := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_powersetCard.mpr ((modelState_props x).2.1 i)
  have hS₀_eq : ∑ x ∈ S₀, modelMeasure V_i x =
      ∑ c ∈ S₀.image (fun x : ModelState P J M₀_mem W_set => x.val.2.1),
        ∏ i : Fin k, ((J i + 1).factorial : ℝ) * ∏ p ∈ c i, primeWeight (V_i i) p := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold modelMeasure windowStateWeight
    have hm := (Finset.mem_filter.mp hx).2.2
    refine Finset.prod_congr rfl fun i _ => by simp [hm]
  have hact_le : ∑ c ∈ activeTuples P J,
      ∏ i : Fin k, ((J i + 1).factorial : ℝ) * ∏ p ∈ c i, primeWeight (V_i i) p ≤ 1 := by
    unfold activeTuples
    rw [(Finset.prod_univ_sum (t := fun i : Fin k => (P i).powersetCard (J i + 1))
      (f := fun i s => ((J i + 1).factorial : ℝ) * ∏ p ∈ s, primeWeight (V_i i) p)).symm]
    refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun s _ =>
      mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p _ => primeWeight_nonneg' (hV_pos i).le p))
      fun i _ => ?_
    rw [← Finset.mul_sum]
    have h1 := factorial_mul_sum_powersetCard_le_pow (P i) (primeWeight (V_i i))
      (fun p _ => primeWeight_nonneg' (hV_pos i).le p) (J i + 1)
    have hsum1 : ∑ p ∈ P i, primeWeight (V_i i) p ≤ 1 := by
      rw [hVi_eq i]
      exact sum_primeWeight_le_one (fun p hp => (hP_prime i p hp).one_le) (hVi_eq i ▸ hV_pos i)
    exact h1.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => primeWeight_nonneg' (hV_pos i).le p)
      hsum1 (J i + 1)).trans_eq (one_pow _))
  calc weightedNormSq (modelMeasure V_i) φ
      ≤ ∑ x ∈ S₀, modelMeasure V_i x := hle1
    _ = ∑ c ∈ S₀.image (fun x : ModelState P J M₀_mem W_set => x.val.2.1),
          ∏ i : Fin k, ((J i + 1).factorial : ℝ) * ∏ p ∈ c i, primeWeight (V_i i) p := hS₀_eq
    _ ≤ ∑ c ∈ activeTuples P J,
          ∏ i : Fin k, ((J i + 1).factorial : ℝ) * ∏ p ∈ c i, primeWeight (V_i i) p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
          Finset.prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
            (Finset.prod_nonneg fun p _ => primeWeight_nonneg' (hV_pos i).le p)
    _ ≤ 1 := hact_le

/-- Iterative operator-product application on `S → ℂ`. -/
private def applyOpChain {S : Type*} : ∀ {n : ℕ}, (Fin n → (S → ℂ) → (S → ℂ)) → (S → ℂ) → (S → ℂ)
  | 0, _, f => f
  | _ + 1, T, f => T 0 (applyOpChain (fun t => T t.succ) f)

private lemma applyOpChain_weightedNormSq_le {S : Type*} [Fintype S] {mu : S → ℝ}
    (hmu : ∀ s, 0 ≤ mu s) :
    ∀ {n : ℕ} (T : Fin n → (S → ℂ) → (S → ℂ)) (B : Fin n → ℝ)
      (_hT : ∀ t, WeightedOpNormLe mu (T t) (B t)) (f : S → ℂ),
      weightedNormSq mu (applyOpChain T f) ≤ (∏ t : Fin n, B t) ^ 2 * weightedNormSq mu f
  | 0, _, _, _, f => by simp [applyOpChain]
  | n + 1, T, B, hT, f => by
    unfold applyOpChain
    have h0 := (hT 0).2 (applyOpChain (fun t => T t.succ) f)
    have ih := applyOpChain_weightedNormSq_le hmu (fun t => T t.succ) (fun t => B t.succ)
      (fun t => hT t.succ) f
    rw [Fin.prod_univ_succ, mul_pow, mul_assoc]
    exact h0.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

private lemma applyOpChain_kernelOp_eq_sum {S : Type*} [Fintype S] :
    ∀ {n : ℕ} (K : Fin n → S → S → ℂ) (f : S → ℂ) (x₀ : S),
      applyOpChain (fun t => kernelOp (K t)) f x₀ =
        ∑ x_seq : Fin (n + 1) → S,
          if x_seq 0 = x₀ then (∏ t : Fin n, K t (x_seq t.castSucc) (x_seq t.succ)) * f (x_seq (Fin.last n))
          else 0
  | 0, _, f, x₀ => by
    unfold applyOpChain
    rw [Finset.sum_eq_single (fun _ : Fin 1 => x₀)]
    · simp
    · intro g _ hne
      have h0 : g 0 ≠ x₀ := fun h => hne (funext fun i => by rw [Fin.eq_zero i]; exact h)
      rw [ite_eq_right h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  | n + 1, K, f, x₀ => by
    change ∑ y : S, K 0 x₀ y * applyOpChain (fun t => kernelOp (K t.succ)) f y = _
    have hrec : ∑ y : S, K 0 x₀ y * applyOpChain (fun t => kernelOp (K t.succ)) f y =
        ∑ y : S, K 0 x₀ y * ∑ tail : Fin (n + 1) → S,
          if tail 0 = y then (∏ t : Fin n, K t.succ (tail t.castSucc) (tail t.succ)) * f (tail (Fin.last n))
          else 0 :=
      Finset.sum_congr rfl fun y _ => by rw [applyOpChain_kernelOp_eq_sum (fun t => K t.succ) f y]
    rw [hrec]
    simp_rw [Finset.mul_sum]
    have hLHS : ∑ y : S, ∑ tail : Fin (n + 1) → S,
          K 0 x₀ y * (if tail 0 = y then (∏ t : Fin n, K t.succ (tail t.castSucc) (tail t.succ)) * f (tail (Fin.last n)) else 0) =
        ∑ tail : Fin (n + 1) → S,
          K 0 x₀ (tail 0) * ((∏ t : Fin n, K t.succ (tail t.castSucc) (tail t.succ)) * f (tail (Fin.last n))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun tail _ => ?_
      rw [Finset.sum_eq_single (tail 0)]
      · simp
      · intro y _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x_seq _ => fun t : Fin (n + 1) => x_seq t.succ)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => funext fun i => by
        cases i using Fin.cases with
        | zero => exact (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
        | succ j => exact congrFun heq j)
      (fun tail _ => ⟨Fin.cons x₀ tail, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        funext fun j => by simp⟩)
      (fun x_seq hx => by
        have hx0 : x_seq 0 = x₀ := (Finset.mem_filter.mp hx).2
        rw [Fin.prod_univ_succ]; simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc, Fin.succ_last, hx0]; ring)

private lemma weighted_chain_inner_norm_le {S : Type*} [Fintype S] {mu : S → ℝ}
    (hmu : ∀ s, 0 ≤ mu s) {n : ℕ} (T : Fin n → (S → ℂ) → (S → ℂ)) (B : Fin n → ℝ)
    (hT : ∀ t, WeightedOpNormLe mu (T t) (B t)) (φ ψ : S → ℂ) :
    ‖∑ x : S, (mu x : ℂ) * φ x * applyOpChain T ψ x‖ ≤
      Real.sqrt (weightedNormSq mu φ) * (∏ t : Fin n, B t) * Real.sqrt (weightedNormSq mu ψ) := by
  have hB_nn : 0 ≤ ∏ t : Fin n, B t := Finset.prod_nonneg fun t _ => (hT t).1
  have hcs : ∑ x : S, (Real.sqrt (mu x) * ‖φ x‖) * (Real.sqrt (mu x) * ‖applyOpChain T ψ x‖) ≤
      Real.sqrt (weightedNormSq mu φ) * Real.sqrt (weightedNormSq mu (applyOpChain T ψ)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
      (fun x => Real.sqrt (mu x) * ‖φ x‖) (fun x => Real.sqrt (mu x) * ‖applyOpChain T ψ x‖)
    have ha : ∑ x : S, (Real.sqrt (mu x) * ‖φ x‖) ^ 2 = weightedNormSq mu φ := by
      unfold weightedNormSq; refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hmu x)]
    have hb : ∑ x : S, (Real.sqrt (mu x) * ‖applyOpChain T ψ x‖) ^ 2 = weightedNormSq mu (applyOpChain T ψ) := by
      unfold weightedNormSq; refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hmu x)]
    rw [ha, hb] at h1
    have hnn : 0 ≤ ∑ x : S, (Real.sqrt (mu x) * ‖φ x‖) * (Real.sqrt (mu x) * ‖applyOpChain T ψ x‖) :=
      Finset.sum_nonneg fun x _ => mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (φ x)))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (applyOpChain T ψ x)))
    rw [← Real.sqrt_mul (weightedNormSq_nonneg hmu φ)]
    exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hchain : Real.sqrt (weightedNormSq mu (applyOpChain T ψ)) ≤
      (∏ t : Fin n, B t) * Real.sqrt (weightedNormSq mu ψ) := by
    have h := applyOpChain_weightedNormSq_le hmu T B hT ψ
    calc Real.sqrt (weightedNormSq mu (applyOpChain T ψ))
        ≤ Real.sqrt ((∏ t : Fin n, B t) ^ 2 * weightedNormSq mu ψ) := Real.sqrt_le_sqrt h
      _ = (∏ t : Fin n, B t) * Real.sqrt (weightedNormSq mu ψ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB_nn]
  calc ‖∑ x : S, (mu x : ℂ) * φ x * applyOpChain T ψ x‖
      ≤ ∑ x : S, ‖(mu x : ℂ) * φ x * applyOpChain T ψ x‖ := norm_sum_le _ _
    _ = ∑ x : S, (Real.sqrt (mu x) * ‖φ x‖) * (Real.sqrt (mu x) * ‖applyOpChain T ψ x‖) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmu x)]
        have hsq : Real.sqrt (mu x) * Real.sqrt (mu x) = mu x := Real.mul_self_sqrt (hmu x)
        calc mu x * ‖φ x‖ * ‖applyOpChain T ψ x‖
            = (Real.sqrt (mu x) * Real.sqrt (mu x)) * ‖φ x‖ * ‖applyOpChain T ψ x‖ := by rw [hsq]
          _ = _ := by ring
    _ ≤ Real.sqrt (weightedNormSq mu φ) * Real.sqrt (weightedNormSq mu (applyOpChain T ψ)) := hcs
    _ ≤ Real.sqrt (weightedNormSq mu φ) * ((∏ t : Fin n, B t) * Real.sqrt (weightedNormSq mu ψ)) :=
        mul_le_mul_of_nonneg_left hchain (Real.sqrt_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- **Low-Rank Möbius Decoupling Bound (`l ≤ R`)**:
for any permutation `σ` with `l = permRank σ ≤ R`, finite character decoupling across the `l`
fixing edges gives `‖mobiusTermC σ‖ ≤ M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)`. -/
theorem mobius_term_low_rank_bound {k R : ℕ}
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde M_step M_crude : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hV_pos : ∀ i, 0 < V_i i)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hMs_nn : 0 ≤ M_step) (hMs_le : M_step ≤ M_crude)
    (hstep_op : WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
      (kernelOp (modelKernelFull V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (fun _ _ => 1))) M_step)
    (hcrude_op : ∀ (c_SI : Finset (Fin k) → Finset (Fin k) → ℂ) (tw : Fin k → ℕ → ℂ),
      (∀ S I, ‖c_SI S I‖ ≤ 1) → (∀ i p, ‖tw i p‖ = 1) →
      WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
        (kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁ c_SI tw)) M_crude)
    (σ : Equiv.Perm (Fin (totalBirthSlots k R J)))
    (hl_le_R : permRank σ ≤ R) :
    ‖mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ‖ ≤
      M_crude ^ (2 * permRank σ) * M_step ^ (2 * R - 2 * permRank σ) := by
  set l := permRank σ
  obtain ⟨L, hLlen, hLcyc, hLprod⟩ := perm_exists_fixing_edges σ
  let edge : Fin l → Fin (totalBirthSlots k R J) × Fin (totalBirthSlots k R J) :=
    fun j => L.get (j.cast hLlen.symm)
  have hedge_iff : ∀ f : Fin (totalBirthSlots k R J) → ℤ,
      (∀ u, f (σ u) = f u) ↔ (∀ j : Fin l, f (edge j).1 - f (edge j).2 = 0) := by
    intro f
    rw [forall_apply_eq_iff_forall_edges hLcyc hLprod f]
    constructor
    · intro h j; exact sub_eq_zero.mpr (h (edge j) (List.get_mem L _))
    · intro h e he
      obtain ⟨n, rfl⟩ := List.mem_iff_get.mp he
      exact sub_eq_zero.mp (h (n.cast hLlen))
  -- Choose modulus `Q` strictly larger than `|f u - f v|` for every valid trajectory!
  let P_max : ℕ := Finset.univ.sup fun i : Fin k => (P i).sup id
  let Q : ℕ := 1 + 2 * R * k + P_max + 2
  have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_lt_Q : ∀ (x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set)
      (SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k))
      (γ₀ : ∀ i : Fin k, Fin (J i + 1) → ℕ),
      γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1 →
      modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI ≠ 0 →
      ∀ u v : Fin (totalBirthSlots k R J),
        (birthSlotVal γ₀ x_seq SI u - birthSlotVal γ₀ x_seq SI v).natAbs < Q := by
    intro x_seq SI γ₀ hγ₀ hnz u v
    have hstep_active : ∀ t : Fin (2 * R), isActiveStep P (x_seq t.castSucc).val.2.1 (x_seq t.succ).val.2.1 := by
      intro t
      unfold modelTrajWeight at hnz
      have hend : (x_seq 0).val.1 = (1, 0) ∧ (x_seq 0).val.2.2 = (fun _ => ∅) ∧
          (x_seq (Fin.last (2 * R))).val.1 = (1, 0) ∧ (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅) := by
        by_contra h; exact hnz (ite_eq_right h)
      rw [ite_eq_left hend] at hnz
      have htnz := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hnz).2 t (Finset.mem_univ t)
      rw [modelKernelBlock_eq_single] at htnz
      by_contra hnot
      exact htnz (ite_eq_right fun hc => hnot hc.2.2.1)
    have hbd : ∀ z : Fin (totalBirthSlots k R J),
        -((2 * R * k : ℕ) : ℤ) ≤ birthSlotVal γ₀ x_seq SI z ∧
        birthSlotVal γ₀ x_seq SI z ≤ (P_max : ℤ) := by
      intro z
      unfold birthSlotVal
      cases hz : (birthSlotEquiv J).symm z with
      | inl ir =>
        dsimp only
        rcases ir with ⟨i, r⟩
        have hmem : γ₀ i r ∈ P i :=
          ((modelState_props (x_seq 0)).2.1 i).1
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hγ₀ i)).1 r)
        have hle : γ₀ i r ≤ P_max :=
          le_trans (Finset.le_sup (f := id) hmem) (Finset.le_sup (f := fun j => (P j).sup id) (Finset.mem_univ i))
        exact ⟨by omega, by exact_mod_cast hle⟩
      | inr ti =>
        dsimp only
        rcases ti with ⟨t, i⟩
        dsimp only
        split_ifs
        · have ht : t.val + 1 ≤ 2 * R := t.isLt
          have hi : i.val < k := i.isLt
          have hmul : (t.val + 1) * k ≤ (2 * R) * k := Nat.mul_le_mul_right k ht
          rw [add_mul, one_mul] at hmul
          have hle_nat : 1 + (t.val * k + i.val) ≤ 2 * R * k := by omega
          exact ⟨by omega, by omega⟩
        · have hmem : enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) ∈ P i :=
            (Finset.mem_sdiff.mp ((hstep_active t i).2.1)).1
          have hle : enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) ≤ P_max :=
            le_trans (Finset.le_sup (f := id) hmem) (Finset.le_sup (f := fun j => (P j).sup id) (Finset.mem_univ i))
          exact ⟨by omega, by exact_mod_cast hle⟩
    have hu := hbd u; have hv := hbd v
    dsimp only [Q]; omega
  -- Define slot frequency `w_slot ξ u`, twisted vectors `φ₀ ξ`, `φ_end`, and twisted step kernels `K_t ξ`!
  let w_slot : (Fin l → Fin Q) → Fin (totalBirthSlots k R J) → ℤ := fun ξ u =>
    ∑ j : Fin l, ((if (edge j).1 = u then ((ξ j).val : ℤ) else 0) -
      (if (edge j).2 = u then ((ξ j).val : ℤ) else 0))
  have hfreq_sum : ∀ (ξ : Fin l → Fin Q) (f : Fin (totalBirthSlots k R J) → ℤ),
      ∏ j : Fin l, eReal ((((ξ j).val : ℝ) * ((f (edge j).1 - f (edge j).2 : ℤ) : ℝ)) / (Q : ℝ)) =
      ∏ u : Fin (totalBirthSlots k R J), eReal (((w_slot ξ u : ℝ) * (f u : ℝ)) / (Q : ℝ)) := by
    intro ξ f
    have hprod_eReal : ∀ {ι : Type} [Fintype ι] (g : ι → ℝ),
        ∏ a : ι, eReal (g a) = eReal (∑ a : ι, g a) := by
      intro ι _ g
      have haux : ∀ (s : Finset ι), ∏ a ∈ s, eReal (g a) = eReal (∑ a ∈ s, g a) := fun s => by
        induction s using Finset.induction with
        | empty => simp [eReal_zero]
        | @insert a t hat ih => rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, eReal_add]
      exact haux Finset.univ
    rw [hprod_eReal (fun j : Fin l => (((ξ j).val : ℝ) * ((f (edge j).1 - f (edge j).2 : ℤ) : ℝ)) / (Q : ℝ)),
      hprod_eReal (fun u : Fin (totalBirthSlots k R J) => ((w_slot ξ u : ℝ) * (f u : ℝ)) / (Q : ℝ))]
    congr 1
    simp_rw [← Finset.sum_div]
    congr 1
    have hsum_u : ∑ u : Fin (totalBirthSlots k R J), (w_slot ξ u : ℝ) * (f u : ℝ) =
        ∑ j : Fin l, ((ξ j).val : ℝ) * ((f (edge j).1 - f (edge j).2 : ℤ) : ℝ) := by
      dsimp only [w_slot]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ u : Fin (totalBirthSlots k R J),
          (if (edge j).1 = u then ((ξ j).val : ℝ) else 0) * (f u : ℝ) =
          ((ξ j).val : ℝ) * (f (edge j).1 : ℝ) := by
        rw [Finset.sum_eq_single (edge j).1]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ u : Fin (totalBirthSlots k R J),
          (if (edge j).2 = u then ((ξ j).val : ℝ) else 0) * (f u : ℝ) =
          ((ξ j).val : ℝ) * (f (edge j).2 : ℝ) := by
        rw [Finset.sum_eq_single (edge j).2]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]; ring
    exact hsum_u.symm
  -- Twisted initial vector `φ₀ ξ`, end indicator `φ_end`, and per-step twists `(c_SI ξ t, tw ξ t)`.
  let φ₀ : (Fin l → Fin Q) → ModelState P J M₀_mem W_set → ℂ := fun ξ x =>
    if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then
      (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
        ∑ γ₀ ∈ orderedTupleFinset J x.val.2.1,
          ∏ ir : (i : Fin k) × Fin (J i + 1),
            eReal (((w_slot ξ (birthSlotEquiv J (Sum.inl ir)) : ℝ) * (γ₀ ir.1 ir.2 : ℝ)) / (Q : ℝ))
    else 0
  let φ_end : ModelState P J M₀_mem W_set → ℂ := fun x =>
    if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then 1 else 0
  let c_SI : (Fin l → Fin Q) → Fin (2 * R) → Finset (Fin k) → Finset (Fin k) → ℂ := fun ξ t _S I =>
    ∏ i ∈ I, eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
      (-(1 + ((t.val * k + i.val : ℕ) : ℤ)) : ℝ)) / (Q : ℝ))
  let tw_step : (Fin l → Fin Q) → Fin (2 * R) → Fin k → ℕ → ℂ := fun ξ t i p =>
    eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) * (p : ℝ)) / (Q : ℝ))
  -- Exact decoupling identity: `mobiusTermC = sign(σ) * (1 / Q^l) * ∑ ξ, ⟨φ₀ ξ, (E_0 ⋯ E_{2R-1}) φ_end⟩_μ`!
  have hdecouple :
      mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((1 / (Q : ℝ) ^ l : ℝ) : ℂ) *
          ∑ ξ : Fin l → Fin Q,
            ∑ x₀ : ModelState P J M₀_mem W_set,
              ((modelMeasure V_i x₀ : ℝ) : ℂ) * φ₀ ξ x₀ *
                applyOpChain (fun t => kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
                  (c_SI ξ t) (tw_step ξ t))) φ_end x₀) := by
    unfold mobiusTermC
    congr 1
    -- Expand the inner `applyOpChain` back to a sum over `x_seq` and `SI`, and match term-by-term!
    have hinner_ξ : ∀ ξ : Fin l → Fin Q,
        ∑ x₀ : ModelState P J M₀_mem W_set,
          ((modelMeasure V_i x₀ : ℝ) : ℂ) * φ₀ ξ x₀ *
            applyOpChain (fun t => kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
              (c_SI ξ t) (tw_step ξ t))) φ_end x₀ =
        ∑ x_seq : Fin (2 * R + 1) → ModelState P J M₀_mem W_set,
          ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
            (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
              ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
                (∏ u : Fin (totalBirthSlots k R J),
                  eReal (((w_slot ξ u : ℝ) * (birthSlotVal γ₀ x_seq SI u : ℝ)) / (Q : ℝ))) *
                modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI := by
      intro ξ
      simp_rw [applyOpChain_kernelOp_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x_seq _ => ?_
      have hcoll_x₀ :
          (∑ x₀ : ModelState P J M₀_mem W_set,
            ((modelMeasure V_i x₀ : ℝ) : ℂ) * φ₀ ξ x₀ *
              (if x_seq 0 = x₀ then
                (∏ t : Fin (2 * R), modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
                  (c_SI ξ t) (tw_step ξ t) (x_seq t.castSucc) (x_seq t.succ)) * φ_end (x_seq (Fin.last (2 * R)))
               else 0)) =
          ((modelMeasure V_i (x_seq 0) : ℝ) : ℂ) * φ₀ ξ (x_seq 0) *
            (∏ t : Fin (2 * R), modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
              (c_SI ξ t) (tw_step ξ t) (x_seq t.castSucc) (x_seq t.succ)) * φ_end (x_seq (Fin.last (2 * R))) := by
        rw [Finset.sum_eq_single (x_seq 0)]
        · rw [ite_eq_left rfl, ← mul_assoc]
        · intro x₀ _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine (Finset.sum_congr rfl fun x₀ _ => by by_cases h : x_seq 0 = x₀ <;> simp [h]).trans (hcoll_x₀.trans ?_)
      -- Expand `∏ t, modelKernelFullTwisted ... = ∑ SI, ∏ t, c_SI ξ t (SI t).1 (SI t).2 * modelKernelBlock ...`!
      have hexp_SI :
          (∏ t : Fin (2 * R), modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
              (c_SI ξ t) (tw_step ξ t) (x_seq t.castSucc) (x_seq t.succ)) =
          ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
            ∏ t : Fin (2 * R),
              c_SI ξ t (SI t).1 (SI t).2 *
                modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (tw_step ξ t)
                  (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ) := by
        have hstep_sum : ∀ t : Fin (2 * R),
            modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
                (c_SI ξ t) (tw_step ξ t) (x_seq t.castSucc) (x_seq t.succ) =
            ∑ p : Finset (Fin k) × Finset (Fin k),
              c_SI ξ t p.1 p.2 *
                modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (tw_step ξ t)
                  p.1 p.2 (x_seq t.castSucc) (x_seq t.succ) := fun t => by
          unfold modelKernelFullTwisted
          exact (Fintype.sum_prod_type (fun p : Finset (Fin k) × Finset (Fin k) =>
            c_SI ξ t p.1 p.2 *
              modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (tw_step ξ t)
                p.1 p.2 (x_seq t.castSucc) (x_seq t.succ))).symm
        simp_rw [hstep_sum]
        exact prod_fin_sum _
      rw [hexp_SI]
      by_cases hend : (x_seq 0).val.1 = (1, 0) ∧ (x_seq 0).val.2.2 = (fun _ => ∅) ∧
          (x_seq (Fin.last (2 * R))).val.1 = (1, 0) ∧ (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅)
      · have hφ₀_eq : φ₀ ξ (x_seq 0) =
            (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
              ∑ γ₀ ∈ orderedTupleFinset J (x_seq 0).val.2.1,
                ∏ ir : (i : Fin k) × Fin (J i + 1),
                  eReal (((w_slot ξ (birthSlotEquiv J (Sum.inl ir)) : ℝ) * (γ₀ ir.1 ir.2 : ℝ)) / (Q : ℝ)) := by
          dsimp only [φ₀]; rw [ite_eq_left ⟨hend.1, hend.2.1⟩]
        have hφe_eq : φ_end (x_seq (Fin.last (2 * R))) = 1 := by
          dsimp only [φ_end]; rw [ite_eq_left ⟨hend.2.2.1, hend.2.2.2⟩]
        rw [hφ₀_eq, hφe_eq, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun SI _ => ?_
        -- Pull `∏ t, (tw_step ξ t)` out of `modelKernelBlock`!
        have hpull_step : ∀ t : Fin (2 * R),
            c_SI ξ t (SI t).1 (SI t).2 *
              modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (tw_step ξ t)
                (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ) =
            (∏ i : Fin k, eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
              (birthSlotVal (fun _ _ => 0) x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) : ℝ)) / (Q : ℝ))) *
              modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ) := by
          intro t
          rw [modelKernelBlock_eq_single, modelKernelBlock_eq_single]
          split_ifs
          · have hsplit_i :
                c_SI ξ t (SI t).1 (SI t).2 *
                  (∏ i : Fin k, if i ∈ (SI t).2 then (1 : ℂ) else
                    tw_step ξ t i (enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i))) =
                ∏ i : Fin k, eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                  (birthSlotVal (fun _ _ => 0) x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) : ℝ)) / (Q : ℝ)) := by
              dsimp only [c_SI, tw_step]
              rw [← Finset.prod_sdiff (Finset.subset_univ (SI t).2)]
              have h1 : ∏ i ∈ (SI t).2,
                  (if i ∈ (SI t).2 then (1 : ℂ) else
                    eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                      (enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) : ℝ)) / (Q : ℝ))) = 1 :=
                Finset.prod_eq_one fun i hi => ite_eq_left hi
              have h2 : ∏ i ∈ Finset.univ \ (SI t).2,
                  (if i ∈ (SI t).2 then (1 : ℂ) else
                    eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                      (enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) : ℝ)) / (Q : ℝ))) =
                  ∏ i ∈ Finset.univ \ (SI t).2,
                    eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                      (birthSlotVal (fun _ _ => 0) x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) : ℝ)) / (Q : ℝ)) :=
                Finset.prod_congr rfl fun i hi => by
                  have hni : i ∉ (SI t).2 := (Finset.mem_sdiff.mp hi).2
                  rw [ite_eq_right hni]; unfold birthSlotVal; simp [hni]
              have h3 : (∏ i ∈ (SI t).2, eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                    (-(1 + ((t.val * k + i.val : ℕ) : ℤ)) : ℝ)) / (Q : ℝ))) =
                  ∏ i ∈ (SI t).2, eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                    (birthSlotVal (fun _ _ => 0) x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) : ℝ)) / (Q : ℝ)) :=
                Finset.prod_congr rfl fun i hi => by unfold birthSlotVal; simp [hi]
              rw [h1, mul_one, h2, h3, mul_comm, Finset.prod_sdiff (Finset.subset_univ (SI t).2)]
            have htw1 : (∏ i : Fin k, if i ∈ (SI t).2 then (1 : ℂ) else (1 : ℂ)) = 1 := by simp
            rw [htw1]
            linear_combination
              (((1 / (shimProd J : ℝ) : ℝ) : ℂ) *
                ((D / (tupleProd (fun i => ((x_seq t.castSucc).val.2.1 i).erase
                  (leftPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i))) : ℝ) : ℝ) : ℂ) *
                ((∏ i : Fin k, windowStepWeight (V_i i) (i ∈ (SI t).1) (i ∈ (SI t).2)
                  (enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i)) : ℝ) : ℂ) *
                ((η_Y (∏ i, enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i)) *
                  η_Y (∏ i, leftPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i)) : ℝ) : ℂ) *
                H_min L_val A₀ Y ψ₁
                  (det2 (x_seq t.castSucc).val.1 (x_seq t.succ).val.1 /
                    (tupleProd (fun i => ((x_seq t.castSucc).val.2.1 i).erase
                      (leftPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i))) : ℤ))
                  ((∏ i, enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) : ℕ) : ℤ)
                  ((∏ i, leftPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) : ℕ) : ℤ)) * hsplit_i
          · simp
        simp_rw [hpull_step, Finset.prod_mul_distrib]
        rw [show modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI =
            ((modelMeasure V_i (x_seq 0) : ℝ) : ℂ) *
              ∏ t : Fin (2 * R), modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ) by
          unfold modelTrajWeight; rw [ite_eq_left hend]]
        rw [mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ₀ _ => ?_
        -- Recombine `Init` and `Step` products into `∏ u : Fin M_tot` via `birthSlotEquiv J`!
        have hrecomb :
            (∏ ir : (i : Fin k) × Fin (J i + 1),
              eReal (((w_slot ξ (birthSlotEquiv J (Sum.inl ir)) : ℝ) * (γ₀ ir.1 ir.2 : ℝ)) / (Q : ℝ))) *
            (∏ t : Fin (2 * R), ∏ i : Fin k,
              eReal (((w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) : ℝ) *
                (birthSlotVal (fun _ _ => 0) x_seq SI (birthSlotEquiv J (Sum.inr (t, i))) : ℝ)) / (Q : ℝ))) =
            ∏ u : Fin (totalBirthSlots k R J),
              eReal (((w_slot ξ u : ℝ) * (birthSlotVal γ₀ x_seq SI u : ℝ)) / (Q : ℝ)) := by
          rw [← Equiv.prod_comp (birthSlotEquiv J), Fintype.prod_sum_type, Fintype.prod_prod_type]
          congr 1
          · refine Finset.prod_congr rfl fun ir _ => by unfold birthSlotVal; simp
          · refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => by unfold birthSlotVal; simp
        rw [← hrecomb]; ring
      · have h0_lhs : ((modelMeasure V_i (x_seq 0) : ℝ) : ℂ) * φ₀ ξ (x_seq 0) *
            (∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
              ∏ t : Fin (2 * R), c_SI ξ t (SI t).1 (SI t).2 *
                modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (tw_step ξ t)
                  (SI t).1 (SI t).2 (x_seq t.castSucc) (x_seq t.succ)) *
            φ_end (x_seq (Fin.last (2 * R))) = 0 := by
          by_cases h1 : (x_seq 0).val.1 = (1, 0) ∧ (x_seq 0).val.2.2 = (fun _ => ∅)
          · have h2 : ¬ ((x_seq (Fin.last (2 * R))).val.1 = (1, 0) ∧ (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅)) :=
              fun h => hend ⟨h1.1, h1.2, h.1, h.2⟩
            dsimp only [φ_end]; rw [ite_eq_right h2, mul_zero]
          · dsimp only [φ₀]; rw [ite_eq_right h1, mul_zero, zero_mul, zero_mul]
        rw [h0_lhs]
        symm
        refine Finset.sum_eq_zero fun SI _ => ?_
        simp [modelTrajWeight, hend]
    simp_rw [hinner_ξ]
    -- Swap `∑ ξ` inside and collapse via `hfreq_sum` + `avg_fin_eReal_pi`!
    symm
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x_seq _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun SI _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₀ hγ₀ => ?_
    have hfac : (∑ ξ : Fin l → Fin Q,
        ((1 / (Q : ℝ) ^ l : ℝ) : ℂ) * ((((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
          ((∏ u : Fin (totalBirthSlots k R J),
            eReal (((w_slot ξ u : ℝ) * (birthSlotVal γ₀ x_seq SI u : ℝ)) / (Q : ℝ))) *
          modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI))) =
        (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
          ((((1 / (Q : ℝ) ^ l : ℝ) : ℂ) *
            ∑ ξ : Fin l → Fin Q,
              ∏ u : Fin (totalBirthSlots k R J),
                eReal (((w_slot ξ u : ℝ) * (birthSlotVal γ₀ x_seq SI u : ℝ)) / (Q : ℝ))) *
          modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    rw [hfac]
    congr 1
    by_cases hnz : modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI = 0
    · rw [hnz]; simp
    · simp_rw [← hfreq_sum]
      rw [avg_fin_eReal_pi hQ1 (fun j => hdiff_lt_Q x_seq SI γ₀ hγ₀ hnz (edge j).1 (edge j).2)]
      have hiff := hedge_iff (birthSlotVal γ₀ x_seq SI)
      by_cases h : ∀ u : Fin (totalBirthSlots k R J), birthSlotVal γ₀ x_seq SI (σ u) = birthSlotVal γ₀ x_seq SI u
      · rw [ite_eq_left (hiff.mp h), ite_eq_left h, one_mul]
      · rw [ite_eq_right (fun h2 => h (hiff.mpr h2)), ite_eq_right h, zero_mul]
  -- Bound each `ξ`-term uniformly by `M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)`!
  let Touched : Finset (Fin (2 * R)) :=
    Finset.univ.filter fun t : Fin (2 * R) =>
      ∃ j : Fin l, ∃ i : Fin k,
        (edge j).1 = birthSlotEquiv J (Sum.inr (t, i)) ∨
        (edge j).2 = birthSlotEquiv J (Sum.inr (t, i))
  have hTouched_card : Touched.card ≤ 2 * l := by
    let S₁ : Finset (Fin (2 * R)) :=
      Finset.univ.biUnion fun j : Fin l =>
        match (birthSlotEquiv J).symm (edge j).1 with
        | Sum.inl _ => ∅
        | Sum.inr (t, _) => {t}
    let S₂ : Finset (Fin (2 * R)) :=
      Finset.univ.biUnion fun j : Fin l =>
        match (birthSlotEquiv J).symm (edge j).2 with
        | Sum.inl _ => ∅
        | Sum.inr (t, _) => {t}
    have hsub : Touched ⊆ S₁ ∪ S₂ := by
      intro t ht
      obtain ⟨j, i, h1 | h2⟩ := (Finset.mem_filter.mp ht).2
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        rw [h1, Equiv.symm_apply_apply]; exact Finset.mem_singleton_self t
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        rw [h2, Equiv.symm_apply_apply]; exact Finset.mem_singleton_self t
    have hc1 : S₁.card ≤ l := by
      have h1 : S₁.card ≤ ∑ j : Fin l, (match (birthSlotEquiv J).symm (edge j).1 with
          | Sum.inl _ => (∅ : Finset (Fin (2 * R))) | Sum.inr (t, _) => {t}).card := Finset.card_biUnion_le
      have h2 : ∑ j : Fin l, (match (birthSlotEquiv J).symm (edge j).1 with
          | Sum.inl _ => (∅ : Finset (Fin (2 * R))) | Sum.inr (t, _) => {t}).card ≤ ∑ _j : Fin l, 1 :=
        Finset.sum_le_sum fun j _ => by cases (birthSlotEquiv J).symm (edge j).1 <;> simp
      have h3 : ∑ _j : Fin l, (1 : ℕ) = l := by simp [Finset.sum_const]
      exact (h1.trans h2).trans_eq h3
    have hc2 : S₂.card ≤ l := by
      have h1 : S₂.card ≤ ∑ j : Fin l, (match (birthSlotEquiv J).symm (edge j).2 with
          | Sum.inl _ => (∅ : Finset (Fin (2 * R))) | Sum.inr (t, _) => {t}).card := Finset.card_biUnion_le
      have h2 : ∑ j : Fin l, (match (birthSlotEquiv J).symm (edge j).2 with
          | Sum.inl _ => (∅ : Finset (Fin (2 * R))) | Sum.inr (t, _) => {t}).card ≤ ∑ _j : Fin l, 1 :=
        Finset.sum_le_sum fun j _ => by cases (birthSlotEquiv J).symm (edge j).2 <;> simp
      have h3 : ∑ _j : Fin l, (1 : ℕ) = l := by simp [Finset.sum_const]
      exact (h1.trans h2).trans_eq h3
    calc Touched.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ 2 * l := by omega
  have hper_ξ : ∀ ξ : Fin l → Fin Q,
      ‖∑ x₀ : ModelState P J M₀_mem W_set,
        ((modelMeasure V_i x₀ : ℝ) : ℂ) * φ₀ ξ x₀ *
          applyOpChain (fun t => kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
            (c_SI ξ t) (tw_step ξ t))) φ_end x₀‖ ≤
      M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l) := by
    intro ξ
    have hnorm_φ₀ : ∀ x, ‖φ₀ ξ x‖ ≤ if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then 1 else 0 := by
      intro x; dsimp only [φ₀]
      split_ifs with hx
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le : ‖∑ γ₀ ∈ orderedTupleFinset J x.val.2.1,
            ∏ ir : (i : Fin k) × Fin (J i + 1),
              eReal (((w_slot ξ (birthSlotEquiv J (Sum.inl ir)) : ℝ) * (γ₀ ir.1 ir.2 : ℝ)) / (Q : ℝ))‖ ≤
            ((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℝ) := by
          calc _ ≤ ∑ _γ₀ ∈ orderedTupleFinset J x.val.2.1, (1 : ℝ) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₀ _ => by
                  rw [norm_prod]; exact le_of_eq (Finset.prod_eq_one fun _ _ => norm_eReal _))
            _ = ((orderedTupleFinset J x.val.2.1).card : ℝ) := by simp
            _ = _ := by rw [card_orderedTupleFinset J (fun i => ((modelState_props x).2.1 i).2)]
        have hpos : (0 : ℝ) < ((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos (J i + 1)
        exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpos.le)).trans_eq (inv_mul_cancel₀ hpos.ne')
      · rw [norm_zero]
    have hnorm_φe : ∀ x, ‖φ_end x‖ ≤ if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then 1 else 0 := by
      intro x; dsimp only [φ_end]; split_ifs <;> simp
    have hφ₀_sq := basepoint_vec_weightedNormSq_le_one hV_pos hVi_eq hP_prime hnorm_φ₀
    have hφe_sq := basepoint_vec_weightedNormSq_le_one hV_pos hVi_eq hP_prime hnorm_φe
    let B : Fin (2 * R) → ℝ := fun t => if t ∈ Touched then M_crude else M_step
    have hT_op : ∀ t : Fin (2 * R),
        WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
          (kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (c_SI ξ t) (tw_step ξ t)))
          (B t) := by
      intro t
      dsimp only [B]
      by_cases ht : t ∈ Touched
      · rw [ite_eq_left ht]
        exact hcrude_op (c_SI ξ t) (tw_step ξ t)
          (fun _ I => by dsimp only [c_SI]; rw [norm_prod]; exact le_of_eq (Finset.prod_eq_one fun _ _ => norm_eReal _))
          (fun _ _ => norm_eReal _)
      · rw [ite_eq_right ht]
        have hw0 : ∀ i : Fin k, w_slot ξ (birthSlotEquiv J (Sum.inr (t, i))) = 0 := fun i => by
          dsimp only [w_slot]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : (edge j).1 ≠ birthSlotEquiv J (Sum.inr (t, i)) ∧
              (edge j).2 ≠ birthSlotEquiv J (Sum.inr (t, i)) := by
            by_contra h
            push Not at h
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, j, i, by
              by_cases h1 : (edge j).1 = birthSlotEquiv J (Sum.inr (t, i))
              · exact Or.inl h1
              · exact Or.inr (h h1)⟩)
          simp [hne.1, hne.2]
        have hc1 : c_SI ξ t = fun _ _ => 1 := funext fun _ => funext fun I => by
          dsimp only [c_SI]
          exact Finset.prod_eq_one fun i _ => by rw [hw0 i]; simp [eReal_zero]
        have htw1 : tw_step ξ t = fun _ _ => 1 := funext fun i => funext fun p => by
          dsimp only [tw_step]; rw [hw0 i]; simp [eReal_zero]
        rw [hc1, htw1]; exact hstep_op
    have hch := weighted_chain_inner_norm_le (fun x => (modelMeasure_pos hV_pos x).le) _ B hT_op (φ₀ ξ) φ_end
    have hprod_B : (∏ t : Fin (2 * R), B t) ≤ M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l) := by
      have hsplit : ∏ t : Fin (2 * R), B t = M_crude ^ Touched.card * M_step ^ (2 * R - Touched.card) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Touched)]
        have h1 : ∏ t ∈ Finset.univ.filter (· ∈ Touched), B t = M_crude ^ Touched.card := by
          have hf : Finset.univ.filter (· ∈ Touched) = Touched := by ext t; simp
          rw [hf, Finset.prod_congr rfl fun t ht => ite_eq_left ht, Finset.prod_const]
        have h2 : ∏ t ∈ Finset.univ.filter (· ∉ Touched), B t = M_step ^ (2 * R - Touched.card) := by
          rw [Finset.prod_congr rfl fun t ht => ite_eq_right (Finset.mem_filter.mp ht).2, Finset.prod_const]
          have hcard : (Finset.univ.filter (· ∉ Touched)).card = 2 * R - Touched.card := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * R)))) (· ∈ Touched)
            have hf : Finset.univ.filter (· ∈ Touched) = Touched := by ext t; simp
            rw [hf, Finset.card_univ, Fintype.card_fin] at this; omega
          rw [hcard]
        rw [h1, h2]
      rw [hsplit]
      have hdiff : 2 * R - Touched.card = (2 * l - Touched.card) + (2 * R - 2 * l) := by omega
      have hadd : Touched.card + (2 * l - Touched.card) = 2 * l := by omega
      rw [hdiff, pow_add, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hMs_nn _)
      calc M_crude ^ Touched.card * M_step ^ (2 * l - Touched.card)
          ≤ M_crude ^ Touched.card * M_crude ^ (2 * l - Touched.card) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMs_nn hMs_le _) (pow_nonneg (le_trans hMs_nn hMs_le) _)
        _ = M_crude ^ (2 * l) := by rw [← pow_add, hadd]
    have hrt1 : Real.sqrt (weightedNormSq (modelMeasure V_i) (φ₀ ξ)) ≤ 1 :=
      (Real.sqrt_le_sqrt hφ₀_sq).trans_eq Real.sqrt_one
    have hrt2 : Real.sqrt (weightedNormSq (modelMeasure V_i) φ_end) ≤ 1 :=
      (Real.sqrt_le_sqrt hφe_sq).trans_eq Real.sqrt_one
    have hprod_nn : 0 ≤ ∏ t : Fin (2 * R), B t := Finset.prod_nonneg fun t _ => (hT_op t).1
    calc _ ≤ Real.sqrt (weightedNormSq (modelMeasure V_i) (φ₀ ξ)) * (∏ t : Fin (2 * R), B t) *
              Real.sqrt (weightedNormSq (modelMeasure V_i) φ_end) := hch
      _ ≤ 1 * (∏ t : Fin (2 * R), B t) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrt1 hprod_nn) hrt2 (Real.sqrt_nonneg _) (by positivity)
      _ = ∏ t : Fin (2 * R), B t := by ring
      _ ≤ M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l) := hprod_B
  rw [hdecouple, norm_mul, norm_mul]
  have hsign1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Q : ℝ) ^ l)]
  have hsum_le : ‖∑ ξ : Fin l → Fin Q,
      ∑ x₀ : ModelState P J M₀_mem W_set,
        ((modelMeasure V_i x₀ : ℝ) : ℂ) * φ₀ ξ x₀ *
          applyOpChain (fun t => kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁
            (c_SI ξ t) (tw_step ξ t))) φ_end x₀‖ ≤
      (Q : ℝ) ^ l * (M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)) := by
    calc _ ≤ ∑ _ξ : Fin l → Fin Q, (M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => hper_ξ ξ)
      _ = (Q : ℝ) ^ l * (M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)) := by
          simp [Finset.sum_const]
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by field_simp [(pow_pos hQ_pos l).ne'])

/-! ### 3B.5 High-Rank Collapse Bound (`l ≥ l₀`) -/

set_option maxHeartbeats 400000 in
/-- Recursive tail-norm bound helper for front-peeling induction in `mobius_term_high_rank_bound`. -/
private lemma high_rank_tail_bound {k R : ℕ}
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {L_val A₀ Y D rTilde Δ R_tot : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hΔ_nn : 0 ≤ Δ) (hR_nn : 0 ≤ R_tot)
    (hstep_pin : ∀ (Pin : Finset (Fin k)) (p_pin : Fin k → ℕ) (x : ModelState P J M₀_mem W_set),
      ∑ S : Finset (Fin k), ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin k) => Disjoint Pin I),
        ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
            ∀ i ∈ Pin, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
          ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S I x y‖ ≤
        Δ ^ Pin.card * R_tot)
    (σ : Equiv.Perm (Fin (totalBirthSlots k R J)))
    (Pin : Fin (2 * R) → Finset (Fin k))
    (hPin_def : ∀ t i, i ∈ Pin t ↔
      cycMin σ (birthSlotEquiv J (Sum.inr (t, i))) ≠ birthSlotEquiv J (Sum.inr (t, i)))
    (hPin_strict : ∀ (t : Fin (2 * R)) (i : Fin k), i ∈ Pin t →
      (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))).val < initSlotCount J + t.val * k) :
    ∀ (d n : ℕ) (hdn : n + d = 2 * R)
      (γ₀ : ∀ i : Fin k, Fin (J i + 1) → ℕ)
      (x_pre : Fin (n + 1) → ModelState P J M₀_mem W_set)
      (SI_pre : Fin n → Finset (Fin k) × Finset (Fin k)),
      (∑ x_tail : Fin d → ModelState P J M₀_mem W_set,
        ∑ SI_tail : Fin d → Finset (Fin k) × Finset (Fin k),
          let x_full : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
            if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else x_tail ⟨t.val - n - 1, by omega⟩
          let SI_full : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
            if h : t.val < n then SI_pre ⟨t.val, h⟩ else SI_tail ⟨t.val - n, by omega⟩
          if ∀ (t : Fin (2 * R)), n ≤ t.val → ∀ i ∈ Pin t,
              birthSlotVal γ₀ x_full SI_full (birthSlotEquiv J (Sum.inr (t, i))) =
              birthSlotVal γ₀ x_full SI_full (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))) then
            ∏ s : Fin d,
              let t : Fin (2 * R) := ⟨n + s.val, by omega⟩
              ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                (SI_tail s).1 (SI_tail s).2 (x_full t.castSucc) (x_full t.succ)‖
          else 0) ≤
        ∏ s : Fin d, (Δ ^ (Pin ⟨n + s.val, by omega⟩).card * R_tot) := by
  intro d
  induction d with
  | zero =>
    intro n hdn γ₀ x_pre SI_pre
    have huniq_x : (Finset.univ : Finset (Fin 0 → ModelState P J M₀_mem W_set)) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    have huniq_SI : (Finset.univ : Finset (Fin 0 → Finset (Fin k) × Finset (Fin k))) = {Fin.elim0} := by
      ext f; simp [funext_iff]
    rw [huniq_x, huniq_SI, Finset.sum_singleton, Finset.sum_singleton, Fin.prod_univ_zero]
    dsimp only
    split_ifs <;> simp
  | succ d ih =>
    intro n hdn γ₀ x_pre SI_pre
    let t₀ : Fin (2 * R) := ⟨n, by omega⟩
    -- Compute the fixed pinned target primes `p_pin i` for `i ∈ Pin t₀` purely from `(γ₀, x_pre, SI_pre)`!
    let dummy_x : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
      if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else x_pre ⟨n, by omega⟩
    let dummy_SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
      if h : t.val < n then SI_pre ⟨t.val, h⟩ else (∅, ∅)
    let p_pin : Fin k → ℕ := fun i =>
      (birthSlotVal γ₀ dummy_x dummy_SI (cycMin σ (birthSlotEquiv J (Sum.inr (t₀, i))))).toNat
    -- Key invariance: for ANY `(x_tail, SI_tail)`, `birthSlotVal` at `cycMin σ (Step (t₀, i))` depends ONLY on prefix!
    have hval_pre : ∀ (x_tail : Fin (d + 1) → ModelState P J M₀_mem W_set)
        (SI_tail : Fin (d + 1) → Finset (Fin k) × Finset (Fin k))
        (i : Fin k), i ∈ Pin t₀ →
        let x_full : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
          if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else x_tail ⟨t.val - n - 1, by omega⟩
        let SI_full : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
          if h : t.val < n then SI_pre ⟨t.val, h⟩ else SI_tail ⟨t.val - n, by omega⟩
        birthSlotVal γ₀ x_full SI_full (cycMin σ (birthSlotEquiv J (Sum.inr (t₀, i)))) =
          birthSlotVal γ₀ dummy_x dummy_SI (cycMin σ (birthSlotEquiv J (Sum.inr (t₀, i)))) := by
      intro x_tail SI_tail i hi
      have hlt := hPin_strict t₀ i hi
      unfold birthSlotVal
      set v := cycMin σ (birthSlotEquiv J (Sum.inr (t₀, i)))
      cases hv : (birthSlotEquiv J).symm v with
      | inl ir => rfl
      | inr t'i' =>
        dsimp only
        rcases t'i' with ⟨t', i'⟩
        have hv_eq : v = birthSlotEquiv J (Sum.inr (t', i')) := by
          rw [← hv, Equiv.apply_symm_apply]
        have hidx : v.val = initSlotCount J + t'.val * k + i'.val := by
          rw [hv_eq, birthSlotEquiv_val]; rfl
        have ht'_lt : t'.val < n := by
          have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hk0 => by subst hk0; exact Fin.elim0 i')
          have : t'.val * k < n * k := by dsimp only [t₀] at hlt; omega
          exact Nat.lt_of_mul_lt_mul_right this
        dsimp only [dummy_SI, dummy_x]
        simp only [dite_eq_left ht'_lt, dite_eq_left (show t'.castSucc.val ≤ n by simp; omega),
          dite_eq_left (show t'.succ.val ≤ n by simp; omega)]
    -- Split `x_tail : Fin (d + 1) → _` into `(y, x_rest)` and `SI_tail` into `((S₀, I₀), SI_rest)`!
    let splitX : (Fin (d + 1) → ModelState P J M₀_mem W_set) ≃
        ModelState P J M₀_mem W_set × (Fin d → ModelState P J M₀_mem W_set) :=
      { toFun := fun f => (f 0, fun s => f s.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun s => by cases s using Fin.cases <;> simp
        right_inv := fun p => Prod.ext (by simp) (funext fun s => by simp) }
    let splitSI : (Fin (d + 1) → Finset (Fin k) × Finset (Fin k)) ≃
        (Finset (Fin k) × Finset (Fin k)) × (Fin d → Finset (Fin k) × Finset (Fin k)) :=
      { toFun := fun f => (f 0, fun s => f s.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun s => by cases s using Fin.cases <;> simp
        right_inv := fun p => Prod.ext (by simp) (funext fun s => by simp) }
    rw [← Equiv.sum_comp splitX.symm]
    simp_rw [← Equiv.sum_comp splitSI.symm]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext y; arg 2; ext x_rest
      rw [Fintype.sum_prod_type]
    -- Move `∑ (S₀, I₀)` and `∑ y` outside, then apply `ih` to `(x_rest, SI_rest)` and `hstep_pin` to `(S₀, I₀, y)`!
    have hswap_outer :
        ∑ y : ModelState P J M₀_mem W_set, ∑ x_rest : Fin d → ModelState P J M₀_mem W_set,
          ∑ pSI : Finset (Fin k) × Finset (Fin k), ∑ SI_rest : Fin d → Finset (Fin k) × Finset (Fin k),
            (let x_tail := splitX.symm (y, x_rest)
             let SI_tail := splitSI.symm (pSI, SI_rest)
             let x_full : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
               if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else x_tail ⟨t.val - n - 1, by omega⟩
             let SI_full : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
               if h : t.val < n then SI_pre ⟨t.val, h⟩ else SI_tail ⟨t.val - n, by omega⟩
             if ∀ (t : Fin (2 * R)), n ≤ t.val → ∀ i ∈ Pin t,
                 birthSlotVal γ₀ x_full SI_full (birthSlotEquiv J (Sum.inr (t, i))) =
                 birthSlotVal γ₀ x_full SI_full (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))) then
               ∏ s : Fin (d + 1),
                 let t : Fin (2 * R) := ⟨n + s.val, by omega⟩
                 ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                   (SI_tail s).1 (SI_tail s).2 (x_full t.castSucc) (x_full t.succ)‖
             else 0) =
        ∑ S₀ : Finset (Fin k), ∑ I₀ : Finset (Fin k), ∑ y : ModelState P J M₀_mem W_set,
          ∑ x_rest : Fin d → ModelState P J M₀_mem W_set,
            ∑ SI_rest : Fin d → Finset (Fin k) × Finset (Fin k),
              (let x_tail := splitX.symm (y, x_rest)
               let SI_tail := splitSI.symm ((S₀, I₀), SI_rest)
               let x_full : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
                 if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else x_tail ⟨t.val - n - 1, by omega⟩
               let SI_full : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
                 if h : t.val < n then SI_pre ⟨t.val, h⟩ else SI_tail ⟨t.val - n, by omega⟩
               if ∀ (t : Fin (2 * R)), n ≤ t.val → ∀ i ∈ Pin t,
                   birthSlotVal γ₀ x_full SI_full (birthSlotEquiv J (Sum.inr (t, i))) =
                   birthSlotVal γ₀ x_full SI_full (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))) then
                 ∏ s : Fin (d + 1),
                   let t : Fin (2 * R) := ⟨n + s.val, by omega⟩
                   ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                     (SI_tail s).1 (SI_tail s).2 (x_full t.castSucc) (x_full t.succ)‖
               else 0) := by
      conv_lhs =>
        arg 2; ext y
        rw [Finset.sum_comm]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [hswap_outer]
    -- For each `(S₀, I₀, y)`: check `Disjoint (Pin t₀) I₀` and `∀ i ∈ Pin t₀, p_pin i ∈ y.2.1 i \ x_n.2.1 i`!
    set x_n := x_pre ⟨n, by omega⟩
    have hper_step : ∀ (S₀ I₀ : Finset (Fin k)) (y : ModelState P J M₀_mem W_set),
        ∑ x_rest : Fin d → ModelState P J M₀_mem W_set,
          ∑ SI_rest : Fin d → Finset (Fin k) × Finset (Fin k),
            (let x_tail := splitX.symm (y, x_rest)
             let SI_tail := splitSI.symm ((S₀, I₀), SI_rest)
             let x_full : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
               if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else x_tail ⟨t.val - n - 1, by omega⟩
             let SI_full : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
               if h : t.val < n then SI_pre ⟨t.val, h⟩ else SI_tail ⟨t.val - n, by omega⟩
             if ∀ (t : Fin (2 * R)), n ≤ t.val → ∀ i ∈ Pin t,
                 birthSlotVal γ₀ x_full SI_full (birthSlotEquiv J (Sum.inr (t, i))) =
                 birthSlotVal γ₀ x_full SI_full (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))) then
               ∏ s : Fin (d + 1),
                 let t : Fin (2 * R) := ⟨n + s.val, by omega⟩
                 ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                   (SI_tail s).1 (SI_tail s).2 (x_full t.castSucc) (x_full t.succ)‖
             else 0) ≤
          (if Disjoint (Pin t₀) I₀ ∧ (∀ i ∈ Pin t₀, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x_n.val.2.1 i) then
            ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y‖
           else 0) * ∏ s : Fin d, (Δ ^ (Pin ⟨n + 1 + s.val, by omega⟩).card * R_tot) := by
      intro S₀ I₀ y
      let x_pre' : Fin (n + 2) → ModelState P J M₀_mem W_set := Fin.snoc x_pre y
      let SI_pre' : Fin (n + 1) → Finset (Fin k) × Finset (Fin k) := Fin.snoc SI_pre (S₀, I₀)
      by_cases hok : Disjoint (Pin t₀) I₀ ∧ (∀ i ∈ Pin t₀, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x_n.val.2.1 i)
      · rw [ite_eq_left hok]
        have hih := ih (n + 1) (by omega) γ₀ x_pre' SI_pre'
        calc _ ≤ ∑ x_rest : Fin d → ModelState P J M₀_mem W_set,
              ∑ SI_rest : Fin d → Finset (Fin k) × Finset (Fin k),
                ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y‖ *
                  (let x_full' : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
                     if h : t.val ≤ n + 1 then x_pre' ⟨t.val, by omega⟩ else x_rest ⟨t.val - (n + 1) - 1, by omega⟩
                   let SI_full' : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
                     if h : t.val < n + 1 then SI_pre' ⟨t.val, h⟩ else SI_rest ⟨t.val - (n + 1), by omega⟩
                   if ∀ (t : Fin (2 * R)), n + 1 ≤ t.val → ∀ i ∈ Pin t,
                       birthSlotVal γ₀ x_full' SI_full' (birthSlotEquiv J (Sum.inr (t, i))) =
                       birthSlotVal γ₀ x_full' SI_full' (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))) then
                     ∏ s : Fin d,
                       let t : Fin (2 * R) := ⟨n + 1 + s.val, by omega⟩
                       ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                         (SI_rest s).1 (SI_rest s).2 (x_full' t.castSucc) (x_full' t.succ)‖
                   else 0) := by
              refine Finset.sum_le_sum fun x_rest _ => Finset.sum_le_sum fun SI_rest _ => ?_
              -- Match `x_full = x_full'` and `SI_full = SI_full'`, then peel step `0` of `∏ s : Fin (d + 1)`!
              have hx_eq : (fun t : Fin (2 * R + 1) =>
                  if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else splitX.symm (y, x_rest) ⟨t.val - n - 1, by omega⟩) =
                  (fun t : Fin (2 * R + 1) =>
                    if h : t.val ≤ n + 1 then x_pre' ⟨t.val, by omega⟩ else x_rest ⟨t.val - (n + 1) - 1, by omega⟩) := by
                funext t
                by_cases h1 : t.val ≤ n
                · have h2 : t.val ≤ n + 1 := by omega
                  rw [dite_eq_left h1, dite_eq_left h2]
                  dsimp only [x_pre']
                  have hc : (⟨t.val, by omega⟩ : Fin (n + 2)) = (⟨t.val, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
                  rw [hc, Fin.snoc_castSucc]
                · by_cases h2 : t.val ≤ n + 1
                  · have hteq : t.val = n + 1 := by omega
                    rw [dite_eq_right h1, dite_eq_left h2]
                    have h0 : (⟨t.val - n - 1, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp; omega)
                    have hL : (⟨t.val, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp [Fin.val_last]; omega)
                    rw [h0, hL]; dsimp only [splitX, x_pre']; simp
                  · rw [dite_eq_right h1, dite_eq_right h2]
                    have hs : (⟨t.val - n - 1, by omega⟩ : Fin (d + 1)) = (⟨t.val - (n + 1) - 1, by omega⟩ : Fin d).succ :=
                      Fin.ext (by simp; omega)
                    rw [hs]
                    dsimp only [splitX, Equiv.coe_fn_symm_mk]
                    exact Fin.cons_succ (α := fun _ => ModelState P J M₀_mem W_set) y x_rest _
              have hSI_eq : (fun t : Fin (2 * R) =>
                  if h : t.val < n then SI_pre ⟨t.val, h⟩ else splitSI.symm ((S₀, I₀), SI_rest) ⟨t.val - n, by omega⟩) =
                  (fun t : Fin (2 * R) =>
                    if h : t.val < n + 1 then SI_pre' ⟨t.val, h⟩ else SI_rest ⟨t.val - (n + 1), by omega⟩) := by
                funext t
                by_cases h1 : t.val < n
                · have h2 : t.val < n + 1 := by omega
                  rw [dite_eq_left h1, dite_eq_left h2]
                  dsimp only [SI_pre']
                  have hc : (⟨t.val, h2⟩ : Fin (n + 1)) = (⟨t.val, h1⟩ : Fin n).castSucc := Fin.ext rfl
                  rw [hc, Fin.snoc_castSucc]
                · by_cases h2 : t.val < n + 1
                  · have hteq : t.val = n := by omega
                    rw [dite_eq_right h1, dite_eq_left h2]
                    have h0 : (⟨t.val - n, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp; omega)
                    have hL : (⟨t.val, h2⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
                    rw [h0, hL]; dsimp only [splitSI, SI_pre']; simp
                  · rw [dite_eq_right h1, dite_eq_right h2]
                    have hs : (⟨t.val - n, by omega⟩ : Fin (d + 1)) = (⟨t.val - (n + 1), by omega⟩ : Fin d).succ :=
                      Fin.ext (by simp; omega)
                    rw [hs]
                    dsimp only [splitSI, Equiv.coe_fn_symm_mk]
                    exact Fin.cons_succ (α := fun _ => Finset (Fin k) × Finset (Fin k)) (S₀, I₀) SI_rest _
              dsimp only
              rw [hx_eq, hSI_eq]
              split_ifs with hc1 hc2
              · rw [Fin.prod_univ_succ]
                have h0_si : splitSI.symm ((S₀, I₀), SI_rest) 0 = (S₀, I₀) := by dsimp [splitSI]; simp
                have h0_x1 : (if h : (⟨n + 0, by omega⟩ : Fin (2 * R)).castSucc.val ≤ n + 1 then
                      x_pre' ⟨(⟨n + 0, by omega⟩ : Fin (2 * R)).castSucc.val, by omega⟩
                    else x_rest ⟨(⟨n + 0, by omega⟩ : Fin (2 * R)).castSucc.val - (n + 1) - 1, by omega⟩) = x_n := by
                  rw [dite_eq_left (by simp)]
                  dsimp only [x_pre', x_n]
                  have hc : (⟨(⟨n + 0, by omega⟩ : Fin (2 * R)).castSucc.val, by simp⟩ : Fin (n + 2)) =
                      (⟨n, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext (by simp)
                  rw [hc, Fin.snoc_castSucc]
                have h0_x2 : (if h : (⟨n + 0, by omega⟩ : Fin (2 * R)).succ.val ≤ n + 1 then
                      x_pre' ⟨(⟨n + 0, by omega⟩ : Fin (2 * R)).succ.val, by omega⟩
                    else x_rest ⟨(⟨n + 0, by omega⟩ : Fin (2 * R)).succ.val - (n + 1) - 1, by omega⟩) = y := by
                  rw [dite_eq_left (by simp)]
                  dsimp only [x_pre']
                  have hL : (⟨(⟨n + 0, by omega⟩ : Fin (2 * R)).succ.val, by simp⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
                    Fin.ext (by simp [Fin.val_last])
                  rw [hL, Fin.snoc_last]
                refine le_of_eq ?_
                have h0_val : (⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)) = ⟨n + 0, by omega⟩ := rfl
                rw [h0_si, h0_val, congrFun hx_eq _, congrFun hx_eq _, h0_x1, h0_x2]
                congr 1
                refine Finset.prod_congr rfl fun s _ => ?_
                have hsi : splitSI.symm ((S₀, I₀), SI_rest) s.succ = SI_rest s := by dsimp [splitSI]; simp
                have ht_eq : (⟨n + s.succ.val, by omega⟩ : Fin (2 * R)) = ⟨n + 1 + s.val, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hsi, ht_eq, congrFun hx_eq _, congrFun hx_eq _]
              · exfalso; exact hc2 fun t ht => hc1 t (by omega)
              · positivity
              · rw [mul_zero]
          _ = ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y‖ *
                (∑ x_rest : Fin d → ModelState P J M₀_mem W_set,
                  ∑ SI_rest : Fin d → Finset (Fin k) × Finset (Fin k), _) := by
                simp_rw [← Finset.mul_sum]
          _ ≤ ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y‖ *
                ∏ s : Fin d, (Δ ^ (Pin ⟨n + 1 + s.val, by omega⟩).card * R_tot) :=
                mul_le_mul_of_nonneg_left hih (norm_nonneg _)
      · -- `¬ hok`: every summand is `0`!
        rw [ite_eq_right hok, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun x_rest _ => Finset.sum_eq_zero fun SI_rest _ => ?_)
        dsimp only
        split_ifs with hcond
        · -- If `modelKernelBlock ... S₀ I₀ x_n y ≠ 0`, derive `hok` (contradiction)!
          rw [Fin.prod_univ_succ]
          by_cases hblk0 : modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y = 0
          · have h0_si : splitSI.symm ((S₀, I₀), SI_rest) 0 = (S₀, I₀) := by dsimp [splitSI]; simp
            have h0_x1 : (if h : (⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).castSucc.val ≤ n then
                  x_pre ⟨(⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).castSucc.val, by omega⟩
                else splitX.symm (y, x_rest) ⟨(⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).castSucc.val - n - 1, by omega⟩) = x_n := by
              rw [dite_eq_left (by simp)]; rfl
            have h0_x2 : (if h : (⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).succ.val ≤ n then
                  x_pre ⟨(⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).succ.val, by omega⟩
                else splitX.symm (y, x_rest) ⟨(⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).succ.val - n - 1, by omega⟩) = y := by
              rw [dite_eq_right (by simp)]
              have h0 : (⟨(⟨n + (0 : Fin (d + 1)).val, by omega⟩ : Fin (2 * R)).succ.val - n - 1, by simp⟩ : Fin (d + 1)) = 0 :=
                Fin.ext (by simp)
              rw [h0]; dsimp [splitX]; simp
            rw [h0_si, h0_x1, h0_x2, hblk0, norm_zero, zero_mul]
          · exfalso; apply hok
            rw [modelKernelBlock_eq_single] at hblk0
            have hstep_act : isActiveStep P x_n.val.2.1 y.val.2.1 := by
              by_contra hnot; exact hblk0 (ite_eq_right fun hc => hnot hc.2.2.1)
            -- Check `Disjoint (Pin t₀) I₀`!
            have hdisj : Disjoint (Pin t₀) I₀ := by
              rw [Finset.disjoint_left]
              intro i hiPin hiI₀
              have heq_i := hcond t₀ le_rfl i hiPin
              -- LHS is `-(1 + n * k + i)` while RHS is `birthSlotVal` at `v < Init + n*k` (strictly greater!).
              have hLHS : birthSlotVal γ₀
                  (fun t => if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else splitX.symm (y, x_rest) ⟨t.val - n - 1, by omega⟩)
                  (fun t => if h : t.val < n then SI_pre ⟨t.val, h⟩ else splitSI.symm ((S₀, I₀), SI_rest) ⟨t.val - n, by omega⟩)
                  (birthSlotEquiv J (Sum.inr (t₀, i))) = -(1 + ((n * k + i.val : ℕ) : ℤ)) := by
                unfold birthSlotVal
                simp only [Equiv.symm_apply_apply]
                have hSI0 : (if h : t₀.val < n then SI_pre ⟨t₀.val, h⟩ else
                    splitSI.symm ((S₀, I₀), SI_rest) ⟨t₀.val - n, by omega⟩) = (S₀, I₀) := by
                  rw [dite_eq_right (by dsimp [t₀]; omega)]
                  have h0 : (⟨t₀.val - n, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [t₀])
                  rw [h0]; dsimp [splitSI]; simp
                rw [hSI0, ite_eq_left hiI₀]
              have hRHS_gt : -(1 + ((n * k + i.val : ℕ) : ℤ)) <
                  birthSlotVal γ₀
                    (fun t => if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else splitX.symm (y, x_rest) ⟨t.val - n - 1, by omega⟩)
                    (fun t => if h : t.val < n then SI_pre ⟨t.val, h⟩ else splitSI.symm ((S₀, I₀), SI_rest) ⟨t.val - n, by omega⟩)
                    (cycMin σ (birthSlotEquiv J (Sum.inr (t₀, i)))) := by
                have hlt := hPin_strict t₀ i hiPin
                unfold birthSlotVal
                set v := cycMin σ (birthSlotEquiv J (Sum.inr (t₀, i)))
                cases hv : (birthSlotEquiv J).symm v with
                | inl ir => dsimp only; omega
                | inr t'i' =>
                  dsimp only
                  rcases t'i' with ⟨t', i'⟩
                  dsimp only
                  have hv_eq : v = birthSlotEquiv J (Sum.inr (t', i')) := by rw [← hv, Equiv.apply_symm_apply]
                  have hidx : v.val = initSlotCount J + t'.val * k + i'.val := by rw [hv_eq, birthSlotEquiv_val]; rfl
                  have hlt_nk : t'.val * k + i'.val < n * k := by dsimp only [t₀] at hlt; omega
                  split_ifs <;> omega
              linarith
            refine ⟨hdisj, fun i hiPin => ?_⟩
            have hi_notI : i ∉ I₀ := Finset.disjoint_left.mp hdisj hiPin
            have heq_i := hcond t₀ le_rfl i hiPin
            rw [hval_pre (splitX.symm (y, x_rest)) (splitSI.symm ((S₀, I₀), SI_rest)) i hiPin] at heq_i
            have hLHS : birthSlotVal γ₀
                (fun t => if h : t.val ≤ n then x_pre ⟨t.val, by omega⟩ else splitX.symm (y, x_rest) ⟨t.val - n - 1, by omega⟩)
                (fun t => if h : t.val < n then SI_pre ⟨t.val, h⟩ else splitSI.symm ((S₀, I₀), SI_rest) ⟨t.val - n, by omega⟩)
                (birthSlotEquiv J (Sum.inr (t₀, i))) = (enteredPrime (x_n.val.2.1 i) (y.val.2.1 i) : ℤ) := by
              unfold birthSlotVal
              simp only [Equiv.symm_apply_apply]
              have hSI0 : (if h : t₀.val < n then SI_pre ⟨t₀.val, h⟩ else
                  splitSI.symm ((S₀, I₀), SI_rest) ⟨t₀.val - n, by omega⟩) = (S₀, I₀) := by
                rw [dite_eq_right (by dsimp [t₀]; omega)]
                have h0 : (⟨t₀.val - n, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [t₀])
                rw [h0]; dsimp [splitSI]; simp
              have hx0 : (if h : t₀.castSucc.val ≤ n then x_pre ⟨t₀.castSucc.val, by omega⟩ else
                  splitX.symm (y, x_rest) ⟨t₀.castSucc.val - n - 1, by omega⟩) = x_n := by
                rw [dite_eq_left (by simp [t₀])]; rfl
              have hx1 : (if h : t₀.succ.val ≤ n then x_pre ⟨t₀.succ.val, by omega⟩ else
                  splitX.symm (y, x_rest) ⟨t₀.succ.val - n - 1, by omega⟩) = y := by
                rw [dite_eq_right (by simp [t₀])]
                have h0 : (⟨t₀.succ.val - n - 1, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [t₀])
                rw [h0]; dsimp [splitX]; simp
              rw [hSI0, ite_eq_right hi_notI, hx0, hx1]
            rw [hLHS] at heq_i
            have hp_eq : p_pin i = enteredPrime (x_n.val.2.1 i) (y.val.2.1 i) := by
              dsimp only [p_pin]; rw [← heq_i]; simp
            rw [hp_eq]
            have ha_mem_y : enteredPrime (x_n.val.2.1 i) (y.val.2.1 i) ∈ y.val.2.1 i := by
              have hmem := Finset.mem_insert_self (enteredPrime (x_n.val.2.1 i) (y.val.2.1 i))
                ((x_n.val.2.1 i).erase (leftPrime (x_n.val.2.1 i) (y.val.2.1 i)))
              rwa [← (hstep_act i).2.2] at hmem
            have ha_not_x : enteredPrime (x_n.val.2.1 i) (y.val.2.1 i) ∉ x_n.val.2.1 i :=
              (Finset.mem_sdiff.mp (hstep_act i).2.1).2
            exact ⟨ha_mem_y, ha_not_x⟩
        · rfl
    -- Sum `hper_step` over `S₀, I₀, y`, pull out the `Fin d` product, and apply `hstep_pin`!
    calc _ ≤ ∑ S₀ : Finset (Fin k), ∑ I₀ : Finset (Fin k), ∑ y : ModelState P J M₀_mem W_set,
            (if Disjoint (Pin t₀) I₀ ∧ (∀ i ∈ Pin t₀, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x_n.val.2.1 i) then
              ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y‖
             else 0) * ∏ s : Fin d, (Δ ^ (Pin ⟨n + 1 + s.val, by omega⟩).card * R_tot) :=
          Finset.sum_le_sum fun S₀ _ => Finset.sum_le_sum fun I₀ _ => Finset.sum_le_sum fun y _ => hper_step S₀ I₀ y
      _ = (∑ S₀ : Finset (Fin k), ∑ I₀ ∈ Finset.univ.filter (fun I₀ => Disjoint (Pin t₀) I₀),
            ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
                ∀ i ∈ Pin t₀, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x_n.val.2.1 i),
              ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S₀ I₀ x_n y‖) *
            ∏ s : Fin d, (Δ ^ (Pin ⟨n + 1 + s.val, by omega⟩).card * R_tot) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S₀ _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter (s := Finset.univ) (p := fun I₀ => Disjoint (Pin t₀) I₀)]
          refine Finset.sum_congr rfl fun I₀ _ => ?_
          by_cases hI : Disjoint (Pin t₀) I₀
          · rw [ite_eq_left hI, Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : ∀ i ∈ Pin t₀, p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x_n.val.2.1 i <;> simp [hI, hy]
          · rw [ite_eq_right hI]
            exact Finset.sum_eq_zero fun y _ => by simp [hI]
      _ ≤ (Δ ^ (Pin t₀).card * R_tot) * ∏ s : Fin d, (Δ ^ (Pin ⟨n + 1 + s.val, by omega⟩).card * R_tot) :=
          mul_le_mul_of_nonneg_right (hstep_pin (Pin t₀) p_pin x_n)
            (Finset.prod_nonneg fun _ _ => mul_nonneg (pow_nonneg hΔ_nn _) hR_nn)
      _ = ∏ s : Fin (d + 1), (Δ ^ (Pin ⟨n + s.val, by omega⟩).card * R_tot) := by
          rw [Fin.prod_univ_succ]
          congr 1
          refine Finset.prod_congr rfl fun s _ => ?_
          have ht : (⟨n + 1 + s.val, by omega⟩ : Fin (2 * R)) = ⟨n + s.succ.val, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [ht]

/-- **High-Rank Möbius Collapse Bound (valid for ALL `σ`)**:
combining `card_not_cycMin_eq_permRank`, `high_rank_tail_bound`, and `modelKernelBlock_pinned_row_sum_le`
gives `‖mobiusTermC σ‖ ≤ Δ ^ (permRank σ) * M_crude ^ (2 * R)`. -/
theorem mobius_term_high_rank_bound {k R : ℕ}
    {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {M₀_mem : ℕ} {W_set : Finset Vec2}
    {V_i lam : Fin k → ℝ} {V_min V_max L_val A₀ Y D rTilde C_psi Δ : ℝ}
    {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ}
    (hV_min : 0 < V_min) (hV_mm : V_min ≤ V_max)
    (hV_lo : ∀ i, V_min ≤ V_i i) (_hV_hi : ∀ i, V_i i ≤ V_max)
    (hVi_eq : ∀ i, V_i i = ∑ p ∈ P i, (1 : ℝ) / (p : ℝ))
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 1 ≤ Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hD : 0 < D) (hC_psi : 0 ≤ C_psi) (hM_pos : 1 ≤ M₀_mem)
    (hΔ_nn : 0 ≤ Δ) (hΔ : ∀ i, ∀ p ∈ P i, primeWeight (V_i i) p ≤ Δ)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1)
    (hψ_supp : ∀ x : ℝ, C_psi < |x| → ψ₁ x = 0)
    (hη_bdd : ∀ a, |η_Y a| ≤ 1)
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16)
    (σ : Equiv.Perm (Fin (totalBirthSlots k R J))) :
    let C_V : ℝ := (max V_max V_min⁻¹) ^ k
    let M_crude : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
      (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))
    ‖mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ‖ ≤
      Δ ^ permRank σ * M_crude ^ (2 * R) := by
  intro C_V M_crude
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hCV_ge1 : 1 ≤ C_V := by
    have hbase : 1 ≤ max V_max V_min⁻¹ := by
      rcases le_total 1 V_max with h | h
      · exact h.trans (le_max_left _ _)
      · exact ((one_le_inv₀ hV_min).mpr (hV_mm.trans h)).trans (le_max_right _ _)
    exact one_le_pow₀ hbase
  have hsqrtCV : 1 ≤ Real.sqrt C_V := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCV_ge1
  have hMc_nn : 0 ≤ M_crude := by dsimp only [M_crude, C_V]; positivity
  -- Helper: `∀ u, f (σ u) = f u → f u = f (cycMin σ u)`.
  have hfix_min : ∀ {f : Fin (totalBirthSlots k R J) → ℤ}, (∀ u, f (σ u) = f u) →
      ∀ u, f u = f (cycMin σ u) := by
    intro f hfix u
    obtain ⟨m, hm⟩ := cycMin_sameCycle σ u
    have hzpow : ∀ n : ℤ, ∀ z, f ((σ ^ n) z) = f z := by
      intro n
      induction n using Int.induction_on with
      | zero => intro z; simp
      | succ j ih =>
        intro z
        rw [show (j : ℤ) + 1 = 1 + (j : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply, hfix]
        exact ih z
      | pred j ih =>
        intro z
        have hinv : ∀ w, f (σ⁻¹ w) = f w := fun w => by simpa using (hfix (σ⁻¹ w)).symm
        rw [show -(j : ℤ) - 1 = (-1 : ℤ) + (-(j : ℤ)) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv]
        exact ih z
    rw [← hm, hzpow m u]
  let Pin : Fin (2 * R) → Finset (Fin k) := fun t =>
    Finset.univ.filter fun i : Fin k =>
      cycMin σ (birthSlotEquiv J (Sum.inr (t, i))) ≠ birthSlotEquiv J (Sum.inr (t, i))
  -- Check whether any `Init` slot is non-minimal OR any `Step (t, i)` collides within the same step `t`.
  by_cases hclean :
      (∀ ir : (i : Fin k) × Fin (J i + 1),
        cycMin σ (birthSlotEquiv J (Sum.inl ir)) = birthSlotEquiv J (Sum.inl ir)) ∧
      (∀ (t : Fin (2 * R)) (i : Fin k), i ∈ Pin t →
        (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))).val < initSlotCount J + t.val * k)
  · -- Clean case: `∑ t, (Pin t).card = permRank σ` and every pinned slot looks strictly backwards in time!
    have hsum_Pin : ∑ t : Fin (2 * R), (Pin t).card = permRank σ := by
      rw [← card_not_cycMin_eq_permRank σ]
      have hcard_eq : (Finset.univ.filter fun p : Fin (2 * R) × Fin k =>
            cycMin σ (birthSlotEquiv J (Sum.inr p)) ≠ birthSlotEquiv J (Sum.inr p)).card =
          (Finset.univ.filter fun u : Fin (totalBirthSlots k R J) => cycMin σ u ≠ u).card := by
        refine Finset.card_bij (fun p _ => birthSlotEquiv J (Sum.inr p))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Sum.inr.inj ((birthSlotEquiv J).injective h))
          (fun u hu => ?_)
        have hu_ne : cycMin σ u ≠ u := (Finset.mem_filter.mp hu).2
        cases h : (birthSlotEquiv J).symm u with
        | inl ir =>
          have hueq : u = birthSlotEquiv J (Sum.inl ir) := by rw [← h, Equiv.apply_symm_apply]
          exact absurd (hueq ▸ hclean.1 ir) hu_ne
        | inr p =>
          have hueq : u = birthSlotEquiv J (Sum.inr p) := by rw [← h, Equiv.apply_symm_apply]
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hueq ▸ hu_ne⟩, hueq.symm⟩
      rw [← hcard_eq, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => by simp [Pin, Finset.card_filter]
    -- Verify single-step pinned row-sum bound `hstep_pin` with `R_tot = M_crude`.
    have hstep_pin : ∀ (Pin' : Finset (Fin k)) (p_pin : Fin k → ℕ) (x : ModelState P J M₀_mem W_set),
        ∑ S : Finset (Fin k), ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin k) => Disjoint Pin' I),
          ∑ y ∈ Finset.univ.filter (fun y : ModelState P J M₀_mem W_set =>
              ∀ i ∈ Pin', p_pin i ∈ y.val.2.1 i ∧ p_pin i ∉ x.val.2.1 i),
            ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1) S I x y‖ ≤
          Δ ^ Pin'.card * M_crude := by
      intro Pin' p_pin x
      let R_blk : ℝ := (max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
        (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))
      have hR_nn : 0 ≤ R_blk := by dsimp only [R_blk]; positivity
      have hsub_card : ((Finset.univ.filter (fun I : Finset (Fin k) => Disjoint Pin' I)).card : ℝ) ≤ (2 : ℝ) ^ k := by
        have hnat : (Finset.univ.filter (fun I : Finset (Fin k) => Disjoint Pin' I)).card ≤ 2 ^ k := by
          calc _ ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = 2 ^ k := by simp [Fintype.card_finset]
        exact_mod_cast hnat
      calc _ ≤ ∑ _S : Finset (Fin k), ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin k) => Disjoint Pin' I),
              (Δ ^ Pin'.card * R_blk) :=
            Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun I hI =>
              modelKernelBlock_pinned_row_sum_le (lam := lam) hV_min hV_lo hVi_eq hL hA₀ hY hsep hD hC_psi hM_pos
                hΔ_nn hΔ hψ_bdd hψ_supp hη_bdd (fun _ _ => norm_one) hP_prime hW_prim S I Pin'
                (Finset.mem_filter.mp hI).2 p_pin x
        _ = (2 : ℝ) ^ k * (((Finset.univ.filter (fun I : Finset (Fin k) => Disjoint Pin' I)).card : ℝ) *
              (Δ ^ Pin'.card * R_blk)) := by
            simp [Finset.sum_const, Fintype.card_finset]
        _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (Δ ^ Pin'.card * R_blk)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub_card (mul_nonneg (pow_nonneg hΔ_nn _) hR_nn))
              (by positivity)
        _ = Δ ^ Pin'.card * ((4 : ℝ) ^ k * R_blk) := by
            have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            calc (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (Δ ^ Pin'.card * R_blk))
                = Δ ^ Pin'.card * (((2 : ℝ) ^ k * (2 : ℝ) ^ k) * R_blk) := by ring
              _ = Δ ^ Pin'.card * ((4 : ℝ) ^ k * R_blk) := by rw [h4]
        _ ≤ Δ ^ Pin'.card * M_crude := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΔ_nn _)
            have hMc_eq : M_crude = Real.sqrt C_V * ((4 : ℝ) ^ k * R_blk) := by dsimp only [M_crude, R_blk]; ring
            rw [hMc_eq]
            exact le_mul_of_one_le_left (by positivity) hsqrtCV
    -- Apply triangle inequality, split `x_seq = Fin.cons x₀ x_tail`, and apply `high_rank_tail_bound` at `n = 0`!
    let split0 : (Fin (2 * R + 1) → ModelState P J M₀_mem W_set) ≃
        ModelState P J M₀_mem W_set × (Fin (2 * R) → ModelState P J M₀_mem W_set) :=
      { toFun := fun f => (f 0, fun s => f s.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun s => by cases s using Fin.cases <;> simp
        right_inv := fun p => Prod.ext (by simp) (funext fun s => by simp) }
    have hsign1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rw [Complex.norm_intCast]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hfac_pos : (0 : ℝ) < ((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos (J i + 1)
    have hbase_le : ∑ x₀ ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set =>
          x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅)), modelMeasure V_i x₀ ≤ 1 := by
      let φe : ModelState P J M₀_mem W_set → ℂ := fun x =>
        if x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅) then 1 else 0
      have h1 := basepoint_vec_weightedNormSq_le_one hV_pos hVi_eq hP_prime (φ := φe)
        (fun x => by dsimp only [φe]; split_ifs <;> simp)
      have heq : weightedNormSq (modelMeasure V_i) φe =
          ∑ x₀ ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set =>
            x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅)), modelMeasure V_i x₀ := by
        unfold weightedNormSq
        have hrew : ∑ s : ModelState P J M₀_mem W_set, modelMeasure V_i s * ‖φe s‖ ^ 2 =
            ∑ s : ModelState P J M₀_mem W_set,
              if s.val.1 = (1, 0) ∧ s.val.2.2 = (fun _ => ∅) then modelMeasure V_i s else 0 :=
          Finset.sum_congr rfl fun x _ => by dsimp only [φe]; split_ifs <;> simp
        rw [hrew, ← Finset.sum_filter]
      linarith
    have htail_val : (∏ s : Fin (2 * R), (Δ ^ (Pin ⟨0 + s.val, by omega⟩).card * M_crude)) =
        Δ ^ permRank σ * M_crude ^ (2 * R) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hrew : (∏ s : Fin (2 * R), Δ ^ (Pin ⟨0 + s.val, by omega⟩).card) =
          ∏ s : Fin (2 * R), Δ ^ (Pin s).card :=
        Finset.prod_congr rfl fun s _ => by
          have hs : (⟨0 + s.val, by omega⟩ : Fin (2 * R)) = s := Fin.ext (by dsimp; omega)
          rw [hs]
      rw [hrew, Finset.prod_pow_eq_pow_sum, hsum_Pin]
    unfold mobiusTermC
    rw [norm_mul, hsign1, one_mul, ← Equiv.sum_comp split0.symm, Fintype.sum_prod_type]
    have htri :
        ‖∑ x₀ : ModelState P J M₀_mem W_set, ∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
          ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
            (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
              ∑ γ₀ ∈ orderedTupleFinset J (split0.symm (x₀, x_tail) 0).val.2.1,
                if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                    birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                  modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI
                else 0‖ ≤
        ∑ x₀ ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set =>
            x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅)),
          modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R)) := by
      calc _ ≤ ∑ x₀ : ModelState P J M₀_mem W_set,
            if x₀.val.1 = (1, 0) ∧ x₀.val.2.2 = (fun _ => ∅) then
              modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R))
            else 0 := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x₀ _ => ?_)
              by_cases hx₀ : x₀.val.1 = (1, 0) ∧ x₀.val.2.2 = (fun _ => ∅)
              · rw [ite_eq_left hx₀]
                have hper_γ : ∀ γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                    ∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
                      ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                        (if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                            birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                          ‖modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI‖
                         else 0) ≤
                      modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R)) := by
                  intro γ₀ _
                  have hht := high_rank_tail_bound hΔ_nn hMc_nn hstep_pin σ Pin
                    (fun t i => by simp [Pin]) hclean.2 (2 * R) 0 (zero_add (2 * R)) γ₀
                    (fun _ => x₀) Fin.elim0
                  rw [htail_val] at hht
                  calc _ ≤ ∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
                        ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                          modelMeasure V_i x₀ *
                            (let x_full : Fin (2 * R + 1) → ModelState P J M₀_mem W_set := fun t =>
                               if h : t.val ≤ 0 then x₀ else x_tail ⟨t.val - 0 - 1, by omega⟩
                             let SI_full : Fin (2 * R) → Finset (Fin k) × Finset (Fin k) := fun t =>
                               if h : t.val < 0 then Fin.elim0 ⟨t.val, h⟩ else SI ⟨t.val - 0, by omega⟩
                             if ∀ (t : Fin (2 * R)), 0 ≤ t.val → ∀ i ∈ Pin t,
                                 birthSlotVal γ₀ x_full SI_full (birthSlotEquiv J (Sum.inr (t, i))) =
                                 birthSlotVal γ₀ x_full SI_full (cycMin σ (birthSlotEquiv J (Sum.inr (t, i)))) then
                               ∏ s : Fin (2 * R),
                                 let t : Fin (2 * R) := ⟨0 + s.val, by omega⟩
                                 ‖modelKernelBlock V_i lam Y D rTilde η_Y (H_min L_val A₀ Y ψ₁) (fun _ _ => 1)
                                   (SI s).1 (SI s).2 (x_full t.castSucc) (x_full t.succ)‖
                             else 0) := by
                        refine Finset.sum_le_sum fun x_tail _ => Finset.sum_le_sum fun SI _ => ?_
                        have hxf : (fun t : Fin (2 * R + 1) =>
                            if h : t.val ≤ 0 then x₀ else x_tail ⟨t.val - 0 - 1, by omega⟩) =
                            split0.symm (x₀, x_tail) := by
                          funext t
                          cases t using Fin.cases with
                          | zero => simp [split0]
                          | succ s =>
                            rw [dite_eq_right (by simp)]
                            have hs : (⟨s.succ.val - 0 - 1, by simp⟩ : Fin (2 * R)) = s := Fin.ext (by simp)
                            rw [hs]; simp [split0]
                        have hSIf : (fun t : Fin (2 * R) =>
                            if h : t.val < 0 then Fin.elim0 ⟨t.val, h⟩ else SI ⟨t.val - 0, by omega⟩) = SI := by
                          funext t; rw [dite_eq_right (Nat.not_lt_zero t.val)]
                          exact congrArg SI (Fin.ext (by simp))
                        dsimp only
                        rw [hxf, hSIf]
                        split_ifs with h1 h2
                        · unfold modelTrajWeight
                          split_ifs with hend
                          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                              abs_of_pos (modelMeasure_pos hV_pos _), norm_prod]
                            have h0 : split0.symm (x₀, x_tail) 0 = x₀ := by simp [split0]
                            rw [h0]
                            refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun s _ => ?_))
                            have hs : (⟨0 + s.val, by omega⟩ : Fin (2 * R)) = s := Fin.ext (by simp)
                            rw [hs, congrFun hxf s.castSucc, congrFun hxf s.succ]
                          · rw [norm_zero]; exact mul_nonneg (modelMeasure_pos hV_pos _).le
                              (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                        · exfalso; exact h2 fun t _ i _ => hfix_min h1 (birthSlotEquiv J (Sum.inr (t, i)))
                        · exact mul_nonneg (modelMeasure_pos hV_pos _).le
                            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                        · rw [mul_zero]
                    _ = modelMeasure V_i x₀ * _ := by simp_rw [← Finset.mul_sum]
                    _ ≤ modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R)) :=
                        mul_le_mul_of_nonneg_left hht (modelMeasure_pos hV_pos x₀).le
                have h0_eq : ∀ x_tail, (split0.symm (x₀, x_tail) 0) = x₀ := fun _ => by simp [split0]
                simp_rw [h0_eq]
                calc ‖∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
                      ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                        (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
                          ∑ γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                            if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                                birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                              modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI
                            else 0‖
                    ≤ ∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
                        ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                          (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℝ)⁻¹) *
                            ∑ γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                              if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                                  birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                                ‖modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI‖
                              else 0 := by
                        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x_tail _ =>
                          (norm_sum_le _ _).trans (Finset.sum_le_sum fun SI _ => ?_))
                        rw [norm_mul, norm_inv, Complex.norm_natCast]
                        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₀ _ => ?_))
                          (inv_nonneg.mpr hfac_pos.le)
                        split_ifs <;> simp
                  _ = (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℝ)⁻¹) *
                        ∑ γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                          ∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
                            ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                              if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                                  birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                                ‖modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI‖
                              else 0 := by
                        simp_rw [← Finset.mul_sum]
                        congr 1
                        have hsw : ∀ x_tail, ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                              ∑ γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                                (if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                                    birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                                  ‖modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI‖
                                 else 0) =
                            ∑ γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                              ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                                (if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                                    birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                                  ‖modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI‖
                                 else 0) := fun _ => Finset.sum_comm
                        simp_rw [hsw]
                        exact Finset.sum_comm
                  _ ≤ (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℝ)⁻¹) *
                        ∑ _γ₀ ∈ orderedTupleFinset J x₀.val.2.1,
                          (modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R))) :=
                        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_γ) (inv_nonneg.mpr hfac_pos.le)
                  _ = modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R)) := by
                        rw [Finset.sum_const, nsmul_eq_mul,
                          card_orderedTupleFinset J (fun i => ((modelState_props x₀).2.1 i).2),
                          ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
              · rw [ite_eq_right hx₀]
                have h0 : ∑ x_tail : Fin (2 * R) → ModelState P J M₀_mem W_set,
                      ∑ SI : Fin (2 * R) → Finset (Fin k) × Finset (Fin k),
                        (((∏ i : Fin k, (J i + 1).factorial : ℕ) : ℂ)⁻¹) *
                          ∑ γ₀ ∈ orderedTupleFinset J (split0.symm (x₀, x_tail) 0).val.2.1,
                            (if ∀ u, birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI (σ u) =
                                birthSlotVal γ₀ (split0.symm (x₀, x_tail)) SI u then
                              modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ (split0.symm (x₀, x_tail)) SI
                             else 0) = 0 :=
                  Finset.sum_eq_zero fun x_tail _ => Finset.sum_eq_zero fun SI _ => by
                    rw [Finset.sum_eq_zero, mul_zero]
                    intro γ₀ _; split_ifs
                    · unfold modelTrajWeight
                      have hnot : ¬ ((split0.symm (x₀, x_tail) 0).val.1 = (1, 0) ∧
                          (split0.symm (x₀, x_tail) 0).val.2.2 = (fun _ => ∅) ∧
                          (split0.symm (x₀, x_tail) (Fin.last (2 * R))).val.1 = (1, 0) ∧
                          (split0.symm (x₀, x_tail) (Fin.last (2 * R))).val.2.2 = (fun _ => ∅)) := by
                        have h0 : split0.symm (x₀, x_tail) 0 = x₀ := by simp [split0]
                        rw [h0]; exact fun h => hx₀ ⟨h.1, h.2.1⟩
                      exact ite_eq_right hnot
                    · rfl
                rw [h0, norm_zero]
        _ = _ := (Finset.sum_filter _ _).symm
    calc _ ≤ ∑ x₀ ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set =>
              x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅)),
            modelMeasure V_i x₀ * (Δ ^ permRank σ * M_crude ^ (2 * R)) := htri
      _ = (∑ x₀ ∈ Finset.univ.filter (fun x : ModelState P J M₀_mem W_set =>
              x.val.1 = (1, 0) ∧ x.val.2.2 = (fun _ => ∅)), modelMeasure V_i x₀) *
            (Δ ^ permRank σ * M_crude ^ (2 * R)) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (Δ ^ permRank σ * M_crude ^ (2 * R)) :=
            mul_le_mul_of_nonneg_right hbase_le (mul_nonneg (pow_nonneg hΔ_nn _) (pow_nonneg hMc_nn _))
      _ = Δ ^ permRank σ * M_crude ^ (2 * R) := one_mul _
  · -- Degenerate case: every valid trajectory violates `∀ u, f (σ u) = f u`, so `mobiusTermC σ = 0`!
    have hzero : mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ = 0 := by
      unfold mobiusTermC
      rw [Finset.sum_eq_zero, mul_zero]
      intro x_seq _
      refine Finset.sum_eq_zero fun SI _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro γ₀ hγ₀
      split_ifs with hfix
      · by_cases hnz : modelTrajWeight V_i lam L_val A₀ Y D rTilde η_Y ψ₁ x_seq SI = 0
        · exact hnz
        · exfalso; apply hclean
          have hstep_act : ∀ t : Fin (2 * R), isActiveStep P (x_seq t.castSucc).val.2.1 (x_seq t.succ).val.2.1 := by
            intro t
            unfold modelTrajWeight at hnz
            have hend : (x_seq 0).val.1 = (1, 0) ∧ (x_seq 0).val.2.2 = (fun _ => ∅) ∧
                (x_seq (Fin.last (2 * R))).val.1 = (1, 0) ∧ (x_seq (Fin.last (2 * R))).val.2.2 = (fun _ => ∅) := by
              by_contra h; exact hnz (ite_eq_right h)
            rw [ite_eq_left hend] at hnz
            have htnz := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hnz).2 t (Finset.mem_univ t)
            rw [modelKernelBlock_eq_single] at htnz
            by_contra hnot; exact htnz (ite_eq_right fun hc => hnot hc.2.2.1)
          refine ⟨fun ir => ?_, fun t i hi => ?_⟩
          · by_contra hne
            set u := birthSlotEquiv J (Sum.inl ir)
            set v := cycMin σ u
            have hv_lt : v.val < u.val := lt_of_le_of_ne (cycMin_le σ u) (fun h => hne (Fin.ext h))
            have hu_lt : u.val < initSlotCount J := by
              rw [birthSlotEquiv_val]; exact birthSlotIdx_inl_lt_init J ir
            have hv_inl : ∃ ir', (birthSlotEquiv J).symm v = Sum.inl ir' := by
              cases h : (birthSlotEquiv J).symm v with
              | inl ir' => exact ⟨ir', rfl⟩
              | inr ti' =>
                have hveq : v = birthSlotEquiv J (Sum.inr ti') := by rw [← h, Equiv.apply_symm_apply]
                have hidx : v.val = initSlotCount J + ti'.1.val * k + ti'.2.val := by rw [hveq, birthSlotEquiv_val]; rfl
                omega
            obtain ⟨⟨i', r'⟩, hir'⟩ := hv_inl
            have hval := hfix_min hfix u
            unfold birthSlotVal at hval
            rw [Equiv.symm_apply_apply, hir'] at hval
            have hnat : γ₀ ir.1 ir.2 = γ₀ i' r' := Int.ofNat.inj hval
            have hi_eq : ir.1 = i' := by
              by_contra hne_i
              exact Finset.disjoint_left.mp (hP_disj ir.1 i' hne_i)
                (((modelState_props (x_seq 0)).2.1 ir.1).1
                  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hγ₀ ir.1)).1 ir.2))
                (hnat ▸ ((modelState_props (x_seq 0)).2.1 i').1
                  (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hγ₀ i')).1 r'))
            rcases ir with ⟨i₁, r₁⟩; dsimp only at hi_eq hnat; subst hi_eq
            have hr_eq : r₁ = r' :=
              (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hγ₀ i₁)).2 hnat
            subst hr_eq
            apply hne
            have : v = u := (birthSlotEquiv J).symm.injective (by rw [hir', Equiv.symm_apply_apply])
            exact this
          · by_contra hge
            push Not at hge
            set u := birthSlotEquiv J (Sum.inr (t, i))
            set v := cycMin σ u
            have hne : v ≠ u := (Finset.mem_filter.mp hi).2
            have hv_lt : v.val < u.val := lt_of_le_of_ne (cycMin_le σ u) (fun h => hne (Fin.ext h))
            have hu_val : u.val = initSlotCount J + t.val * k + i.val := by rw [birthSlotEquiv_val]; rfl
            have hv_inr : ∃ i' : Fin k, (birthSlotEquiv J).symm v = Sum.inr (t, i') ∧ i'.val < i.val := by
              cases h : (birthSlotEquiv J).symm v with
              | inl ir' =>
                have hveq : v = birthSlotEquiv J (Sum.inl ir') := by rw [← h, Equiv.apply_symm_apply]
                have h1 := birthSlotIdx_inl_lt_init (R := R) J ir'
                rw [← birthSlotEquiv_val, ← hveq] at h1; omega
              | inr t'i' =>
                rcases t'i' with ⟨t', i'⟩
                have hveq : v = birthSlotEquiv J (Sum.inr (t', i')) := by rw [← h, Equiv.apply_symm_apply]
                have hidx : v.val = initSlotCount J + t'.val * k + i'.val := by rw [hveq, birthSlotEquiv_val]; rfl
                have ht_eq : t' = t := Fin.ext (by
                  have hi1 := i.isLt; have hi2 := i'.isLt
                  by_contra hnt
                  rcases lt_or_gt_of_ne hnt with hlt' | hgt'
                  · have : (t'.val + 1) * k ≤ t.val * k := Nat.mul_le_mul_right k (by omega)
                    rw [add_mul, one_mul] at this; omega
                  · have : (t.val + 1) * k ≤ t'.val * k := Nat.mul_le_mul_right k (by omega)
                    rw [add_mul, one_mul] at this; omega)
                subst ht_eq
                exact ⟨i', rfl, by omega⟩
            obtain ⟨i', hv_eq, hi'_lt⟩ := hv_inr
            have hval := hfix_min hfix u
            unfold birthSlotVal at hval
            rw [Equiv.symm_apply_apply, hv_eq] at hval
            dsimp only at hval
            have hpos_i : (0 : ℤ) < (enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) : ℤ) := by
              exact_mod_cast (hP_prime i _ (Finset.mem_sdiff.mp (hstep_act t i).2.1).1).pos
            have hpos_i' : (0 : ℤ) < (enteredPrime ((x_seq t.castSucc).val.2.1 i') ((x_seq t.succ).val.2.1 i') : ℤ) := by
              exact_mod_cast (hP_prime i' _ (Finset.mem_sdiff.mp (hstep_act t i').2.1).1).pos
            by_cases hI : i ∈ (SI t).2 <;> by_cases hI' : i' ∈ (SI t).2
            · rw [ite_eq_left hI, ite_eq_left hI'] at hval; omega
            · rw [ite_eq_left hI, ite_eq_right hI'] at hval; omega
            · rw [ite_eq_right hI, ite_eq_left hI'] at hval; omega
            · rw [ite_eq_right hI, ite_eq_right hI'] at hval
              have hnat : enteredPrime ((x_seq t.castSucc).val.2.1 i) ((x_seq t.succ).val.2.1 i) =
                  enteredPrime ((x_seq t.castSucc).val.2.1 i') ((x_seq t.succ).val.2.1 i') := Int.ofNat.inj hval
              exact Finset.disjoint_left.mp (hP_disj i i' (fun h => by subst h; omega))
                (Finset.mem_sdiff.mp (hstep_act t i).2.1).1
                (hnat ▸ (Finset.mem_sdiff.mp (hstep_act t i').2.1).1)
      · rfl
    rw [hzero, norm_zero]
    exact mul_nonneg (pow_nonneg hΔ_nn _) (pow_nonneg hMc_nn _)

/-! ### 3B.6 Complete Continuous Model Moment Bound (`‖contModelMoment‖ ≤ L ^ (-2 R E₀)`) -/

/-- **Complete Continuous Prime-Lifetime Model Moment Bound (`final-paper.md` Proposition 3.3, Model Part)**:
for arbitrary `k ≥ 1`, heterogeneous shims `J : Fin k → ℕ` with `E₀ < E₁ < (∑ j_i - ρ)/2`,
and ANY `R ≥ 1` with `(R : ℝ) ≤ L^ρ` and `∑_i (J i + 1) ≤ k * L^ρ`,
for all sufficiently large `L ≥ L₀` (independent of `R, J, P, W_set, D, s, r̃`),
`‖contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁‖ ≤ L_val ^ (-(2 * (R : ℝ) * E₀))`! -/
theorem continuous_model_moment_bound (k : ℕ) (hk : 1 ≤ k) (j_exp : Fin k → ℝ)
    {V_min V_max α β ρ A₀ E₀ E₁ C_psi C_log C_F : ℝ}
    (hV_min : 0 < V_min) (hV_mm : V_min ≤ V_max)
    (hα : 0 < α) (hβ : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hE₀ : 0 < E₀) (hE₀₁ : E₀ < E₁)
    (hA₀_pos : 0 < A₀) (hA₀ : E₁ + β < A₀)
    (hlink : E₁ < ((∑ i : Fin k, j_exp i) - ρ) / 2)
    (hC_psi : 1 ≤ C_psi) (hC_log : 1 ≤ C_log) (hCF_pos : 0 < C_F) :
    ∃ L₀ : ℝ, 4 ≤ L₀ ∧
      ∀ {R : ℕ} {P : Fin k → Finset ℕ} {J : Fin k → ℕ} {W_set : Finset Vec2}
        {V_i lam : Fin k → ℝ} {L_val Y D s rTilde lam₁ p_min : ℝ}
        {η_Y : ℕ → ℝ} {ψ₁ : ℝ → ℝ},
        L₀ ≤ L_val →
        1 ≤ R → (R : ℝ) ≤ L_val ^ ρ →
        (∑ i : Fin k, ((J i + 1 : ℕ) : ℝ)) ≤ (k : ℝ) * L_val ^ ρ →
        Real.exp (L_val ^ α) ≤ Y →
        16 ≤ Y → 4 * L_val ^ (3 * A₀) < Y → L_val ^ A₀ ≤ Y →
        1 + Real.log Y ≤ C_log * L_val ^ β →
        0 < D → 1 ≤ s → s ≤ 16 →
        L_val ^ α ≤ lam₁ → (∀ i, lam₁ ≤ lam i) →
        Real.exp (L_val ^ α) ≤ p_min → 1 ≤ p_min →
        (∀ i, ∀ p ∈ P i, p_min ≤ (p : ℝ)) →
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
        (∀ i, ∀ p ∈ P i, p.Prime ∧ 16 < p ∧ Real.exp (lam i) < (p : ℝ)) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        (∀ w ∈ W_set, IsPrimitive w ∧ 1 ≤ s * tauPlusR rTilde w ∧ s * tauPlusR rTilde w ≤ 16) →
        ‖contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁‖ ≤
          L_val ^ (-(2 * (R : ℝ) * E₀)) := by
  let C_m : ℝ := 2 * (k : ℝ) + 1
  have hC_m : 1 ≤ C_m := by
    dsimp only [C_m]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨L_step, hL_step2, hstep_asymp⟩ := model_step_norm_le_L_neg_E1 k hk j_exp
    (V_min := V_min) (V_max := V_max) (α := α) (β := β) (ρ := ρ) (A₀ := A₀) (E₁ := E₁)
    (C_psi := C_psi) (C_log := C_log) (C_F := C_F) (C_Δ := V_min⁻¹) (C_m := C_m)
    hV_min hV_mm hα hβ hρ0 (lt_trans hE₀ hE₀₁) hA₀_pos hA₀ hlink hC_psi hC_log hCF_pos
    (inv_nonneg.mpr hV_min.le) hC_m
  let ε₀ : ℝ := min (E₁ - E₀) 1
  have hε₀_pos : 0 < ε₀ := lt_min (sub_pos.mpr hE₀₁) zero_lt_one
  have hε₀_le19 : ε₀ ≤ 19 := (min_le_right _ _).trans (by norm_num)
  let c_crude : ℝ := (k : ℝ) * ρ + 3 * A₀ + 1
  have hc_crude : 0 < c_crude := by dsimp only [c_crude]; positivity
  have hα2_pos : 0 < α / 2 := by linarith
  obtain ⟨L_mom, hL_mom4, hmom_asymp⟩ := proposition_3_3_model_moment_bound k
    (α := α / 2) (ρ := ρ) (c_crude := c_crude) (E₀ := E₀) (ε₀ := ε₀)
    hα2_pos hρ0 hρ1 hc_crude hE₀ hε₀_pos hε₀_le19
  -- Extra thresholds so `M_crude ≤ L ^ c_crude`, `L ^ (α/2) ≤ L^α / 2`, and `V_min⁻¹ * exp(-lam₁) ≤ exp(-lam₁/2)`.
  let C_V : ℝ := (max V_max V_min⁻¹) ^ k
  let C_cr : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max V_min⁻¹ 1) ^ k * C_m ^ k * (257 + 1028 * (2 * C_psi + 1))
  let L_cr : ℝ := max 4 C_cr
  let L_half : ℝ := (2 : ℝ) ^ (2 / α)
  let L_v : ℝ := (2 * max (Real.log V_min⁻¹) 0 + 1) ^ (1 / α)
  let L₀ : ℝ := max (max L_step L_mom) (max (max L_cr L_half) L_v)
  have hL₀_ge4 : 4 ≤ L₀ := le_trans hL_mom4 (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨L₀, hL₀_ge4, ?_⟩
  intro R P J W_set V_i lam L_val Y D s rTilde lam₁ p_min η_Y ψ₁
    hL hR hR_le hJ_sum hY_exp hY16 hsep hLQY hlogY hD hs_lo hs_hi hlam_lo hlam_ge
    hp_exp hp_min hP_min hP_shim hV_lo hV_hi hVi_eq hF_int hF_inv hF_l1 hF_tail
    hψ_even hψ_bdd hψ_supp hη_bdd hη_supp hP_prime_exp hP_disj hW_s
  have hL_step : L_step ≤ L_val := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_mom : L_mom ≤ L_val := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_cr : L_cr ≤ L_val := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_half : L_half ≤ L_val := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_v : L_v ≤ L_val := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL4 : 4 ≤ L_val := le_trans hL₀_ge4 hL
  have hL1 : 1 ≤ L_val := by linarith
  have hL_pos : 0 < L_val := by linarith
  have hV_pos : ∀ i, 0 < V_i i := fun i => lt_of_lt_of_le hV_min (hV_lo i)
  have hP_prime : ∀ i, ∀ p ∈ P i, p.Prime := fun i p hp => (hP_prime_exp i p hp).1
  have hW_prim : ∀ w ∈ W_set, IsPrimitive w ∧ (1 : ℝ) / 16 ≤ tauPlusR rTilde w ∧ tauPlusR rTilde w ≤ 16 := by
    intro w hw
    have h := hW_s w hw
    have hs_pos : 0 < s := by linarith
    refine ⟨h.1, ?_, ?_⟩
    · have h16 : (1 : ℝ) ≤ 16 * tauPlusR rTilde w := by
        have ht_nn : 0 ≤ tauPlusR rTilde w := by
          by_contra hneg
          push Not at hneg
          have : s * tauPlusR rTilde w < 0 := mul_neg_of_pos_of_neg hs_pos hneg
          linarith [h.2.1]
        exact h.2.1.trans (mul_le_mul_of_nonneg_right hs_hi ht_nn)
      linarith
    · have h1 : tauPlusR rTilde w ≤ s * tauPlusR rTilde w := by
        have ht_nn : 0 ≤ tauPlusR rTilde w := by
          by_contra hneg
          push Not at hneg
          have : s * tauPlusR rTilde w < 0 := mul_neg_of_pos_of_neg hs_pos hneg
          linarith [h.2.1]
        simpa using mul_le_mul_of_nonneg_right hs_lo ht_nn
      linarith
  -- Set `M₀_mem = 2 * k * R + 1`, `Δ = V_min⁻¹ * exp (-lam₁)`, `lam₁' = lam₁ / 2`.
  let M₀_mem : ℕ := 2 * k * R + 1
  have hM₀_pos : 1 ≤ M₀_mem := by dsimp only [M₀_mem]; omega
  have hM₀_le : (M₀_mem : ℝ) ≤ C_m * L_val ^ ρ := by
    have hLρ1 : 1 ≤ L_val ^ ρ := Real.one_le_rpow hL1 hρ0
    have h2k : 2 * (k : ℝ) * (R : ℝ) ≤ 2 * (k : ℝ) * L_val ^ ρ :=
      mul_le_mul_of_nonneg_left hR_le (by positivity)
    dsimp only [M₀_mem, C_m]; push_cast; linarith
  let Δ : ℝ := V_min⁻¹ * Real.exp (-lam₁)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_wt : ∀ i, ∀ p ∈ P i, primeWeight (V_i i) p ≤ Δ := by
    intro i p hp
    have hpe := (hP_prime_exp i p hp).2.2
    have hlam_i : Real.exp lam₁ < (p : ℝ) + 1 :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (hlam_ge i)) (by linarith)
    unfold primeWeight; dsimp only [Δ]
    rw [Real.exp_neg]
    exact mul_le_mul (inv_anti₀ hV_min (hV_lo i))
      (inv_anti₀ (Real.exp_pos _) hlam_i.le) (by positivity) (inv_nonneg.mpr hV_min.le)
  have hΔ_exp_step : Δ ≤ V_min⁻¹ * Real.exp (-L_val ^ α) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlam_lo)) (inv_nonneg.mpr hV_min.le)
  -- `L^(α/2) ≤ lam₁ / 2` and `Δ ≤ exp (-lam₁ / 2)`!
  have hlam'_lo : L_val ^ (α / 2) ≤ lam₁ / 2 := by
    have h2 : (2 : ℝ) ≤ L_val ^ (α / 2) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hL_half hα2_pos.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
        Real.rpow_one] at h
      exact h
    have hprod : L_val ^ (α / 2) * L_val ^ (α / 2) = L_val ^ α := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have h2L : 2 * L_val ^ (α / 2) ≤ L_val ^ α := by
      rw [← hprod]; exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL_pos.le _)
    linarith
  have hΔ_le_exp' : Δ ≤ Real.exp (-(lam₁ / 2)) := by
    have hbase_nn : 0 ≤ 2 * max (Real.log V_min⁻¹) 0 + 1 := by positivity
    have hpow : 2 * max (Real.log V_min⁻¹) 0 + 1 ≤ L_val ^ α := by
      calc 2 * max (Real.log V_min⁻¹) 0 + 1
          = ((2 * max (Real.log V_min⁻¹) 0 + 1) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
        _ ≤ L_val ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hL_v hα.le
    have hlogV : Real.log V_min⁻¹ ≤ lam₁ / 2 := by
      have h1 : Real.log V_min⁻¹ ≤ max (Real.log V_min⁻¹) 0 := le_max_left _ _
      linarith
    have hV_exp : V_min⁻¹ ≤ Real.exp (lam₁ / 2) := by
      rw [← Real.exp_log (inv_pos.mpr hV_min)]; exact Real.exp_le_exp.mpr hlogV
    calc Δ = V_min⁻¹ * Real.exp (-lam₁) := rfl
      _ ≤ Real.exp (lam₁ / 2) * Real.exp (-lam₁) := mul_le_mul_of_nonneg_right hV_exp (Real.exp_pos _).le
      _ = Real.exp (-(lam₁ / 2)) := by rw [← Real.exp_add]; congr 1; ring
  -- Instantiate single-step norm `M_step = L ^ (-E₁)` and crude step norm `M_crude ≤ L ^ c_crude`.
  let M_step : ℝ := L_val ^ (-E₁)
  have hMs_nn : 0 ≤ M_step := Real.rpow_nonneg hL_pos.le _
  have hMs_le_target : M_step ≤ L_val ^ (-(E₀ + ε₀)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [ε₀]; linarith [min_le_left (E₁ - E₀) 1])
  let M_crude : ℝ := (4 ^ k : ℝ) * Real.sqrt C_V * (max V_min⁻¹ 1) ^ k * (M₀_mem : ℝ) ^ k *
    (257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀))
  have hMc_nn : 0 ≤ M_crude := by dsimp only [M_crude, C_V]; positivity
  have hMs_le_Mc : M_step ≤ M_crude := by
    have hMs1 : M_step ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hCV1 : 1 ≤ C_V := one_le_pow₀ (by
      rcases le_total 1 V_max with h | h
      · exact h.trans (le_max_left _ _)
      · exact ((one_le_inv₀ hV_min).mpr (hV_mm.trans h)).trans (le_max_right _ _))
    have hsqrt1 : 1 ≤ Real.sqrt C_V := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCV1
    have h41 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hV1 : (1 : ℝ) ≤ (max V_min⁻¹ 1) ^ k := one_le_pow₀ (le_max_right _ _)
    have hM1 : (1 : ℝ) ≤ (M₀_mem : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hM₀_pos)
    have h257 : (1 : ℝ) ≤ 257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
      have : 0 ≤ 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by positivity
      linarith
    have hMc1 : 1 ≤ M_crude := by
      dsimp only [M_crude]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h41 hsqrt1) hV1) hM1) h257
    linarith
  have hMc_le : M_crude ≤ L_val ^ c_crude := by
    have hMpow : (M₀_mem : ℝ) ^ k ≤ C_m ^ k * L_val ^ ((k : ℝ) * ρ) := by
      calc (M₀_mem : ℝ) ^ k ≤ (C_m * L_val ^ ρ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hM₀_le k
        _ = C_m ^ k * (L_val ^ ρ) ^ k := mul_pow _ _ _
        _ = C_m ^ k * L_val ^ ((k : ℝ) * ρ) := by
            rw [← Real.rpow_natCast (L_val ^ ρ), ← Real.rpow_mul hL_pos.le]
            congr 2; ring
    have hLA1 : 1 ≤ L_val ^ (3 * A₀) := Real.one_le_rpow hL1 (by positivity)
    have hterm : 257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) ≤
        (257 + 1028 * (2 * C_psi + 1)) * L_val ^ (3 * A₀) := by linarith
    have hC_cr_le : C_cr ≤ L_val := le_trans (le_max_right _ _) hL_cr
    calc M_crude
        ≤ (4 ^ k : ℝ) * Real.sqrt C_V * (max V_min⁻¹ 1) ^ k * (C_m ^ k * L_val ^ ((k : ℝ) * ρ)) *
            ((257 + 1028 * (2 * C_psi + 1)) * L_val ^ (3 * A₀)) := by
          dsimp only [M_crude]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hMpow (by positivity)) hterm (by positivity) (by positivity)
      _ = C_cr * (L_val ^ ((k : ℝ) * ρ) * L_val ^ (3 * A₀)) := by dsimp only [C_cr]; ring
      _ ≤ L_val * (L_val ^ ((k : ℝ) * ρ) * L_val ^ (3 * A₀)) :=
          mul_le_mul_of_nonneg_right hC_cr_le (by positivity)
      _ = L_val ^ c_crude := by
          rw [← Real.rpow_add hL_pos]
          conv_lhs => arg 1; rw [← Real.rpow_one L_val]
          rw [← Real.rpow_add hL_pos]
          congr 1; dsimp only [c_crude]; ring
  -- Single-step operator norms (`hstep_op` and `hcrude_op`).
  have hstep_op := hstep_asymp (M₀_mem := M₀_mem) (W_set := W_set) (tw := fun _ _ => 1)
    hL_step hY_exp hY16 hsep hLQY hlogY hD hs_lo hs_hi hΔ_pos.le hΔ_exp_step hΔ_wt
    hlam_lo hlam_ge hp_exp hp_min hP_min hM₀_pos hM₀_le hP_shim hV_lo hV_hi hVi_eq
    hF_int hF_inv hF_l1 hF_tail hψ_even hψ_bdd hψ_supp hη_bdd hη_supp (fun _ _ => norm_one)
    hP_prime_exp hP_disj hW_s
  have hcrude_op : ∀ (c_SI : Finset (Fin k) → Finset (Fin k) → ℂ) (tw : Fin k → ℕ → ℂ),
      (∀ S I, ‖c_SI S I‖ ≤ 1) → (∀ i p, ‖tw i p‖ = 1) →
      WeightedOpNormLe (modelMeasure (P := P) (J := J) (M₀_mem := M₀_mem) (W_set := W_set) V_i)
        (kernelOp (modelKernelFullTwisted V_i lam L_val A₀ Y D rTilde η_Y ψ₁ c_SI tw)) M_crude :=
    fun c_SI tw hc htw =>
      model_step_crude_norm_le (lam := lam) hV_min hV_lo hV_hi hVi_eq hL1 hA₀_pos.le (by linarith) hsep
        hD (by linarith) hM₀_pos hψ_even hψ_bdd hψ_supp hη_bdd hc htw hP_prime hW_prim
  -- Total birth slots `M_tot ≤ 3 * k * L^ρ`.
  have hMtot_le : (totalBirthSlots k R J : ℝ) ≤ 3 * (k : ℝ) * L_val ^ ρ := by
    unfold totalBirthSlots initSlotCount
    push_cast at hJ_sum ⊢
    have h2Rk : 2 * (R : ℝ) * (k : ℝ) ≤ 2 * (k : ℝ) * L_val ^ ρ := by
      have h := mul_le_mul_of_nonneg_left hR_le (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
      linarith
    linarith
  -- Apply `PrimeLifetimeModel.proposition_3_3_model_moment_bound` to `F σ := (mobiusTermC ... σ).re`!
  let F : Equiv.Perm (Fin (totalBirthSlots k R J)) → ℝ := fun σ =>
    (mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ).re
  have hF_bd :
      let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) / (lam₁ / 2)⌉₊
      ∀ σ : Equiv.Perm (Fin (totalBirthSlots k R J)),
        let l := totalBirthSlots k R J - cycleCount σ
        (l < l₀ → |F σ| ≤ M_crude ^ (2 * l) * M_step ^ (2 * R - 2 * l)) ∧
        (l₀ ≤ l → |F σ| ≤ Δ ^ l * M_crude ^ (2 * R)) := by
    intro l₀ σ l
    have hl_eq : l = permRank σ := by unfold permRank; simp [l]
    have hre_le : |F σ| ≤ ‖mobiusTermC P J M₀_mem W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ σ‖ :=
      Complex.abs_re_le_norm _
    constructor
    · intro hlt
      -- Use `collision_rank_closure_sharp_uniform_R` (via `l ≤ R`? Check if `l ≤ R`!).
      -- Wait: if `l > R`? Actually `2 * R - 2 * l` in `ℕ` is `0` when `l > R`, wait — we need `l ≤ R`
      -- to call `mobius_term_low_rank_bound`! Let's check: `l < l₀ → l ≤ R` is proved INSIDE
      -- `collision_rank_closure_sharp_uniform_R`! Even simpler: check `by_cases hlR : l ≤ R`!
      -- If `¬ (l ≤ R)`, then `l ≥ R`, and wait: when `l < l₀` we DO have `l ≤ R`!
      -- Let's verify `l ≤ R` directly from `l < l₀` using `X ≤ R`!
      by_cases hlR : l ≤ R
      · exact hre_le.trans (hl_eq ▸ mobius_term_low_rank_bound hV_pos hVi_eq hP_prime hMs_nn hMs_le_Mc
          hstep_op hcrude_op σ (hl_eq ▸ hlR))
      · -- If `R < l`, use the high-rank bound `Δ^l * M_crude^(2R) ≤ M_crude^(2l) * 1 = M_crude^(2l) * M_step^0`!
        have hsub0 : 2 * R - 2 * l = 0 := by omega
        rw [hsub0, pow_zero, mul_one]
        have hΔ1 : Δ ≤ 1 := hΔ_le_exp'.trans (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ L_val ^ (α / 2) := Real.rpow_nonneg hL_pos.le _
          linarith))
        have hMc1 : 1 ≤ M_crude := by
          have : M_step ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
          have hCV1 : 1 ≤ C_V := one_le_pow₀ (by
            rcases le_total 1 V_max with h | h
            · exact h.trans (le_max_left _ _)
            · exact ((one_le_inv₀ hV_min).mpr (hV_mm.trans h)).trans (le_max_right _ _))
          have hsqrt1 : 1 ≤ Real.sqrt C_V := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hCV1
          have h41 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hV1 : (1 : ℝ) ≤ (max V_min⁻¹ 1) ^ k := one_le_pow₀ (le_max_right _ _)
          have hM1 : (1 : ℝ) ≤ (M₀_mem : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hM₀_pos)
          have h257 : (1 : ℝ) ≤ 257 + 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by
            have : 0 ≤ 1028 * (2 * C_psi + 1) * L_val ^ (3 * A₀) := by positivity
            linarith
          dsimp only [M_crude]
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h41 hsqrt1) hV1) hM1) h257
        have hhr := hre_le.trans (hl_eq ▸ mobius_term_high_rank_bound (lam := lam) hV_min hV_mm hV_lo hV_hi hVi_eq
          hL1 hA₀_pos.le (by linarith) hsep hD (by linarith) hM₀_pos hΔ_pos.le hΔ_wt hψ_bdd hψ_supp
          hη_bdd hP_prime hP_disj hW_prim σ)
        calc |F σ| ≤ Δ ^ l * M_crude ^ (2 * R) := hhr
          _ ≤ 1 * M_crude ^ (2 * l) := mul_le_mul (pow_le_one₀ hΔ_pos.le hΔ1)
              (pow_le_pow_right₀ hMc1 (by omega)) (pow_nonneg hMc_nn _) zero_le_one
          _ = M_crude ^ (2 * l) := one_mul _
    · intro _
      exact hre_le.trans (hl_eq ▸ mobius_term_high_rank_bound (lam := lam) hV_min hV_mm hV_lo hV_hi hVi_eq
        hL1 hA₀_pos.le (by linarith) hsep hD (by linarith) hM₀_pos hΔ_pos.le hΔ_wt hψ_bdd hψ_supp
        hη_bdd hP_prime hP_disj hW_prim σ)
  have hres := hmom_asymp L_val M_step M_crude Δ (lam₁ / 2) R (totalBirthSlots k R J) F
    hL_mom hR hR_le hMtot_le hMs_nn hMs_le_target hMc_nn hMc_le hΔ_pos hΔ_le_exp' hlam'_lo hF_bd
  -- Since `(contModelMoment ...).im = 0`, `‖contModelMoment ...‖ = |(contModelMoment ...).re| = |∑ σ, F σ|`!
  have him0 := contModelMoment_im_eq_zero (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁
  have hnorm_eq : ‖contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁‖ =
      |∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)), F σ| := by
    have hre_eq : (contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁).re =
        ∑ σ : Equiv.Perm (Fin (totalBirthSlots k R J)), F σ := by
      rw [contModelMoment_eq_sum_mobiusTermC hR hV_pos hP_prime hP_disj (fun w hw => (hW_s w hw).1)]
      simp [F, M₀_mem]
    rw [← hre_eq]
    have hC : contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁ =
        ((contModelMoment (R := R) P J W_set V_i lam L_val A₀ Y D rTilde η_Y ψ₁).re : ℂ) :=
      Complex.ext rfl (by simpa using him0)
    conv_lhs => rw [hC]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  exact hres.1.trans hres.2

end OpenEndpointMobius

end GoldbachE9
