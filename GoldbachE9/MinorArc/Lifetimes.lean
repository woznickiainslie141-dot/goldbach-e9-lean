import GoldbachE9.Parameters
import GoldbachE9.MinorArc.Lattice
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Minor-Arc Good-State Tests, Partial-Return Uniqueness, and Undamped Lifetime Operator

This module formalizes the two priority finite-object kernel verifications from
`lean形式化计划书.md`:

- **Part A (Circle Distance & Good-State Tests 1 & 2)**:
  1. `circDist x = |x - round x|` (`‖x‖`) and all metric/periodicity properties.
  2. Sharp Lebesgue measure bounds `volume_circDist_mul_le` and `volume_circDist_mul_lt`
     on `[0, 1)` for every nonzero integer frequency `q`.
  3. Good-State Test 1 failure measure bound (`goodStateTest1_fail_measure`) and
     Good-State Test 2 Fubini + Markov failure measure bound (`goodStateTest2_fail_measure`).

- **Part B (PRIORITY #1 — Exact Partial-Return Uniqueness `link-raw` for ALL `1 ≤ |I| ≤ k`)**:
  1. Projective lines `ProjLine p` over `ZMod p`.
  2. `affine_line_unique_j0_mod`: mod-`p_*` uniqueness of `j₀` along a nondegenerate
     projective line when `det2 w ŵ = 1` and `p_* ∤ c`.
  3. `short_arc_U_diff_lt`: short-arc separation `circDist ((U₁ - U₂) * ρ) < 16 * exp (-λ_*)`.
  4. `partial_return_unique_recovery` and `partial_return_unique_transition`:
     under Test 2 separation, at most ONE transition `(b, d, Z, q, j₀, w')` survives for
     every non-empty return subset `1 ≤ |I| ≤ k`.

- **Part C (PRIORITY #2 — Undamped Lifetime Operator, Adjoint Swap, Weighted Schur Test,
  Partition-Lattice Möbius Inversion & Zero-`+5` Collision Rank)**:
  1. Weighted inner product, adjoint kernel identity, and `weighted_schur_test`.
  2. Closed active prime paths `ClosedActivePath k J R`, canonical `(S_t, I_t, m_t)`
     trajectory, exact closure `m_0 = m_{2R} = ∅`, memory cap `∑ |m_t i| ≤ 2 k R`,
     exact per-path weight identity `lifetime_path_weight_identity` (including `D / d`
     edge weights), `gasket_edge_weight_identity`, and exact adjoint swap identity
     `lifetime_adjoint_swap`.
  3. Permutation-group formulation of Partition-Lattice Möbius Inversion
     (`perm_mobius_injective`), cycle-rank transposition factorization and count
     `perm_rank_card_le` (`≤ M^(2l)`), and the zero-`+5` collision rank closure
     (`collision_rank_closure` and `collision_rank_closure_tsum`).
-/

open scoped BigOperators Classical ENNReal
open Finset MeasureTheory

namespace GoldbachE9

/-! ## Part A: Circle Distance & Good-State Tests 1 & 2 (Measure Bounds) -/

section CircleDistance

/-- Distance to the nearest integer `‖x‖ = |x - round x|`. -/
noncomputable def circDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma circDist_nonneg (x : ℝ) : 0 ≤ circDist x :=
  abs_nonneg _

lemma circDist_le_half (x : ℝ) : circDist x ≤ 1 / 2 :=
  abs_sub_round x

lemma circDist_le_abs_sub_int (x : ℝ) (m : ℤ) : circDist x ≤ |x - (m : ℝ)| :=
  round_le x m

lemma circDist_lt_iff (x δ : ℝ) : circDist x < δ ↔ ∃ m : ℤ, |x - (m : ℝ)| < δ := by
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨m, hm⟩
    exact lt_of_le_of_lt (circDist_le_abs_sub_int x m) hm

lemma circDist_le_iff (x δ : ℝ) : circDist x ≤ δ ↔ ∃ m : ℤ, |x - (m : ℝ)| ≤ δ := by
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨m, hm⟩
    exact le_trans (circDist_le_abs_sub_int x m) hm

lemma circDist_add_int (x : ℝ) (m : ℤ) : circDist (x + (m : ℝ)) = circDist x := by
  unfold circDist
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma circDist_sub_int (x : ℝ) (m : ℤ) : circDist (x - (m : ℝ)) = circDist x := by
  simpa [sub_eq_add_neg] using circDist_add_int x (-m)

lemma circDist_neg (x : ℝ) : circDist (-x) = circDist x := by
  apply le_antisymm
  · calc circDist (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := circDist_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = |x - (round x : ℝ)| := abs_neg _
  · calc circDist x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := circDist_le_abs_sub_int x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = |-x - (round (-x) : ℝ)| := abs_neg _

lemma circDist_add_le (x y : ℝ) : circDist (x + y) ≤ circDist x + circDist y := by
  calc circDist (x + y)
      ≤ |(x + y) - (((round x + round y : ℤ) : ℝ))| :=
        circDist_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma circDist_sub_le (x y : ℝ) : circDist (x - y) ≤ circDist x + circDist y := by
  rw [sub_eq_add_neg]
  simpa [circDist_neg] using circDist_add_le x (-y)

lemma circDist_eq_abs_of_abs_lt_half {x : ℝ} (hx : |x| < 1 / 2) : circDist x = |x| := by
  have hmem : x ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [abs_lt] at hx
    exact ⟨le_of_lt hx.1, hx.2⟩
  have hr : round x = 0 := round_eq_zero_iff.mpr hmem
  unfold circDist
  rw [hr]
  simp

lemma circDist_sub_eq_abs {x y : ℝ} (hxy : |x - y| < 1 / 2) : circDist (x - y) = |x - y| :=
  circDist_eq_abs_of_abs_lt_half hxy

lemma isOpen_circDist_mul_lt (a δ : ℝ) :
    IsOpen {r : ℝ | circDist (a * r) < δ} := by
  have hset : {r : ℝ | circDist (a * r) < δ} =
      ⋃ m : ℤ, {r : ℝ | |a * r - (m : ℝ)| < δ} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, circDist_lt_iff]
  rw [hset]
  refine isOpen_iUnion fun m => ?_
  exact isOpen_lt ((continuous_const.mul continuous_id).sub continuous_const).abs continuous_const

/-- Sharp Lebesgue measure bound on `[0, 1)` for `{circDist (q * r) ≤ δ}` with `q ≠ 0` and `δ ≥ 0`. -/
theorem volume_circDist_mul_le {q : ℤ} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) ≤ δ} ≤ ENNReal.ofReal (2 * δ) := by
  by_cases hhalf : 1 / 2 ≤ δ
  · calc volume {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) ≤ δ}
        ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono (fun r hr => hr.1)
      _ = ENNReal.ofReal (1 - 0) := Real.volume_Ico
      _ ≤ ENNReal.ofReal (2 * δ) := ENNReal.ofReal_le_ofReal (by linarith)
  · push Not at hhalf
    let n : ℕ := q.natAbs
    have hn_pos : 0 < n := Int.natAbs_pos.mpr hq
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hq_eq : ∀ r : ℝ, circDist ((q : ℝ) * r) = circDist ((n : ℝ) * r) := by
      intro r
      rcases Int.natAbs_eq q with hpos | hneg
      · have hqr : (q : ℝ) = (n : ℝ) := by
          simpa [n] using congrArg (Int.cast (R := ℝ)) hpos
        rw [hqr]
      · have hqr : (q : ℝ) = -(n : ℝ) := by
          simpa [n] using congrArg (Int.cast (R := ℝ)) hneg
        rw [hqr, neg_mul, circDist_neg]
    have hsub : {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) ≤ δ} ⊆
        ⋃ k ∈ Finset.range n,
          (Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + δ) / (n : ℝ)) ∪
           Set.Icc (((k : ℝ) + 1 - δ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) := by
      intro r ⟨hr_mem, hr_dist⟩
      rw [hq_eq] at hr_dist
      have hnr_nonneg : 0 ≤ (n : ℝ) * r := mul_nonneg (le_of_lt hn_real_pos) hr_mem.1
      have hnr_lt : (n : ℝ) * r < (n : ℝ) := by
        simpa using mul_lt_mul_of_pos_left hr_mem.2 hn_real_pos
      let k : ℕ := ⌊(n : ℝ) * r⌋₊
      have hk_lt : k < n := (Nat.floor_lt hnr_nonneg).mpr hnr_lt
      have hk_le : (k : ℝ) ≤ (n : ℝ) * r := Nat.floor_le hnr_nonneg
      have hlt_k1 : (n : ℝ) * r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      obtain ⟨m, hm⟩ := (circDist_le_iff _ _).mp hr_dist
      rw [abs_le] at hm
      have hm_lo_real : ((k : ℤ) : ℝ) - 1 < (m : ℝ) := by push_cast; linarith
      have hm_hi_real : (m : ℝ) < ((k : ℤ) : ℝ) + 2 := by push_cast; linarith
      have hm_lo : (k : ℤ) - 1 < m := by exact_mod_cast hm_lo_real
      have hm_hi : m < (k : ℤ) + 2 := by exact_mod_cast hm_hi_real
      have hm_cases : m = (k : ℤ) ∨ m = (k : ℤ) + 1 := by omega
      refine Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
      rcases hm_cases with rfl | rfl
      · left
        rw [Set.mem_Icc]
        constructor
        · exact (div_le_iff₀ hn_real_pos).mpr (by linarith)
        · exact (le_div_iff₀ hn_real_pos).mpr (by push_cast at hm; linarith)
      · right
        rw [Set.mem_Icc]
        constructor
        · exact (div_le_iff₀ hn_real_pos).mpr (by push_cast at hm; linarith)
        · exact (le_div_iff₀ hn_real_pos).mpr (by linarith)
    calc volume {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) ≤ δ}
        ≤ volume (⋃ k ∈ Finset.range n,
            (Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + δ) / (n : ℝ)) ∪
             Set.Icc (((k : ℝ) + 1 - δ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)))) :=
          measure_mono hsub
      _ ≤ ∑ k ∈ Finset.range n,
            volume (Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + δ) / (n : ℝ)) ∪
                    Set.Icc (((k : ℝ) + 1 - δ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range n,
            (volume (Set.Icc ((k : ℝ) / (n : ℝ)) (((k : ℝ) + δ) / (n : ℝ))) +
             volume (Set.Icc (((k : ℝ) + 1 - δ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)))) :=
          Finset.sum_le_sum fun k _ => measure_union_le _ _
      _ = ∑ _k ∈ Finset.range n, ENNReal.ofReal (2 * δ / (n : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hsub1 : 0 ≤ ((k : ℝ) + δ) / (n : ℝ) - (k : ℝ) / (n : ℝ) := by
            rw [sub_nonneg]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_real_pos)
          have hsub2 : 0 ≤ ((k : ℝ) + 1) / (n : ℝ) - ((k : ℝ) + 1 - δ) / (n : ℝ) := by
            rw [sub_nonneg]
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hn_real_pos)
          rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add hsub1 hsub2]
          congr 1
          ring
      _ = (n : ENNReal) * ENNReal.ofReal (2 * δ / (n : ℝ)) := by
          simp [Finset.sum_const]
      _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1
          field_simp [hn_real_pos.ne']

/-- Strict-inequality corollary on `[0, 1)`: `volume {circDist (q * r) < δ} ≤ ofReal (2 * δ)`. -/
theorem volume_circDist_mul_lt {q : ℤ} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) < δ} ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) < δ} ⊆
      {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((q : ℝ) * r) ≤ δ} := fun _ hr => ⟨hr.1, le_of_lt hr.2⟩
  exact le_trans (measure_mono hsub) (volume_circDist_mul_le hq hδ)

/-- Good-State Test 1 failure measure bound on `[0, 1)`. -/
theorem goodStateTest1_fail_measure
    (D_set : Finset ℕ) (hD : ∀ d ∈ D_set, d ≠ 0) (L : ℕ) {Y : ℝ} (hY : 0 < Y) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 |
      ¬ (∀ d ∈ D_set, ∀ l ∈ Finset.Icc 1 L,
          Y ^ (-0.7 : ℝ) < circDist ((l : ℝ) * (d : ℝ) * r))} ≤
      ENNReal.ofReal (2 * (D_set.card : ℝ) * (L : ℝ) * Y ^ (-0.7 : ℝ)) := by
  have hδ : 0 ≤ Y ^ (-0.7 : ℝ) := le_of_lt (Real.rpow_pos_of_pos hY _)
  have hsub : {r ∈ Set.Ico (0 : ℝ) 1 |
        ¬ (∀ d ∈ D_set, ∀ l ∈ Finset.Icc 1 L,
            Y ^ (-0.7 : ℝ) < circDist ((l : ℝ) * (d : ℝ) * r))} ⊆
      ⋃ d ∈ D_set, ⋃ l ∈ Finset.Icc 1 L,
        {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((((l * d : ℕ) : ℤ) : ℝ) * r) ≤ Y ^ (-0.7 : ℝ)} := by
    intro r ⟨hr_mem, hfail⟩
    push Not at hfail
    obtain ⟨d, hd, l, hl, hle⟩ := hfail
    refine Set.mem_biUnion hd (Set.mem_biUnion hl ⟨hr_mem, ?_⟩)
    simpa [Nat.cast_mul, mul_assoc] using hle
  calc volume {r ∈ Set.Ico (0 : ℝ) 1 |
          ¬ (∀ d ∈ D_set, ∀ l ∈ Finset.Icc 1 L,
              Y ^ (-0.7 : ℝ) < circDist ((l : ℝ) * (d : ℝ) * r))}
      ≤ volume (⋃ d ∈ D_set, ⋃ l ∈ Finset.Icc 1 L,
          {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((((l * d : ℕ) : ℤ) : ℝ) * r) ≤ Y ^ (-0.7 : ℝ)}) :=
        measure_mono hsub
    _ ≤ ∑ d ∈ D_set, volume (⋃ l ∈ Finset.Icc 1 L,
          {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((((l * d : ℕ) : ℤ) : ℝ) * r) ≤ Y ^ (-0.7 : ℝ)}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ d ∈ D_set, ∑ l ∈ Finset.Icc 1 L,
          volume {r ∈ Set.Ico (0 : ℝ) 1 | circDist ((((l * d : ℕ) : ℤ) : ℝ) * r) ≤ Y ^ (-0.7 : ℝ)} :=
        Finset.sum_le_sum fun d _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ _d ∈ D_set, ∑ _l ∈ Finset.Icc 1 L, ENNReal.ofReal (2 * Y ^ (-0.7 : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun l hl => ?_
        have hl_ne : l ≠ 0 := by
          have := (Finset.mem_Icc.mp hl).1
          omega
        have hq : ((l * d : ℕ) : ℤ) ≠ 0 := by
          exact_mod_cast Nat.mul_ne_zero hl_ne (hD d hd)
        exact volume_circDist_mul_le hq hδ
    _ = ((D_set.card : ENNReal) * (L : ENNReal)) * ENNReal.ofReal (2 * Y ^ (-0.7 : ℝ)) := by
        simp [Finset.sum_const, Nat.card_Icc, mul_assoc]
    _ = ENNReal.ofReal (2 * (D_set.card : ℝ) * (L : ℝ) * Y ^ (-0.7 : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        congr 1
        ring

/-- Set of exceptional birth products `T_f` at phase `r` failing Test 2 separation. -/
noncomputable def badTfSet (Tf_set DZ : Finset ℕ) (lam_star r : ℝ) : Finset ℕ :=
  Tf_set.filter fun T_f =>
    ∃ u ∈ DZ, ∃ v ∈ DZ, u ≠ v ∧
      circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * r) < 100 * Real.exp (-lam_star)

/-- Set of phases `r ∈ [0, 1)` where a fixed `T_f` is exceptional. -/
def badTfPhaseSet (DZ : Finset ℕ) (lam_star : ℝ) (T_f : ℕ) : Set ℝ :=
  {r ∈ Set.Ico (0 : ℝ) 1 |
    ∃ u ∈ DZ, ∃ v ∈ DZ, u ≠ v ∧
      circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * r) < 100 * Real.exp (-lam_star)}

lemma measurableSet_badTfPhaseSet (DZ : Finset ℕ) (lam_star : ℝ) (T_f : ℕ) :
    MeasurableSet (badTfPhaseSet DZ lam_star T_f) := by
  have hEq : badTfPhaseSet DZ lam_star T_f =
      Set.Ico (0 : ℝ) 1 ∩
        (⋃ u ∈ DZ, ⋃ v ∈ DZ.filter (· ≠ u),
          {r : ℝ | circDist (((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ)) * r) <
            100 * Real.exp (-lam_star)}) := by
    ext r
    simp only [badTfPhaseSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_filter]
    constructor
    · rintro ⟨hr, u, hu, v, hv, hne, hlt⟩
      exact ⟨hr, u, hu, v, ⟨hv, hne.symm⟩, hlt⟩
    · rintro ⟨hr, u, hu, v, ⟨hv, hne⟩, hlt⟩
      exact ⟨hr, u, hu, v, hv, hne.symm, hlt⟩
  rw [hEq]
  refine measurableSet_Ico.inter ?_
  refine Finset.measurableSet_biUnion DZ fun u _ =>
    Finset.measurableSet_biUnion (DZ.filter (· ≠ u)) fun v _ => ?_
  exact (isOpen_circDist_mul_lt _ _).measurableSet

lemma volume_badTfPhaseSet_le (DZ : Finset ℕ) (lam_star : ℝ) {T_f : ℕ} (hTf : T_f ≠ 0) :
    volume (badTfPhaseSet DZ lam_star T_f) ≤
      ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) := by
  have hδ : 0 ≤ 100 * Real.exp (-lam_star) := by positivity
  have hsub : badTfPhaseSet DZ lam_star T_f ⊆
      ⋃ u ∈ DZ, ⋃ v ∈ DZ.filter (· ≠ u),
        {r ∈ Set.Ico (0 : ℝ) 1 |
          circDist (((((u : ℤ) - (v : ℤ)) * (T_f : ℤ) : ℤ) : ℝ) * r) <
            100 * Real.exp (-lam_star)} := by
    intro r ⟨hr, u, hu, v, hv, hne, hlt⟩
    refine Set.mem_biUnion hu (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hv, hne.symm⟩) ⟨hr, ?_⟩)
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_assoc] using hlt
  calc volume (badTfPhaseSet DZ lam_star T_f)
      ≤ volume (⋃ u ∈ DZ, ⋃ v ∈ DZ.filter (· ≠ u),
          {r ∈ Set.Ico (0 : ℝ) 1 |
            circDist (((((u : ℤ) - (v : ℤ)) * (T_f : ℤ) : ℤ) : ℝ) * r) <
              100 * Real.exp (-lam_star)}) := measure_mono hsub
    _ ≤ ∑ u ∈ DZ, volume (⋃ v ∈ DZ.filter (· ≠ u),
          {r ∈ Set.Ico (0 : ℝ) 1 |
            circDist (((((u : ℤ) - (v : ℤ)) * (T_f : ℤ) : ℤ) : ℝ) * r) <
              100 * Real.exp (-lam_star)}) := measure_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ DZ, ∑ v ∈ DZ.filter (· ≠ u),
          volume {r ∈ Set.Ico (0 : ℝ) 1 |
            circDist (((((u : ℤ) - (v : ℤ)) * (T_f : ℤ) : ℤ) : ℝ) * r) <
              100 * Real.exp (-lam_star)} :=
        Finset.sum_le_sum fun u _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ u ∈ DZ, ∑ _v ∈ DZ.filter (· ≠ u),
          ENNReal.ofReal (2 * (100 * Real.exp (-lam_star))) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
        have hne : v ≠ u := (Finset.mem_filter.mp hv).2
        have hsub_ne : (u : ℤ) - (v : ℤ) ≠ 0 := by omega
        have hTf_ne : (T_f : ℤ) ≠ 0 := by exact_mod_cast hTf
        exact volume_circDist_mul_lt (mul_ne_zero hsub_ne hTf_ne) hδ
    _ ≤ ∑ _u ∈ DZ, ∑ _v ∈ DZ, ENNReal.ofReal (2 * (100 * Real.exp (-lam_star))) :=
        Finset.sum_le_sum fun u _ =>
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ((DZ.card : ENNReal) * (DZ.card : ENNReal)) *
          ENNReal.ofReal (2 * (100 * Real.exp (-lam_star))) := by
        simp [Finset.sum_const, mul_assoc]
    _ = ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        congr 1
        ring

/-- Good-State Test 2 failure measure bound via Fubini (finite sum + Lebesgue integral)
and Markov's inequality on `[0, 1)`. -/
theorem goodStateTest2_fail_measure
    (Tf_set DZ : Finset ℕ) (w : ℕ → ℝ) (lam_star : ℝ)
    (hTf_pos : ∀ T_f ∈ Tf_set, T_f ≠ 0)
    (hw_nonneg : ∀ T_f ∈ Tf_set, 0 ≤ w T_f)
    (hw_sum : ∑ T_f ∈ Tf_set, w T_f = 1) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 |
        Real.exp (-lam_star / 4) < ∑ T_f ∈ badTfSet Tf_set DZ lam_star r, w T_f} ≤
      ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-3 * lam_star / 4)) := by
  let F : ℝ → ℝ≥0∞ := fun r =>
    ∑ T_f ∈ Tf_set, ENNReal.ofReal (w T_f) * (badTfPhaseSet DZ lam_star T_f).indicator 1 r
  have hF_meas : Measurable F := by
    refine Finset.measurable_sum Tf_set fun T_f _ => ?_
    exact measurable_const.mul
      (measurable_const.indicator (measurableSet_badTfPhaseSet DZ lam_star T_f))
  have hF_eq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      F r = ENNReal.ofReal (∑ T_f ∈ badTfSet Tf_set DZ lam_star r, w T_f) := by
    intro r hr
    dsimp only [F, badTfSet]
    rw [ENNReal.ofReal_sum_of_nonneg (fun T_f hT => hw_nonneg T_f (Finset.mem_filter.mp hT).1),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun T_f _ => ?_
    by_cases hcond : ∃ u ∈ DZ, ∃ v ∈ DZ, u ≠ v ∧
        circDist ((((u : ℤ) - (v : ℤ)) : ℝ) * (T_f : ℝ) * r) < 100 * Real.exp (-lam_star)
    · have hmem : r ∈ badTfPhaseSet DZ lam_star T_f := ⟨hr, hcond⟩
      simp only [hcond, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · have hnotMem : r ∉ badTfPhaseSet DZ lam_star T_f := fun h => hcond h.2
      simp only [hcond, ↓reduceIte, Set.indicator_of_notMem hnotMem, mul_zero]
  let E : Set ℝ := {r ∈ Set.Ico (0 : ℝ) 1 |
    Real.exp (-lam_star / 4) < ∑ T_f ∈ badTfSet Tf_set DZ lam_star r, w T_f}
  have hE_sub : E ⊆ {r : ℝ | ENNReal.ofReal (Real.exp (-lam_star / 4)) ≤ F r} := by
    intro r ⟨hr, hlt⟩
    rw [Set.mem_ofPred_eq, hF_eq r hr]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hlt)
  have hmarkov : ENNReal.ofReal (Real.exp (-lam_star / 4)) * volume E ≤ ∫⁻ r, F r ∂volume := by
    calc ENNReal.ofReal (Real.exp (-lam_star / 4)) * volume E
        ≤ ENNReal.ofReal (Real.exp (-lam_star / 4)) *
            volume {r : ℝ | ENNReal.ofReal (Real.exp (-lam_star / 4)) ≤ F r} := by
          gcongr
      _ ≤ ∫⁻ r, F r ∂volume :=
          mul_meas_ge_le_lintegral hF_meas (ENNReal.ofReal (Real.exp (-lam_star / 4)))
  have hfubini : ∫⁻ r, F r ∂volume ≤
      ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) := by
    have hsum_int : ∫⁻ r, F r ∂volume =
        ∑ T_f ∈ Tf_set,
          ∫⁻ r, ENNReal.ofReal (w T_f) * (badTfPhaseSet DZ lam_star T_f).indicator 1 r ∂volume :=
      lintegral_finsetSum Tf_set
        (f := fun T_f r =>
          ENNReal.ofReal (w T_f) * (badTfPhaseSet DZ lam_star T_f).indicator 1 r)
        fun T_f _ =>
          measurable_const.mul (measurable_const.indicator (measurableSet_badTfPhaseSet DZ lam_star T_f))
    rw [hsum_int]
    calc ∑ T_f ∈ Tf_set,
            ∫⁻ r, ENNReal.ofReal (w T_f) * (badTfPhaseSet DZ lam_star T_f).indicator 1 r ∂volume
        = ∑ T_f ∈ Tf_set, ENNReal.ofReal (w T_f) * volume (badTfPhaseSet DZ lam_star T_f) := by
          refine Finset.sum_congr rfl fun T_f _ => ?_
          have hm : Measurable (fun r => (badTfPhaseSet DZ lam_star T_f).indicator (1 : ℝ → ℝ≥0∞) r) :=
            measurable_const.indicator (measurableSet_badTfPhaseSet DZ lam_star T_f)
          rw [lintegral_const_mul (ENNReal.ofReal (w T_f)) hm,
            lintegral_indicator_one (measurableSet_badTfPhaseSet DZ lam_star T_f)]
      _ ≤ ∑ T_f ∈ Tf_set,
            ENNReal.ofReal (w T_f) *
              ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) := by
          refine Finset.sum_le_sum fun T_f hT => ?_
          gcongr
          exact volume_badTfPhaseSet_le DZ lam_star (hTf_pos T_f hT)
      _ = (∑ T_f ∈ Tf_set, ENNReal.ofReal (w T_f)) *
            ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (∑ T_f ∈ Tf_set, w T_f) *
            ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) := by
          rw [ENNReal.ofReal_sum_of_nonneg hw_nonneg]
      _ = ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) := by
          rw [hw_sum, ENNReal.ofReal_one, one_mul]
  have hfactor : ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)) =
      ENNReal.ofReal (Real.exp (-lam_star / 4)) *
        ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-3 * lam_star / 4)) := by
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    congr 1
    have hexp : Real.exp (-lam_star / 4) * Real.exp (-3 * lam_star / 4) = Real.exp (-lam_star) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 200 * (DZ.card : ℝ) ^ 2 * Real.exp (-lam_star)
        = 200 * (DZ.card : ℝ) ^ 2 *
            (Real.exp (-lam_star / 4) * Real.exp (-3 * lam_star / 4)) := by rw [hexp]
      _ = Real.exp (-lam_star / 4) *
            (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-3 * lam_star / 4)) := by ring
  have hmul_le : ENNReal.ofReal (Real.exp (-lam_star / 4)) * volume E ≤
      ENNReal.ofReal (Real.exp (-lam_star / 4)) *
        ENNReal.ofReal (200 * (DZ.card : ℝ) ^ 2 * Real.exp (-3 * lam_star / 4)) := by
    rw [← hfactor]
    exact le_trans hmarkov hfubini
  have ha_ne0 : ENNReal.ofReal (Real.exp (-lam_star / 4)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have ha_neTop : ENNReal.ofReal (Real.exp (-lam_star / 4)) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_right ha_ne0 ha_neTop).mp hmul_le

end CircleDistance

/-! ## Part B: PRIORITY #1 — Exact Partial-Return Uniqueness (`link-raw` for ALL `1 ≤ |I| ≤ k`) -/

section PartialReturnUniqueness

/-- Projective line `a * w₁ + b * w₂ ≡ 0 (mod p)` in `ℙ¹(ℤ/pℤ)`. -/
structure ProjLine (p : ℕ) where
  a : ZMod p
  b : ZMod p
  nondeg : a ≠ 0 ∨ b ≠ 0

/-- Membership of an integer vector `w ∈ ℤ²` on a projective line mod `p`. -/
def ProjLine.mem {p : ℕ} (ℓ : ProjLine p) (w : Vec2) : Prop :=
  ℓ.a * (w.1 : ZMod p) + ℓ.b * (w.2 : ZMod p) = 0

/-- Bridge to `ReflectedBasis`: for prime `p ∤ h`, the mod-`p` divisibility condition
`p ∣ (G^+ w)₁` defines a genuine projective line `ProjLine p`. -/
def ReflectedBasis.projLine {h p : ℕ} (B : ReflectedBasis h) (hp : p.Prime) (hndvd : ¬ p ∣ h) :
    ProjLine p where
  a := (B.v₀.1 : ZMod p)
  b := ((B.v₀.1 - B.wr : ℤ) : ZMod p)
  nondeg := B.Gplus_line_nondegenerate hp hndvd

lemma ReflectedBasis.projLine_mem_iff {h p : ℕ} (B : ReflectedBasis h) (hp : p.Prime)
    (hndvd : ¬ p ∣ h) (w : Vec2) :
    (B.projLine hp hndvd).mem w ↔ (p : ℤ) ∣ (B.Gplus.apply w).1 :=
  (B.prime_dvd_Gplus_fst_iff w).symm

/-- Elementary integral-domain property of `ZMod p` for prime `p` (avoiding heavy imports). -/
lemma zmod_mul_eq_zero_of_prime {p : ℕ} (hp : p.Prime) {x y : ZMod p} (hxy : x * y = 0) :
    x = 0 ∨ y = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ((x.val * y.val : ℕ) : ZMod p) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hxy
  have hdvd : p ∣ x.val * y.val := (ZMod.natCast_eq_zero_iff (x.val * y.val) p).mp hcast
  rcases hp.dvd_mul.mp hdvd with hx | hy
  · left
    have : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hx
    simpa [ZMod.natCast_zmod_val] using this
  · right
    have : (y.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff y.val p).mpr hy
    simpa [ZMod.natCast_zmod_val] using this

/-- **Priority #1, Step 1 (Affine Line Uniqueness)**:
If `det2 w ŵ = 1`, `p_*` is prime with `p_* ∤ c`, and `w₁' = j₁_1 ŵ + j₀_1 w`,
`w₂' = j₁_2 ŵ + j₀_2 w` both lie on the projective line `ℓ_*` mod `p_*` with
`j₁_1 ≡ j₁_2 ≡ c (mod p_*)`, then `j₀_1 ≡ j₀_2 (mod p_*)`. -/
theorem affine_line_unique_j0_mod {p_star : ℕ} (hp_star : p_star.Prime)
    {w w_hat w₁' w₂' : Vec2} (hbez : det2 w w_hat = 1)
    {c j₀_1 j₀_2 j₁_1 j₁_2 : ℤ} (hndvd : ¬ (p_star : ℤ) ∣ c)
    (ℓ_star : ProjLine p_star)
    (hw₁' : w₁' = (j₁_1 * w_hat.1 + j₀_1 * w.1, j₁_1 * w_hat.2 + j₀_1 * w.2))
    (hw₂' : w₂' = (j₁_2 * w_hat.1 + j₀_2 * w.1, j₁_2 * w_hat.2 + j₀_2 * w.2))
    (hj₁_1 : j₁_1 ≡ c [ZMOD (p_star : ℤ)])
    (hj₁_2 : j₁_2 ≡ c [ZMOD (p_star : ℤ)])
    (hmem₁ : ℓ_star.mem w₁') (hmem₂ : ℓ_star.mem w₂') :
    j₀_1 ≡ j₀_2 [ZMOD (p_star : ℤ)] := by
  let A : ZMod p_star := ℓ_star.a * (w.1 : ZMod p_star) + ℓ_star.b * (w.2 : ZMod p_star)
  let B : ZMod p_star := ℓ_star.a * (w_hat.1 : ZMod p_star) + ℓ_star.b * (w_hat.2 : ZMod p_star)
  have hc_ne0 : (c : ZMod p_star) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p_star).mp h0)
  have hj1_eq : (j₁_1 : ZMod p_star) = (c : ZMod p_star) :=
    (ZMod.intCast_eq_intCast_iff j₁_1 c p_star).mpr hj₁_1
  have hj2_eq : (j₁_2 : ZMod p_star) = (c : ZMod p_star) :=
    (ZMod.intCast_eq_intCast_iff j₁_2 c p_star).mpr hj₁_2
  have heq₁ : (c : ZMod p_star) * B + (j₀_1 : ZMod p_star) * A = 0 := by
    unfold ProjLine.mem at hmem₁
    rw [hw₁'] at hmem₁
    dsimp only at hmem₁
    push_cast at hmem₁
    rw [hj1_eq] at hmem₁
    dsimp only [A, B]
    linear_combination hmem₁
  have heq₂ : (c : ZMod p_star) * B + (j₀_2 : ZMod p_star) * A = 0 := by
    unfold ProjLine.mem at hmem₂
    rw [hw₂'] at hmem₂
    dsimp only at hmem₂
    push_cast at hmem₂
    rw [hj2_eq] at hmem₂
    dsimp only [A, B]
    linear_combination hmem₂
  have hA_ne0 : A ≠ 0 := by
    intro hA0
    rw [hA0, mul_zero, add_zero] at heq₁
    have hB0 : B = 0 := (zmod_mul_eq_zero_of_prime hp_star heq₁).resolve_left hc_ne0
    have hdetZ : (w.1 : ZMod p_star) * (w_hat.2 : ZMod p_star) -
        (w.2 : ZMod p_star) * (w_hat.1 : ZMod p_star) = 1 := by
      have hcast := congrArg (fun z : ℤ => (z : ZMod p_star)) hbez
      unfold det2 at hcast
      simpa using hcast
    have ha0 : ℓ_star.a = 0 := by
      calc ℓ_star.a
          = ℓ_star.a * ((w.1 : ZMod p_star) * (w_hat.2 : ZMod p_star) -
              (w.2 : ZMod p_star) * (w_hat.1 : ZMod p_star)) := by rw [hdetZ, mul_one]
        _ = (w_hat.2 : ZMod p_star) * A - (w.2 : ZMod p_star) * B := by dsimp only [A, B]; ring
        _ = 0 := by rw [hA0, hB0]; ring
    have hb0 : ℓ_star.b = 0 := by
      calc ℓ_star.b
          = ℓ_star.b * ((w.1 : ZMod p_star) * (w_hat.2 : ZMod p_star) -
              (w.2 : ZMod p_star) * (w_hat.1 : ZMod p_star)) := by rw [hdetZ, mul_one]
        _ = -(w_hat.1 : ZMod p_star) * A + (w.1 : ZMod p_star) * B := by dsimp only [A, B]; ring
        _ = 0 := by rw [hA0, hB0]; ring
    exact ℓ_star.nondeg.elim (fun h => h ha0) (fun h => h hb0)
  have hdiff : ((j₀_1 : ZMod p_star) - (j₀_2 : ZMod p_star)) * A = 0 := by
    linear_combination heq₁ - heq₂
  have hj0_eq : (j₀_1 : ZMod p_star) = (j₀_2 : ZMod p_star) :=
    sub_eq_zero.mp ((zmod_mul_eq_zero_of_prime hp_star hdiff).resolve_right hA_ne0)
  exact (ZMod.intCast_eq_intCast_iff j₀_1 j₀_2 p_star).mp hj0_eq

/-- **Priority #1, Step 2 (Short-Arc Bound)**:
From `j₀_1 ≡ j₀_2 (mod p_*)` and the `[1/16, 16]` phase inequalities with `exp λ_* < p_*`,
deduce `circDist ((U₁ - U₂) * ρ) < 16 * exp (-λ_*)`. -/
theorem short_arc_U_diff_lt {p_star c U₁ U₂ : ℕ} {j₀_1 j₀_2 : ℤ} {ρ lam_star : ℝ}
    (hp_exp : Real.exp lam_star < (p_star : ℝ))
    (hmod : j₀_1 ≡ j₀_2 [ZMOD (p_star : ℤ)])
    (hlo₁ : (1 : ℝ) / 16 ≤ (j₀_1 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₁ : ℤ)) : ℝ) * ρ)
    (hhi₁ : (j₀_1 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₁ : ℤ)) : ℝ) * ρ ≤ 16)
    (hlo₂ : (1 : ℝ) / 16 ≤ (j₀_2 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₂ : ℤ)) : ℝ) * ρ)
    (hhi₂ : (j₀_2 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₂ : ℤ)) : ℝ) * ρ ≤ 16) :
    circDist ((((U₁ : ℤ) - (U₂ : ℤ)) : ℝ) * ρ) < 16 * Real.exp (-lam_star) := by
  have hexp_pos : 0 < Real.exp lam_star := Real.exp_pos lam_star
  have hp_pos : (0 : ℝ) < (p_star : ℝ) := lt_trans hexp_pos hp_exp
  have hdvd : (p_star : ℤ) ∣ j₀_1 - j₀_2 := (Int.modEq_iff_dvd.mp hmod.symm)
  obtain ⟨m, hm⟩ := hdvd
  have hmR : (j₀_1 : ℝ) - (j₀_2 : ℝ) = (p_star : ℝ) * (m : ℝ) := by
    exact_mod_cast hm
  have hdiff_lt : |((j₀_1 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₁ : ℤ)) : ℝ) * ρ) -
      ((j₀_2 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₂ : ℤ)) : ℝ) * ρ)| < 16 := by
    rw [abs_lt]
    constructor <;> linarith
  have hfactor : ((j₀_1 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₁ : ℤ)) : ℝ) * ρ) -
      ((j₀_2 : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U₂ : ℤ)) : ℝ) * ρ) =
      -(p_star : ℝ) * ((((U₁ : ℤ) - (U₂ : ℤ)) : ℝ) * ρ - (m : ℝ)) := by
    push_cast
    linear_combination hmR
  rw [hfactor, abs_mul, abs_neg, abs_of_pos hp_pos] at hdiff_lt
  have hdiv : |(((U₁ : ℤ) - (U₂ : ℤ)) : ℝ) * ρ - (m : ℝ)| < 16 / (p_star : ℝ) :=
    (lt_div_iff₀ hp_pos).mpr (by linarith)
  have hbound : 16 / (p_star : ℝ) < 16 * Real.exp (-lam_star) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_lt_div_of_pos_left (by norm_num) hexp_pos hp_exp
  exact lt_of_le_of_lt (circDist_le_abs_sub_int _ m) (lt_trans hdiv hbound)

/-- Window prime product unique factorization for pairwise disjoint prime windows. -/
lemma window_prod_unique_factorization {k : ℕ} {P : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (S : Finset (Fin k)) {f g : Fin k → ℕ}
    (hf : ∀ i ∈ S, f i ∈ P i) (hg : ∀ i ∈ S, g i ∈ P i)
    (heq : (∏ i ∈ S, f i) = ∏ i ∈ S, g i) :
    ∀ i ∈ S, f i = g i := by
  intro i hi
  have hfi : (f i).Prime := hP_prime i (f i) (hf i hi)
  have hdvd : f i ∣ ∏ j ∈ S, g j := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem f hi
  obtain ⟨j, hjS, hjdvd⟩ := (hfi.prime.dvd_finsetProd_iff g).mp hdvd
  have hgj : (g j).Prime := hP_prime j (g j) (hg j hjS)
  have hfg : f i = g j := (Nat.prime_dvd_prime_iff_eq hfi hgj).mp hjdvd
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj i j hne) (hf i hi) (hfg ▸ hg j hjS)
  subst hij
  exact hfg

/-- Coprimality of active product `c` and return product `Z = ∏_{i ∈ S} q_i` when each
`q_i ∈ P i \ C_act i` and `C_act j ⊆ P j` across pairwise disjoint prime windows. -/
lemma active_prod_coprime_return_prod {k : ℕ} {P C_act : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hC_sub : ∀ i, C_act i ⊆ P i)
    (S : Finset (Fin k)) {q : Fin k → ℕ}
    (hq : ∀ i ∈ S, q i ∈ P i ∧ q i ∉ C_act i) :
    Nat.Coprime (∏ j : Fin k, ∏ p ∈ C_act j, p) (∏ i ∈ S, q i) := by
  refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
  have hqi_prime : (q i).Prime := hP_prime i (q i) (hq i hi).1
  refine (hqi_prime.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  obtain ⟨j, _, hjdvd⟩ := (hqi_prime.prime.dvd_finsetProd_iff _).mp hdvd
  obtain ⟨p, hpC, hpdvd⟩ := (hqi_prime.prime.dvd_finsetProd_iff _).mp hjdvd
  have hp_prime : p.Prime := hP_prime j p (hC_sub j hpC)
  have hqp : q i = p := (Nat.prime_dvd_prime_iff_eq hqi_prime hp_prime).mp hpdvd
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj i j hne) (hq i hi).1 (hqp ▸ hC_sub j hpC)
  subst hij
  exact (hq i hi).2 (hqp ▸ hpC)

/-- **Priority #1, Step 3 (Exact Arithmetic Recovery from `d₁ * Z₁ = d₂ * Z₂`)**:
Once `d₁ * Z₁ = d₂ * Z₂` (equivalently `U₁ = U₂`), recover `d₁ = d₂`, `Nat.gcd c U_m = d_m`,
`b₁ = b₂`, `∀ i, b₁_i i = b₂_i i`, `Z₁ = Z₂`, and `∀ i ∈ I.erase i_*, q₁ i = q₂ i`. -/
theorem partial_return_unique_recovery {k : ℕ} {P C_act : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hC_sub : ∀ i, C_act i ⊆ P i)
    (I : Finset (Fin k)) (hI : I.Nonempty)
    {T_f : ℕ} (_hTf_pos : 0 < T_f)
    (hTf_coprime : Nat.Coprime T_f (∏ j : Fin k, ∏ p ∈ C_act j, p))
    {b₁_i b₂_i q₁_i q₂_i : Fin k → ℕ}
    (hb₁ : ∀ i, b₁_i i ∈ C_act i) (hb₂ : ∀ i, b₂_i i ∈ C_act i)
    (hq₁ : ∀ i ∈ I.erase (I.max' hI), q₁_i i ∈ P i ∧ q₁_i i ∉ C_act i)
    (hq₂ : ∀ i ∈ I.erase (I.max' hI), q₂_i i ∈ P i ∧ q₂_i i ∉ C_act i)
    (hDZ_eq :
      ((∏ j : Fin k, ∏ p ∈ C_act j, p) / (∏ i : Fin k, b₁_i i)) *
        (∏ i ∈ I.erase (I.max' hI), q₁_i i) =
      ((∏ j : Fin k, ∏ p ∈ C_act j, p) / (∏ i : Fin k, b₂_i i)) *
        (∏ i ∈ I.erase (I.max' hI), q₂_i i)) :
    let c := ∏ j : Fin k, ∏ p ∈ C_act j, p
    let b₁ := ∏ i : Fin k, b₁_i i
    let b₂ := ∏ i : Fin k, b₂_i i
    let d₁ := c / b₁
    let d₂ := c / b₂
    let Z₁ := ∏ i ∈ I.erase (I.max' hI), q₁_i i
    let Z₂ := ∏ i ∈ I.erase (I.max' hI), q₂_i i
    let U₁ := d₁ * Z₁ * T_f
    let U₂ := d₂ * Z₂ * T_f
    U₁ = U₂ ∧ Nat.gcd c U₁ = d₁ ∧ Nat.gcd c U₂ = d₂ ∧
      d₁ = d₂ ∧ b₁ = b₂ ∧ (∀ i, b₁_i i = b₂_i i) ∧
      Z₁ = Z₂ ∧ (∀ i ∈ I.erase (I.max' hI), q₁_i i = q₂_i i) := by
  intro c b₁ b₂ d₁ d₂ Z₁ Z₂ U₁ U₂
  have hU_eq : U₁ = U₂ := congrArg (· * T_f) hDZ_eq
  have hc_pos : 0 < c :=
    Finset.prod_pos fun j _ => Finset.prod_pos fun p hp => (hP_prime j p (hC_sub j hp)).pos
  have hb₁_dvd : b₁ ∣ c :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Finset.dvd_prod_of_mem (fun p => p) (hb₁ i)
  have hb₂_dvd : b₂ ∣ c :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Finset.dvd_prod_of_mem (fun p => p) (hb₂ i)
  have hd₁_mul : d₁ * b₁ = c := Nat.div_mul_cancel hb₁_dvd
  have hd₂_mul : d₂ * b₂ = c := Nat.div_mul_cancel hb₂_dvd
  have hd₁_dvd : d₁ ∣ c := ⟨b₁, hd₁_mul.symm⟩
  have hd₂_dvd : d₂ ∣ c := ⟨b₂, hd₂_mul.symm⟩
  have hd₁_pos : 0 < d₁ := by
    by_contra h0
    have : d₁ = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at hd₁_mul
    exact hc_pos.ne' hd₁_mul.symm
  have hcop_Z₁ : Nat.Coprime c Z₁ :=
    active_prod_coprime_return_prod hP_prime hP_disj hC_sub (I.erase (I.max' hI)) hq₁
  have hcop_Z₂ : Nat.Coprime c Z₂ :=
    active_prod_coprime_return_prod hP_prime hP_disj hC_sub (I.erase (I.max' hI)) hq₂
  have hgcd₁ : Nat.gcd c U₁ = d₁ := by
    have hcop_ZT : Nat.Coprime c (Z₁ * T_f) := hcop_Z₁.mul_right hTf_coprime.symm
    have hU₁ : U₁ = d₁ * (Z₁ * T_f) := by dsimp only [U₁]; ring
    rw [hU₁, Nat.gcd_comm, hcop_ZT.symm.gcd_mul_right_cancel d₁, Nat.gcd_eq_left hd₁_dvd]
  have hgcd₂ : Nat.gcd c U₂ = d₂ := by
    have hcop_ZT : Nat.Coprime c (Z₂ * T_f) := hcop_Z₂.mul_right hTf_coprime.symm
    have hU₂ : U₂ = d₂ * (Z₂ * T_f) := by dsimp only [U₂]; ring
    rw [hU₂, Nat.gcd_comm, hcop_ZT.symm.gcd_mul_right_cancel d₂, Nat.gcd_eq_left hd₂_dvd]
  have hd_eq : d₁ = d₂ := by
    rw [← hgcd₁, hU_eq, hgcd₂]
  have hb_eq : b₁ = b₂ := by
    have hmul : d₁ * b₁ = d₁ * b₂ := by rw [hd₁_mul, hd_eq, hd₂_mul]
    exact Nat.eq_of_mul_eq_mul_left hd₁_pos hmul
  have hbi_eq : ∀ i, b₁_i i = b₂_i i := fun i =>
    window_prod_unique_factorization hP_prime hP_disj Finset.univ
      (fun j _ => hC_sub j (hb₁ j)) (fun j _ => hC_sub j (hb₂ j)) hb_eq i (Finset.mem_univ i)
  have hZ_eq : Z₁ = Z₂ := by
    have hDZ' : d₁ * Z₁ = d₂ * Z₂ := hDZ_eq
    rw [← hd_eq] at hDZ'
    exact Nat.eq_of_mul_eq_mul_left hd₁_pos hDZ'
  have hqi_eq : ∀ i ∈ I.erase (I.max' hI), q₁_i i = q₂_i i :=
    window_prod_unique_factorization hP_prime hP_disj (I.erase (I.max' hI))
      (fun j hj => (hq₁ j hj).1) (fun j hj => (hq₂ j hj).1) hZ_eq
  exact ⟨hU_eq, hgcd₁, hgcd₂, hd_eq, hb_eq, hbi_eq, hZ_eq, hqi_eq⟩

/-- Bundled valid partial-return transition data for a fixed state `(w, ŵ, ρ, C_act, I, p_*, ℓ_*, T_f)`. -/
structure ValidPartialReturn {k : ℕ} (P C_act : Fin k → Finset ℕ)
    (I : Finset (Fin k)) (hI : I.Nonempty)
    (w w_hat : Vec2) (ρ : ℝ) (p_star : ℕ) (ℓ_star : ProjLine p_star) (T_f : ℕ) where
  b_i : Fin k → ℕ
  q_i : Fin k → ℕ
  j₀ : ℤ
  w' : Vec2
  hb_mem : ∀ i, b_i i ∈ C_act i
  hq_mem : ∀ i ∈ I.erase (I.max' hI), q_i i ∈ P i ∧ q_i i ∉ C_act i
  hw'_eq :
    let c := ∏ j : Fin k, ∏ p ∈ C_act j, p
    let b := ∏ i : Fin k, b_i i
    let d := c / b
    let Z := ∏ i ∈ I.erase (I.max' hI), q_i i
    let U := d * Z * T_f
    let j₁ : ℤ := (c : ℤ) - (p_star : ℤ) * (U : ℤ)
    w' = (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2)
  hline : ℓ_star.mem w'
  harc_lo :
    let c := ∏ j : Fin k, ∏ p ∈ C_act j, p
    let d := c / (∏ i : Fin k, b_i i)
    let Z := ∏ i ∈ I.erase (I.max' hI), q_i i
    let U := d * Z * T_f
    (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U : ℤ)) : ℝ) * ρ
  harc_hi :
    let c := ∏ j : Fin k, ∏ p ∈ C_act j, p
    let d := c / (∏ i : Fin k, b_i i)
    let Z := ∏ i ∈ I.erase (I.max' hI), q_i i
    let U := d * Z * T_f
    (j₀ : ℝ) + (((c : ℤ) - (p_star : ℤ) * (U : ℤ)) : ℝ) * ρ ≤ 16

namespace ValidPartialReturn

variable {k : ℕ} {P C_act : Fin k → Finset ℕ} {I : Finset (Fin k)} {hI : I.Nonempty}
  {w w_hat : Vec2} {ρ : ℝ} {p_star : ℕ} {ℓ_star : ProjLine p_star} {T_f : ℕ}

def activeProd (C_act : Fin k → Finset ℕ) : ℕ :=
  ∏ j : Fin k, ∏ p ∈ C_act j, p

def b (T : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f) : ℕ :=
  ∏ i : Fin k, T.b_i i

def d (T : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f) : ℕ :=
  activeProd C_act / T.b

def Z (T : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f) : ℕ :=
  ∏ i ∈ I.erase (I.max' hI), T.q_i i

def U (T : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f) : ℕ :=
  T.d * T.Z * T_f

lemma det2_eq (hbez : det2 w w_hat = 1)
    (T : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f) :
    det2 w T.w' = (activeProd C_act : ℤ) - (p_star : ℤ) * (T.U : ℤ) :=
  (det2_eq_iff_linear_comb hbez _).mpr ⟨T.j₀, T.hw'_eq⟩

end ValidPartialReturn

/-- **PRIORITY #1 KERNEL VERIFICATION (`link-raw` for ALL `1 ≤ |I| ≤ k`)**:
Given pairwise disjoint prime windows `P`, Bézout pair `det2 w ŵ = 1`, active product `c`,
non-empty return subset `I` with `i_* = max I`, reactivated prime `p_* ∈ P i_*` with
`p_* > 16`, `exp λ_* < p_*`, `p_* ∤ c`, projective line `ℓ_* : ProjLine p_*`, fixed
birth product `T_f > 0` coprime to `c`, and Test 2 separation for `T_f`, ANY TWO valid
partial-return transitions `T₁, T₂` MUST BE IDENTICAL:
`U₁ = U₂`, `d₁ = d₂`, `b₁ = b₂`, `∀ i, b₁_i i = b₂_i i`, `Z₁ = Z₂`,
`∀ i ∈ I.erase i_*, q₁_i i = q₂_i i`, `j₀_1 = j₀_2`, and `w₁' = w₂'`. -/
theorem partial_return_unique_transition {k : ℕ}
    {P C_act : Fin k → Finset ℕ}
    (hP_prime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hC_sub : ∀ i, C_act i ⊆ P i)
    {w w_hat : Vec2} (hbez : det2 w w_hat = 1) {ρ lam_star : ℝ}
    (I : Finset (Fin k)) (hI : I.Nonempty)
    {p_star : ℕ} (hp_star_mem : p_star ∈ P (I.max' hI))
    (hp_star_gt : 16 < p_star)
    (hp_star_exp : Real.exp lam_star < (p_star : ℝ))
    (hp_star_ndvd : ¬ p_star ∣ ValidPartialReturn.activeProd C_act)
    (ℓ_star : ProjLine p_star)
    {T_f : ℕ} (hTf_pos : 0 < T_f)
    (hTf_coprime : Nat.Coprime T_f (ValidPartialReturn.activeProd C_act))
    (T₁ T₂ : ValidPartialReturn P C_act I hI w w_hat ρ p_star ℓ_star T_f)
    (hTest2 : T₁.d * T₁.Z ≠ T₂.d * T₂.Z →
      100 * Real.exp (-lam_star) ≤
        circDist ((((T₁.d * T₁.Z : ℕ) : ℤ) - ((T₂.d * T₂.Z : ℕ) : ℤ) : ℝ) * (T_f : ℝ) * ρ)) :
    T₁.U = T₂.U ∧ T₁.d = T₂.d ∧ T₁.b = T₂.b ∧ (∀ i, T₁.b_i i = T₂.b_i i) ∧
      T₁.Z = T₂.Z ∧ (∀ i ∈ I.erase (I.max' hI), T₁.q_i i = T₂.q_i i) ∧
      T₁.j₀ = T₂.j₀ ∧ T₁.w' = T₂.w' := by
  let c := ValidPartialReturn.activeProd C_act
  have hp_prime : p_star.Prime := hP_prime (I.max' hI) p_star hp_star_mem
  have hp_ndvdZ : ¬ (p_star : ℤ) ∣ (c : ℤ) := by
    exact_mod_cast hp_star_ndvd
  -- Step 1: affine line uniqueness mod p_*
  have hj₁_1 : ((c : ℤ) - (p_star : ℤ) * (T₁.U : ℤ)) ≡ (c : ℤ) [ZMOD (p_star : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(T₁.U : ℤ), by ring⟩
  have hj₁_2 : ((c : ℤ) - (p_star : ℤ) * (T₂.U : ℤ)) ≡ (c : ℤ) [ZMOD (p_star : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(T₂.U : ℤ), by ring⟩
  have hj₀_mod : T₁.j₀ ≡ T₂.j₀ [ZMOD (p_star : ℤ)] :=
    affine_line_unique_j0_mod hp_prime hbez hp_ndvdZ ℓ_star
      T₁.hw'_eq T₂.hw'_eq hj₁_1 hj₁_2 T₁.hline T₂.hline
  -- Step 2: short-arc bound
  have hshort : circDist ((((T₁.U : ℤ) - (T₂.U : ℤ)) : ℝ) * ρ) < 16 * Real.exp (-lam_star) :=
    short_arc_U_diff_lt hp_star_exp hj₀_mod T₁.harc_lo T₁.harc_hi T₂.harc_lo T₂.harc_hi
  -- Combine Step 2 with Test 2 to force d₁ * Z₁ = d₂ * Z₂
  have hDZ_eq : T₁.d * T₁.Z = T₂.d * T₂.Z := by
    by_contra hne
    have hsep := hTest2 hne
    have hEq_arg : ((((T₁.U : ℤ) - (T₂.U : ℤ)) : ℝ) * ρ) =
        ((((T₁.d * T₁.Z : ℕ) : ℤ) - ((T₂.d * T₂.Z : ℕ) : ℤ) : ℝ) * (T_f : ℝ) * ρ) := by
      dsimp only [ValidPartialReturn.U]
      push_cast
      ring
    rw [hEq_arg] at hshort
    have hexp_pos : 0 < Real.exp (-lam_star) := Real.exp_pos _
    linarith
  -- Step 3: unique arithmetic recovery
  have hrec := partial_return_unique_recovery hP_prime hP_disj hC_sub I hI
    hTf_pos hTf_coprime T₁.hb_mem T₂.hb_mem T₁.hq_mem T₂.hq_mem hDZ_eq
  obtain ⟨hU_eq, _, _, hd_eq, hb_eq, hbi_eq, hZ_eq, hqi_eq⟩ := hrec
  have hU_eq' : T₁.U = T₂.U := hU_eq
  -- Step 4: recover j₀_1 = j₀_2 and w₁' = w₂' using p_* > 16
  have hj₀_eq : T₁.j₀ = T₂.j₀ := by
    have hlo₁ := T₁.harc_lo
    have hhi₁ := T₁.harc_hi
    have hlo₂ := T₂.harc_lo
    have hhi₂ := T₂.harc_hi
    change (1 : ℝ) / 16 ≤ (T₁.j₀ : ℝ) + (((c : ℤ) - (p_star : ℤ) * (T₁.U : ℤ)) : ℝ) * ρ at hlo₁
    change (T₁.j₀ : ℝ) + (((c : ℤ) - (p_star : ℤ) * (T₁.U : ℤ)) : ℝ) * ρ ≤ 16 at hhi₁
    change (1 : ℝ) / 16 ≤ (T₂.j₀ : ℝ) + (((c : ℤ) - (p_star : ℤ) * (T₂.U : ℤ)) : ℝ) * ρ at hlo₂
    change (T₂.j₀ : ℝ) + (((c : ℤ) - (p_star : ℤ) * (T₂.U : ℤ)) : ℝ) * ρ ≤ 16 at hhi₂
    rw [hU_eq'] at hlo₁ hhi₁
    have hdiffR : |(T₁.j₀ : ℝ) - (T₂.j₀ : ℝ)| < 16 := by
      rw [abs_lt]; constructor <;> linarith
    have hdiffZ : |T₁.j₀ - T₂.j₀| < 16 := by exact_mod_cast hdiffR
    have hdvd : (p_star : ℤ) ∣ T₁.j₀ - T₂.j₀ := Int.modEq_iff_dvd.mp hj₀_mod.symm
    by_contra hne
    have hsub_ne : T₁.j₀ - T₂.j₀ ≠ 0 := sub_ne_zero.mpr hne
    have hdvd_abs : (p_star : ℤ) ∣ |T₁.j₀ - T₂.j₀| := by
      rcases le_total 0 (T₁.j₀ - T₂.j₀) with hnn | hnp
      · rwa [abs_of_nonneg hnn]
      · rw [abs_of_nonpos hnp]; exact hdvd.neg_right
    have hle : (p_star : ℤ) ≤ |T₁.j₀ - T₂.j₀| := Int.le_of_dvd (abs_pos.mpr hsub_ne) hdvd_abs
    have hgt : (16 : ℤ) < (p_star : ℤ) := by exact_mod_cast hp_star_gt
    omega
  have hw'_eq : T₁.w' = T₂.w' := by
    rw [T₁.hw'_eq, T₂.hw'_eq]
    change (((c : ℤ) - (p_star : ℤ) * (T₁.U : ℤ)) * w_hat.1 + T₁.j₀ * w.1,
            ((c : ℤ) - (p_star : ℤ) * (T₁.U : ℤ)) * w_hat.2 + T₁.j₀ * w.2) =
           (((c : ℤ) - (p_star : ℤ) * (T₂.U : ℤ)) * w_hat.1 + T₂.j₀ * w.1,
            ((c : ℤ) - (p_star : ℤ) * (T₂.U : ℤ)) * w_hat.2 + T₂.j₀ * w.2)
    rw [hU_eq', hj₀_eq]
  exact ⟨hU_eq, hd_eq, hb_eq, hbi_eq, hZ_eq, hqi_eq, hj₀_eq, hw'_eq⟩

end PartialReturnUniqueness

/-! ## Part C.1: Weighted Inner Product, Adjoint Kernel & Weighted Schur Test -/

section WeightedSchur

variable {S : Type*} [Fintype S]

/-- Weighted inner product `⟨f, g⟩_μ = ∑ s, μ(s) * conj(f s) * g s`. -/
def weightedInner (μ : S → ℝ) (f g : S → ℂ) : ℂ :=
  ∑ s : S, (μ s : ℂ) * star (f s) * g s

/-- Weighted `L²(μ)` norm squared `‖f‖_μ² = ∑ s, μ(s) * ‖f s‖²`. -/
noncomputable def weightedNormSq (μ : S → ℝ) (f : S → ℂ) : ℝ :=
  ∑ s : S, μ s * ‖f s‖ ^ 2

/-- Finite kernel operator `(T f)(s) = ∑ s', K s s' * f s'`. -/
def kernelOp (K : S → S → ℂ) (f : S → ℂ) : S → ℂ :=
  fun s => ∑ s' : S, K s s' * f s'

/-- Weighted adjoint kernel `K^*(s, s') = (μ s' / μ s) * conj(K s' s)`. -/
noncomputable def adjointKernel (μ : S → ℝ) (K : S → S → ℂ) : S → S → ℂ :=
  fun s s' => ((μ s' / μ s : ℝ) : ℂ) * star (K s' s)

lemma weightedInner_self_re (μ : S → ℝ) (f : S → ℂ) :
    (weightedInner μ f f).re = weightedNormSq μ f := by
  unfold weightedInner weightedNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmul : star (f s) * f s = ((‖f s‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hmul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact adjoint identity `⟨T f, g⟩_μ = ⟨f, T^* g⟩_μ`. -/
theorem weightedInner_kernelOp_eq_adjoint {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    (K : S → S → ℂ) (f g : S → ℂ) :
    weightedInner μ (kernelOp K f) g =
      weightedInner μ f (kernelOp (adjointKernel μ K) g) := by
  unfold weightedInner kernelOp adjointKernel
  calc ∑ s : S, (μ s : ℂ) * star (∑ s' : S, K s s' * f s') * g s
      = ∑ s : S, ∑ s' : S, (μ s : ℂ) * star (K s s') * star (f s') * g s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [star_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [star_mul, mul_comm (star (f s')) (star (K s s'))]
        ring
    _ = ∑ s' : S, ∑ s : S, (μ s : ℂ) * star (K s s') * star (f s') * g s :=
        Finset.sum_comm
    _ = ∑ s' : S, (μ s' : ℂ) * star (f s') *
          ∑ s : S, ((μ s / μ s' : ℝ) : ℂ) * star (K s s') * g s := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hμ' : (μ s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ s').ne'
        push_cast
        field_simp [hμ']

/-- **Weighted Schur Test**:
If `∀ s, ∑ s', ‖K s s'‖ ≤ R_row` and `∀ s', ∑ s, (μ s / μ s') * ‖K s s'‖ ≤ C_col`,
then `‖T f‖_μ² ≤ R_row * C_col * ‖f‖_μ²`. -/
theorem weighted_schur_test {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    (K : S → S → ℂ) {R_row C_col : ℝ}
    (hrow : ∀ s, ∑ s' : S, ‖K s s'‖ ≤ R_row)
    (hcol : ∀ s', ∑ s : S, (μ s / μ s') * ‖K s s'‖ ≤ C_col)
    (f : S → ℂ) :
    weightedNormSq μ (kernelOp K f) ≤ R_row * C_col * weightedNormSq μ f := by
  by_cases hEmpty : IsEmpty S
  · unfold weightedNormSq
    simp
  · rw [not_isEmpty_iff] at hEmpty
    obtain ⟨s₀⟩ := hEmpty
    have hR_nonneg : 0 ≤ R_row :=
      le_trans (Finset.sum_nonneg fun s' _ => norm_nonneg _) (hrow s₀)
    have hpt : ∀ s : S,
        ‖kernelOp K f s‖ ^ 2 ≤ R_row * ∑ s' : S, ‖K s s'‖ * ‖f s'‖ ^ 2 := by
      intro s
      have htri : ‖kernelOp K f s‖ ≤ ∑ s' : S, ‖K s s'‖ * ‖f s'‖ := by
        calc ‖∑ s' : S, K s s' * f s'‖
            ≤ ∑ s' : S, ‖K s s' * f s'‖ := norm_sum_le _ _
          _ = ∑ s' : S, ‖K s s'‖ * ‖f s'‖ := by
              refine Finset.sum_congr rfl fun s' _ => norm_mul _ _
      have hsq : ‖kernelOp K f s‖ ^ 2 ≤ (∑ s' : S, ‖K s s'‖ * ‖f s'‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hrewrite : ∑ s' : S, ‖K s s'‖ * ‖f s'‖ =
          ∑ s' : S, Real.sqrt ‖K s s'‖ * (Real.sqrt ‖K s s'‖ * ‖f s'‖) := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset S))
        (f := fun s' => Real.sqrt ‖K s s'‖)
        (g := fun s' => Real.sqrt ‖K s s'‖ * ‖f s'‖)
      have hsum1 : ∑ s' : S, (Real.sqrt ‖K s s'‖) ^ 2 = ∑ s' : S, ‖K s s'‖ :=
        Finset.sum_congr rfl fun s' _ => Real.sq_sqrt (norm_nonneg _)
      have hsum2 : ∑ s' : S, (Real.sqrt ‖K s s'‖ * ‖f s'‖) ^ 2 =
          ∑ s' : S, ‖K s s'‖ * ‖f s'‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [hsum1, hsum2, ← hrewrite] at hcs
      have hsum2_nonneg : 0 ≤ ∑ s' : S, ‖K s s'‖ * ‖f s'‖ ^ 2 :=
        Finset.sum_nonneg fun s' _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
      exact le_trans (le_trans hsq hcs) (mul_le_mul_of_nonneg_right (hrow s) hsum2_nonneg)
    unfold weightedNormSq
    calc ∑ s : S, μ s * ‖kernelOp K f s‖ ^ 2
        ≤ ∑ s : S, μ s * (R_row * ∑ s' : S, ‖K s s'‖ * ‖f s'‖ ^ 2) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (le_of_lt (hμ s))
      _ = R_row * ∑ s : S, ∑ s' : S, μ s * (‖K s s'‖ * ‖f s'‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← mul_assoc, mul_comm (μ s) R_row, mul_assoc, Finset.mul_sum]
      _ = R_row * ∑ s' : S, ∑ s : S, μ s * (‖K s s'‖ * ‖f s'‖ ^ 2) := by
          rw [Finset.sum_comm]
      _ = R_row * ∑ s' : S, (∑ s : S, (μ s / μ s') * ‖K s s'‖) * (μ s' * ‖f s'‖ ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hμ' : μ s' ≠ 0 := (hμ s').ne'
          field_simp [hμ']
      _ ≤ R_row * ∑ s' : S, C_col * (μ s' * ‖f s'‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ => ?_) hR_nonneg
          exact mul_le_mul_of_nonneg_right (hcol s') (mul_nonneg (le_of_lt (hμ s')) (sq_nonneg _))
      _ = R_row * C_col * ∑ s' : S, μ s' * ‖f s'‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]

end WeightedSchur

/-! ## Part C.2: PRIORITY #2 — Undamped Lifetime History, Weight Identity & Adjoint Swap -/

section UndampedLifetimes

/-- Normalized window prime weight `ν_i(p) = V_i⁻¹ / (p + 1)`. -/
noncomputable def primeWeight (V : ℝ) (p : ℕ) : ℝ := V⁻¹ / ((p : ℝ) + 1)

lemma primeWeight_ne_zero {V : ℝ} (hV : V ≠ 0) (p : ℕ) : primeWeight V p ≠ 0 := by
  unfold primeWeight
  have hp : (p : ℝ) + 1 ≠ 0 := by positivity
  exact div_ne_zero (inv_ne_zero hV) hp

/-- Exact `D / d` gasket edge-weight normalization identity from `lean形式化计划书.md` §2.1:
`D⁻¹ * ((J+1)!)^k / V^(J+1) * (J+1)^(-k) * V⁻¹ * (D / d) = V^(-2) * (J!)^k / (d * V^J)`. -/
theorem gasket_edge_weight_identity (k J : ℕ) {D d V : ℝ}
    (hD : D ≠ 0) (hd : d ≠ 0) (hV : V ≠ 0) :
    D⁻¹ * ((((J + 1).factorial : ℝ) ^ k) / V ^ (J + 1)) *
        ((J + 1 : ℝ) ^ (-(k : ℤ))) * V⁻¹ * (D / d) =
      V ^ (-2 : ℤ) * (((J.factorial : ℝ) ^ k) / (d * V ^ J)) := by
  have hJ1 : (J + 1 : ℝ) ≠ 0 := by positivity
  have hfac : ((J + 1).factorial : ℝ) = ((J + 1 : ℝ)) * (J.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  rw [hfac, mul_pow, zpow_neg, zpow_natCast, zpow_neg, zpow_ofNat, pow_succ]
  have hpowJ : ((J + 1 : ℝ) ^ k) ≠ 0 := pow_ne_zero k hJ1
  have hpowV : V ^ J ≠ 0 := pow_ne_zero J hV
  field_simp [hD, hd, hV, hpowJ, hpowV]

/-- Closed active path of length `2 * R` across `k` prime windows of size `J + 1`,
where each step replaces one prime `b_{t,i} ∈ c_{t,i}` by one prime `a_{t,i} ∉ c_{t,i}`. -/
structure ClosedActivePath (k J R : ℕ) where
  c : Fin (2 * R + 1) → Fin k → Finset ℕ
  a : Fin (2 * R) → Fin k → ℕ
  b : Fin (2 * R) → Fin k → ℕ
  hclosed : c (Fin.last (2 * R)) = c 0
  hcard : ∀ t i, (c t i).card = J + 1
  hb_mem : ∀ t i, b t i ∈ c t.castSucc i
  ha_notMem : ∀ t i, a t i ∉ c t.castSucc i
  hstep : ∀ t i, c t.succ i = insert (a t i) ((c t.castSucc i).erase (b t i))

namespace ClosedActivePath

variable {k J R : ℕ} (P : ClosedActivePath k J R)

lemma a_ne_b (t : Fin (2 * R)) (i : Fin k) : P.a t i ≠ P.b t i :=
  fun h => P.ha_notMem t i (h ▸ P.hb_mem t i)

lemma a_mem_succ (t : Fin (2 * R)) (i : Fin k) : P.a t i ∈ P.c t.succ i := by
  rw [P.hstep]
  exact Finset.mem_insert_self _ _

lemma b_notMem_succ (t : Fin (2 * R)) (i : Fin k) : P.b t i ∉ P.c t.succ i := by
  rw [P.hstep, Finset.mem_insert, Finset.mem_erase]
  push Not
  exact ⟨(P.a_ne_b t i).symm, fun h => (h rfl).elim⟩

lemma mem_succ_iff (t : Fin (2 * R)) (i : Fin k) (p : ℕ) :
    p ∈ P.c t.succ i ↔ p = P.a t i ∨ (p ≠ P.b t i ∧ p ∈ P.c t.castSucc i) := by
  rw [P.hstep, Finset.mem_insert, Finset.mem_erase]

/-- All primes appearing in window `i` along the closed path. -/
def visitedPrimes (i : Fin k) : Finset ℕ :=
  P.c 0 i ∪ Finset.univ.image (fun t : Fin (2 * R) => P.a t i)

lemma mem_visitedPrimes_iff (i : Fin k) (p : ℕ) :
    p ∈ P.visitedPrimes i ↔ ∃ t : Fin (2 * R + 1), p ∈ P.c t i := by
  constructor
  · intro hp
    rw [visitedPrimes, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with h0 | ⟨t, _, rfl⟩
    · exact ⟨0, h0⟩
    · exact ⟨t.succ, P.a_mem_succ t i⟩
  · rintro ⟨t, ht⟩
    induction t using Fin.induction with
    | zero => exact Finset.mem_union_left _ ht
    | succ t ih =>
      rcases (P.mem_succ_iff t i p).mp ht with rfl | ⟨_, hprev⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
      · exact ih hprev

/-- Canonical storage set `S_t`: windows `i` whose leaving prime `b_{t,i}` reappears later. -/
def storeSet (t : Fin (2 * R)) : Finset (Fin k) :=
  Finset.univ.filter fun i =>
    ∃ u : Fin (2 * R + 1), t.succ.val < u.val ∧ P.b t i ∈ P.c u i

/-- Canonical reactivation set `I_t`: windows `i` whose entering prime `a_{t,i}` appeared earlier. -/
def returnSet (t : Fin (2 * R)) : Finset (Fin k) :=
  Finset.univ.filter fun i =>
    ∃ u : Fin (2 * R + 1), u.val ≤ t.val ∧ P.a t i ∈ P.c u i

/-- Canonical memory set `m_t(i)` at time `t`: primes inactive at `t` that appeared before `t`
and reappear after `t`. -/
def memSet (t : Fin (2 * R + 1)) (i : Fin k) : Finset ℕ :=
  (P.visitedPrimes i).filter fun p =>
    p ∉ P.c t i ∧
    (∃ u : Fin (2 * R + 1), u.val ≤ t.val ∧ p ∈ P.c u i) ∧
    (∃ v : Fin (2 * R + 1), t.val ≤ v.val ∧ p ∈ P.c v i)

/-- Number of active runs `κ_p` of prime `p` in window `i`: initial presence + entries. -/
def runCount (i : Fin k) (p : ℕ) : ℕ :=
  (if p ∈ P.c 0 i then 1 else 0) + (Finset.univ.filter fun t : Fin (2 * R) => P.a t i = p).card

lemma mem_storeSet_iff_exists_later_entry (t : Fin (2 * R)) (i : Fin k) :
    i ∈ P.storeSet t ↔ ∃ t' : Fin (2 * R), t < t' ∧ P.a t' i = P.b t i := by
  simp only [storeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu_gt, hu_mem⟩
    -- Take the least `u > t.succ` with `P.b t i ∈ P.c u i`
    let S : Finset (Fin (2 * R + 1)) :=
      Finset.univ.filter fun v => t.succ.val < v.val ∧ P.b t i ∈ P.c v i
    have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_gt, hu_mem⟩⟩
    let u₀ := S.min' hS
    have hu₀_mem : u₀ ∈ S := Finset.min'_mem S hS
    have hu₀_gt : t.succ.val < u₀.val := (Finset.mem_filter.mp hu₀_mem).2.1
    have hu₀_in : P.b t i ∈ P.c u₀ i := (Finset.mem_filter.mp hu₀_mem).2.2
    have hu₀_pos : 0 < u₀.val := by omega
    let t' : Fin (2 * R) := ⟨u₀.val - 1, by omega⟩
    have ht'_succ : t'.succ = u₀ := by ext; simp [t']; omega
    have ht_lt : t < t' := by
      change t.val < t'.val
      simp only [t', Fin.val_succ] at hu₀_gt ⊢
      omega
    have hnot_prev : P.b t i ∉ P.c t'.castSucc i := by
      by_cases heq : t'.castSucc = t.succ
      · rw [heq]; exact P.b_notMem_succ t i
      · intro hprev
        have hgt : t.succ.val < t'.castSucc.val := by
          have hne_val : t'.castSucc.val ≠ t.succ.val := fun h => heq (Fin.ext h)
          have hcast : t'.castSucc.val = u₀.val - 1 := rfl
          have hsucc : t.succ.val = t.val + 1 := rfl
          omega
        have hmemS : t'.castSucc ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hprev⟩
        have hle := Finset.min'_le S t'.castSucc hmemS
        have hle' : u₀.val ≤ t'.castSucc.val := hle
        have hcast : t'.castSucc.val = u₀.val - 1 := rfl
        omega
    rw [← ht'_succ, P.mem_succ_iff] at hu₀_in
    rcases hu₀_in with ha_eq | ⟨_, hprev⟩
    · exact ⟨t', ht_lt, ha_eq.symm⟩
    · exact absurd hprev hnot_prev
  · rintro ⟨t', ht_lt, ha_eq⟩
    refine ⟨t'.succ, ?_, ha_eq ▸ P.a_mem_succ t' i⟩
    have : t.val < t'.val := ht_lt
    simp only [Fin.val_succ]
    omega

lemma mem_returnSet_iff_exists_earlier_exit (t : Fin (2 * R)) (i : Fin k) :
    i ∈ P.returnSet t ↔
      P.a t i ∈ P.c 0 i ∨ ∃ t' : Fin (2 * R), t' < t ∧ P.b t' i = P.a t i := by
  simp only [returnSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu_le, hu_mem⟩
    by_cases h0 : P.a t i ∈ P.c 0 i
    · exact Or.inl h0
    · right
      -- Take the greatest `v ≤ t` with `P.a t i ∈ P.c v i`
      let S : Finset (Fin (2 * R + 1)) :=
        Finset.univ.filter fun v => v.val ≤ t.val ∧ P.a t i ∈ P.c v i
      have hS : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_le, hu_mem⟩⟩
      let v₀ := S.max' hS
      have hv₀_mem : v₀ ∈ S := Finset.max'_mem S hS
      have hv₀_le : v₀.val ≤ t.val := (Finset.mem_filter.mp hv₀_mem).2.1
      have hv₀_in : P.a t i ∈ P.c v₀ i := (Finset.mem_filter.mp hv₀_mem).2.2
      have hv₀_lt : v₀.val < t.val := by
        by_contra hge
        have heq : v₀ = t.castSucc := Fin.ext (by simp; omega)
        exact P.ha_notMem t i (heq ▸ hv₀_in)
      let t' : Fin (2 * R) := ⟨v₀.val, by omega⟩
      have ht'_cast : t'.castSucc = v₀ := by ext; rfl
      have hnot_succ : P.a t i ∉ P.c t'.succ i := by
        intro hsucc
        have hle' : t'.succ.val ≤ t.val := by simp [t']; omega
        have hmemS : t'.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle', hsucc⟩
        have hle_max := Finset.le_max' S t'.succ hmemS
        have : t'.succ.val ≤ v₀.val := hle_max
        simp [t'] at this
      have hb_eq : P.b t' i = P.a t i := by
        by_contra hne
        have : P.a t i ∈ P.c t'.succ i :=
          (P.mem_succ_iff t' i (P.a t i)).mpr (Or.inr ⟨Ne.symm hne, ht'_cast ▸ hv₀_in⟩)
        exact hnot_succ this
      exact ⟨t', hv₀_lt, hb_eq⟩
  · rintro (h0 | ⟨t', ht_lt, hb_eq⟩)
    · exact ⟨0, Nat.zero_le _, h0⟩
    · exact ⟨t'.castSucc, le_of_lt ht_lt, hb_eq ▸ P.hb_mem t' i⟩

/-- Exact closure at `t = 0`: `m_0 = ∅`. -/
theorem memSet_zero (i : Fin k) : P.memSet 0 i = ∅ := by
  ext p
  simp only [memSet, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_, hnot0, ⟨u, hu_le, hu_mem⟩, _⟩
  have hu0 : u = 0 := Fin.ext (by simpa using hu_le)
  exact hnot0 (hu0 ▸ hu_mem)

/-- Exact closure at `t = 2R`: `m_{2R} = ∅`. -/
theorem memSet_last (i : Fin k) : P.memSet (Fin.last (2 * R)) i = ∅ := by
  ext p
  simp only [memSet, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_, hnotLast, _, ⟨v, hv_ge, hv_mem⟩⟩
  have hvLast : v = Fin.last (2 * R) := Fin.ext (by simp [Fin.val_last] at hv_ge ⊢; omega)
  exact hnotLast (hvLast ▸ hv_mem)

/-- Memory `m_t(i)` is always disjoint from active set `c_t(i)`. -/
lemma memSet_disjoint_active (t : Fin (2 * R + 1)) (i : Fin k) :
    Disjoint (P.c t i) (P.memSet t i) := by
  rw [Finset.disjoint_left]
  intro p hpc hpm
  exact (Finset.mem_filter.mp hpm).2.1 hpc

/-- Entering prime `a_{t,i}` is in memory `m_t(i)` iff `i ∈ I_t`. -/
lemma returnSet_iff_mem_memSet (t : Fin (2 * R)) (i : Fin k) :
    i ∈ P.returnSet t ↔ P.a t i ∈ P.memSet t.castSucc i := by
  simp only [returnSet, memSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu_le, hu_mem⟩
    refine ⟨(P.mem_visitedPrimes_iff i (P.a t i)).mpr ⟨t.succ, P.a_mem_succ t i⟩,
      P.ha_notMem t i, ⟨u, by simpa using hu_le, hu_mem⟩,
      ⟨t.succ, by simp, P.a_mem_succ t i⟩⟩
  · rintro ⟨_, _, ⟨u, hu_le, hu_mem⟩, _⟩
    exact ⟨u, by simpa using hu_le, hu_mem⟩

/-- Exact canonical memory update step `m_t ↦ m_{t+1}` driven by `(S_t, I_t)`. -/
theorem memSet_succ (t : Fin (2 * R)) (i : Fin k) :
    P.memSet t.succ i =
      (if i ∈ P.storeSet t then insert (P.b t i) else id)
        (if i ∈ P.returnSet t then (P.memSet t.castSucc i).erase (P.a t i)
          else P.memSet t.castSucc i) := by
  ext p
  have hmem_rhs : p ∈ (if i ∈ P.storeSet t then insert (P.b t i) else id)
      (if i ∈ P.returnSet t then (P.memSet t.castSucc i).erase (P.a t i)
        else P.memSet t.castSucc i) ↔
      (p = P.b t i ∧ i ∈ P.storeSet t) ∨ (p ≠ P.a t i ∧ p ∈ P.memSet t.castSucc i) := by
    by_cases hS : i ∈ P.storeSet t
    · by_cases hI : i ∈ P.returnSet t
      · simp [hS, hI]
      · have ha_not : P.a t i ∉ P.memSet t.castSucc i :=
          fun h => hI ((P.returnSet_iff_mem_memSet t i).mpr h)
        simp only [hS, hI, ↓reduceIte, Finset.mem_insert, and_true]
        constructor
        · rintro (rfl | hmem)
          · exact Or.inl rfl
          · exact Or.inr ⟨fun heq => ha_not (heq ▸ hmem), hmem⟩
        · rintro (rfl | ⟨_, hmem⟩)
          · exact Or.inl rfl
          · exact Or.inr hmem
    · by_cases hI : i ∈ P.returnSet t
      · simp [hS, hI]
      · have ha_not : P.a t i ∉ P.memSet t.castSucc i :=
          fun h => hI ((P.returnSet_iff_mem_memSet t i).mpr h)
        simp only [hS, hI, ↓reduceIte, id_eq, and_false, false_or]
        exact ⟨fun hmem => ⟨fun heq => ha_not (heq ▸ hmem), hmem⟩, fun h => h.2⟩
  rw [hmem_rhs]
  by_cases hpa : p = P.a t i
  · subst hpa
    simp only [P.a_ne_b t i, false_and, ne_eq, not_true_eq_false, or_self, iff_false]
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.1 (P.a_mem_succ t i)
  · by_cases hpb : p = P.b t i
    · subst hpb
      have hb_not_m : P.b t i ∉ P.memSet t.castSucc i :=
        Finset.disjoint_left.mp (P.memSet_disjoint_active t.castSucc i) (P.hb_mem t i)
      simp only [true_and, hb_not_m, and_false, or_false]
      simp only [memSet, storeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, _, ⟨v, hv_ge, hv_mem⟩⟩
        refine ⟨v, ?_, hv_mem⟩
        have hv_ne : v ≠ t.succ := fun h => P.b_notMem_succ t i (h ▸ hv_mem)
        have : v.val ≠ t.succ.val := fun h => hv_ne (Fin.ext h)
        omega
      · rintro ⟨u, hu_gt, hu_mem⟩
        refine ⟨(P.mem_visitedPrimes_iff i (P.b t i)).mpr ⟨t.castSucc, P.hb_mem t i⟩,
          P.b_notMem_succ t i,
          ⟨t.castSucc, by simp, P.hb_mem t i⟩,
          ⟨u, le_of_lt hu_gt, hu_mem⟩⟩
    · simp only [hpb, false_and, false_or, ne_eq, hpa, not_false_eq_true, true_and]
      simp only [memSet, Finset.mem_filter]
      have hc_iff : p ∈ P.c t.succ i ↔ p ∈ P.c t.castSucc i := by
        rw [P.mem_succ_iff]
        simp [hpa, hpb]
      constructor
      · rintro ⟨hvis, hnot_succ, ⟨u, hu_le, hu_mem⟩, ⟨v, hv_ge, hv_mem⟩⟩
        have hnot_cur : p ∉ P.c t.castSucc i := fun h => hnot_succ (hc_iff.mpr h)
        refine ⟨hvis, hnot_cur, ?_, ⟨v, by simp only [Fin.val_castSucc, Fin.val_succ] at hv_ge ⊢; omega, hv_mem⟩⟩
        refine ⟨u, ?_, hu_mem⟩
        have hu_ne : u ≠ t.succ := fun h => hnot_succ (h ▸ hu_mem)
        have : u.val ≠ t.succ.val := fun h => hu_ne (Fin.ext h)
        simp only [Fin.val_castSucc, Fin.val_succ] at hu_le this ⊢
        omega
      · rintro ⟨hvis, hnot_cur, ⟨u, hu_le, hu_mem⟩, ⟨v, hv_ge, hv_mem⟩⟩
        have hnot_succ : p ∉ P.c t.succ i := fun h => hnot_cur (hc_iff.mp h)
        refine ⟨hvis, hnot_succ,
          ⟨u, by simp only [Fin.val_castSucc, Fin.val_succ] at hu_le ⊢; omega, hu_mem⟩, ?_⟩
        refine ⟨v, ?_, hv_mem⟩
        have hv_ne : v ≠ t.castSucc := fun h => hnot_cur (h ▸ hv_mem)
        have : v.val ≠ t.castSucc.val := fun h => hv_ne (Fin.ext h)
        simp only [Fin.val_castSucc, Fin.val_succ] at hv_ge this ⊢
        omega

lemma memSet_card_le_val (t : Fin (2 * R + 1)) (i : Fin k) :
    (P.memSet t i).card ≤ t.val := by
  induction t using Fin.induction with
  | zero => simp [P.memSet_zero]
  | succ t ih =>
    have hsub : P.memSet t.succ i ⊆ insert (P.b t i) (P.memSet t.castSucc i) := by
      rw [P.memSet_succ]
      intro p hp
      by_cases hS : i ∈ P.storeSet t <;> by_cases hI : i ∈ P.returnSet t <;> simp [hS, hI] at hp ⊢
      · rcases hp with rfl | ⟨_, hmem⟩
        · exact Or.inl rfl
        · exact Or.inr hmem
      · exact hp
      · exact Or.inr hp.2
      · exact Or.inr hp
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

lemma memSet_card_le_rev (t : Fin (2 * R + 1)) (i : Fin k) :
    (P.memSet t i).card ≤ 2 * R - t.val := by
  induction t using Fin.reverseInduction with
  | last => simp [P.memSet_last]
  | cast t ih =>
    have hsub : P.memSet t.castSucc i ⊆ insert (P.a t i) (P.memSet t.succ i) := by
      intro p hp
      by_cases hpa : p = P.a t i
      · exact Finset.mem_insert.mpr (Or.inl hpa)
      · refine Finset.mem_insert_of_mem ?_
        rw [P.memSet_succ]
        by_cases hS : i ∈ P.storeSet t <;> by_cases hI : i ∈ P.returnSet t <;> simp [hS, hI, hpa, hp]
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

/-- Sharp per-window memory bound `|m_t(i)| ≤ R` at every step `t`. -/
theorem memSet_card_le_R (t : Fin (2 * R + 1)) (i : Fin k) :
    (P.memSet t i).card ≤ R := by
  have h1 := P.memSet_card_le_val t i
  have h2 := P.memSet_card_le_rev t i
  omega

/-- Memory cap `M_0 = 2 * k * R + 1` NEVER triggers: `∑ i, |m_t(i)| ≤ k * R ≤ 2 * k * R`. -/
theorem memSet_total_card_le (t : Fin (2 * R + 1)) :
    ∑ i : Fin k, (P.memSet t i).card ≤ 2 * k * R := by
  calc ∑ i : Fin k, (P.memSet t i).card
      ≤ ∑ _i : Fin k, R := Finset.sum_le_sum fun i _ => P.memSet_card_le_R t i
    _ = k * R := by simp [Finset.sum_const]
    _ ≤ 2 * k * R := by nlinarith

/-- Birth distinctness of the canonical trajectory: fresh births `{t | i ∉ I_t}` are injective
on `t ↦ a_{t,i}`, disjoint from `c_0(i)`, and together with `c_0(i)` partition `visitedPrimes i`. -/
lemma freshBirth_bijection (i : Fin k) :
    let F := Finset.univ.filter fun t : Fin (2 * R) => i ∉ P.returnSet t
    Set.InjOn (fun t => P.a t i) (F : Set (Fin (2 * R))) ∧
    Disjoint (P.c 0 i) (F.image fun t => P.a t i) ∧
    P.c 0 i ∪ (F.image fun t => P.a t i) = P.visitedPrimes i := by
  intro F
  have hinj : Set.InjOn (fun t => P.a t i) (F : Set (Fin (2 * R))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have h1 : i ∉ P.returnSet t₁ := (Finset.mem_filter.mp ht₁).2
    have h2 : i ∉ P.returnSet t₂ := (Finset.mem_filter.mp ht₂).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply h2
      rw [returnSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, t₁.succ, by show t₁.val + 1 ≤ t₂.val; omega,
        heq ▸ P.a_mem_succ t₁ i⟩
    · apply h1
      rw [returnSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, t₂.succ, by show t₂.val + 1 ≤ t₁.val; omega,
        heq.symm ▸ P.a_mem_succ t₂ i⟩
  have hdisj : Disjoint (P.c 0 i) (F.image fun t => P.a t i) := by
    rw [Finset.disjoint_left]
    intro p hp0 hpimg
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hpimg
    have hnotI : i ∉ P.returnSet t := (Finset.mem_filter.mp htF).2
    apply hnotI
    rw [returnSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, 0, Nat.zero_le _, hp0⟩
  have hunion : P.c 0 i ∪ (F.image fun t => P.a t i) = P.visitedPrimes i := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h0 | ⟨t, _, rfl⟩)
      · exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    · intro hvis
      by_cases h0 : p ∈ P.c 0 i
      · exact Or.inl h0
      · right
        have hex : (Finset.univ.filter fun t : Fin (2 * R) => P.a t i = p).Nonempty := by
          rw [visitedPrimes, Finset.mem_union, Finset.mem_image] at hvis
          rcases hvis with h0' | ⟨t, _, rfl⟩
          · exact absurd h0' h0
          · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
        let S := Finset.univ.filter fun t : Fin (2 * R) => P.a t i = p
        let t₀ := S.min' hex
        have ht₀_eq : P.a t₀ i = p := (Finset.mem_filter.mp (Finset.min'_mem S hex)).2
        refine ⟨t₀, ?_, ht₀_eq⟩
        intro hI
        rw [returnSet, Finset.mem_filter] at hI
        obtain ⟨_, u, hu_le, hu_mem⟩ := hI
        rw [ht₀_eq] at hu_mem
        -- Take minimal `u ≤ t₀` with `p ∈ P.c u i`; since `p ∉ P.c 0 i`, `u = s.succ` gives `a s i = p` with `s < t₀`!
        let U := Finset.univ.filter fun v : Fin (2 * R + 1) => v.val ≤ t₀.val ∧ p ∈ P.c v i
        have hU : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_le, hu_mem⟩⟩
        let u₀ := U.min' hU
        have hu₀_mem := Finset.mem_filter.mp (Finset.min'_mem U hU)
        have hu₀_le : u₀.val ≤ t₀.val := hu₀_mem.2.1
        have hu₀_in : p ∈ P.c u₀ i := hu₀_mem.2.2
        have hu₀_pos : 0 < u₀.val := by
          by_contra hzero
          have : u₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          exact h0 (this ▸ hu₀_in)
        let s : Fin (2 * R) := ⟨u₀.val - 1, by omega⟩
        have hs_succ : s.succ = u₀ := by ext; simp [s]; omega
        have hs_not : p ∉ P.c s.castSucc i := by
          intro hprev
          have hmemU : s.castSucc ∈ U :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [s]; omega, hprev⟩
          have hle := Finset.min'_le U s.castSucc hmemU
          have : u₀.val ≤ s.castSucc.val := hle
          simp [s] at this
          omega
        rw [← hs_succ, P.mem_succ_iff] at hu₀_in
        rcases hu₀_in with ha_eq | ⟨_, hprev⟩
        · have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq.symm⟩
          have hle := Finset.min'_le S s hsS
          have : t₀.val ≤ s.val := hle
          simp [s] at this
          omega
        · exact hs_not hprev
  exact ⟨hinj, hdisj, hunion⟩

/-- For every visited prime `p ∈ visitedPrimes i`, its number of active runs `κ_p` satisfies
`κ_p = 1 + #{t | i ∈ I_t ∧ a_{t,i} = p}`. -/
lemma runCount_eq_one_add_returns (i : Fin k) {p : ℕ} (hp : p ∈ P.visitedPrimes i) :
    P.runCount i p =
      1 + (Finset.univ.filter fun t : Fin (2 * R) => i ∈ P.returnSet t ∧ P.a t i = p).card := by
  unfold runCount
  let S := Finset.univ.filter fun t : Fin (2 * R) => P.a t i = p
  let Rset := Finset.univ.filter fun t : Fin (2 * R) => i ∈ P.returnSet t ∧ P.a t i = p
  change (if p ∈ P.c 0 i then 1 else 0) + S.card = 1 + Rset.card
  by_cases h0 : p ∈ P.c 0 i
  · simp only [h0, ↓reduceIte]
    congr 1
    have hEq : S = Rset := by
      ext t
      simp only [S, Rset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha
        refine ⟨?_, ha⟩
        rw [returnSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, 0, Nat.zero_le _, ha.symm ▸ h0⟩
      · exact fun h => h.2
    rw [hEq]
  · simp only [h0, ↓reduceIte, zero_add]
    have hfresh := P.freshBirth_bijection i
    have hp_img : p ∈ (Finset.univ.filter fun t : Fin (2 * R) => i ∉ P.returnSet t).image
        (fun t => P.a t i) := by
      have hp' := hfresh.2.2.symm ▸ hp
      exact (Finset.mem_union.mp hp').resolve_left h0
    obtain ⟨t₀, ht₀F, ht₀_eq⟩ := Finset.mem_image.mp hp_img
    have ht₀_notI : i ∉ P.returnSet t₀ := (Finset.mem_filter.mp ht₀F).2
    have hEq : S = insert t₀ Rset := by
      ext t
      simp only [S, Rset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ha
        by_cases hI : i ∈ P.returnSet t
        · exact Or.inr ⟨hI, ha⟩
        · left
          exact hfresh.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hI⟩) ht₀F (ha.trans ht₀_eq.symm)
      · rintro (rfl | ⟨_, ha⟩)
        · exact ht₀_eq
        · exact ha
    have ht₀_notMem : t₀ ∉ Rset := by
      simp [Rset, ht₀_notI]
    rw [hEq, Finset.card_insert_of_notMem ht₀_notMem]
    omega

/-- Per-window exact weight identity: initial active product times step transition factors
equals `∏_{p ∈ visitedPrimes i} V_i^(-κ_p) / (p + 1)`. -/
lemma window_path_weight_identity (i : Fin k) {V : ℝ} (_hV : V ≠ 0) :
    (∏ p ∈ P.c 0 i, primeWeight V p) *
      (∏ t : Fin (2 * R), if i ∈ P.returnSet t then V⁻¹ else primeWeight V (P.a t i)) =
    ∏ p ∈ P.visitedPrimes i, V ^ (-(P.runCount i p : ℤ)) / ((p : ℝ) + 1) := by
  let Isteps := Finset.univ.filter fun t : Fin (2 * R) => i ∈ P.returnSet t
  let Fsteps := Finset.univ.filter fun t : Fin (2 * R) => i ∉ P.returnSet t
  have hsplit : (∏ t : Fin (2 * R), if i ∈ P.returnSet t then V⁻¹ else primeWeight V (P.a t i)) =
      (∏ _t ∈ Isteps, V⁻¹) * (∏ t ∈ Fsteps, primeWeight V (P.a t i)) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (2 * R))))
      (p := fun t => i ∈ P.returnSet t)
      (f := fun t => if i ∈ P.returnSet t then V⁻¹ else primeWeight V (P.a t i))
    rw [← h1]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
    · refine Finset.prod_congr rfl fun t ht => ?_
      simp [(Finset.mem_filter.mp ht).2]
  have hfresh := P.freshBirth_bijection i
  have hvis_prod : (∏ p ∈ P.c 0 i, primeWeight V p) * (∏ t ∈ Fsteps, primeWeight V (P.a t i)) =
      ∏ p ∈ P.visitedPrimes i, primeWeight V p := by
    have himg : ∏ t ∈ Fsteps, primeWeight V (P.a t i) =
        ∏ p ∈ Fsteps.image (fun t => P.a t i), primeWeight V p :=
      (Finset.prod_image (f := primeWeight V) (g := fun t => P.a t i) hfresh.1).symm
    rw [himg, ← Finset.prod_union hfresh.2.1, hfresh.2.2]
  have hret_prod : (∏ _t ∈ Isteps, V⁻¹) =
      ∏ p ∈ P.visitedPrimes i,
        (V⁻¹) ^ ((Finset.univ.filter fun t : Fin (2 * R) => i ∈ P.returnSet t ∧ P.a t i = p).card) := by
    have hmaps : ∀ t ∈ Isteps, P.a t i ∈ P.visitedPrimes i := fun t _ =>
      (P.mem_visitedPrimes_iff i (P.a t i)).mpr ⟨t.succ, P.a_mem_succ t i⟩
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun t => P.a t i) hmaps]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Finset.prod_const]
    congr 2
    ext t
    simp [Isteps]
  calc (∏ p ∈ P.c 0 i, primeWeight V p) *
        (∏ t : Fin (2 * R), if i ∈ P.returnSet t then V⁻¹ else primeWeight V (P.a t i))
      = ((∏ p ∈ P.c 0 i, primeWeight V p) * (∏ t ∈ Fsteps, primeWeight V (P.a t i))) *
          (∏ _t ∈ Isteps, V⁻¹) := by rw [hsplit]; ring
    _ = (∏ p ∈ P.visitedPrimes i, primeWeight V p) *
          (∏ p ∈ P.visitedPrimes i,
            (V⁻¹) ^ ((Finset.univ.filter fun t : Fin (2 * R) =>
              i ∈ P.returnSet t ∧ P.a t i = p).card)) := by rw [hvis_prod, hret_prod]
    _ = ∏ p ∈ P.visitedPrimes i,
          primeWeight V p *
            (V⁻¹) ^ ((Finset.univ.filter fun t : Fin (2 * R) =>
              i ∈ P.returnSet t ∧ P.a t i = p).card) :=
        (Finset.prod_mul_distrib).symm
    _ = ∏ p ∈ P.visitedPrimes i, V ^ (-(P.runCount i p : ℤ)) / ((p : ℝ) + 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [P.runCount_eq_one_add_returns i hp]
        unfold primeWeight
        set m := (Finset.univ.filter fun t : Fin (2 * R) => i ∈ P.returnSet t ∧ P.a t i = p).card
        rw [zpow_neg, zpow_natCast, inv_pow, add_comm 1 m, pow_succ, mul_inv]
        ring

/-- **PRIORITY #2 KERNEL VERIFICATION (Exact Per-Path Undamped Weight Identity)**:
Product of initial active measure times step transition factors (with `(J+1)^{-k}` and
gasket edge weights `D / d_t`) equals the exact relative-model weight
`((J+1)!)^k * (J+1)^{-2kR} * (∏ t, D / d_t) * ∏_i ∏_{p ∈ visitedPrimes i} V_i^{-κ_p} / (p + 1)`. -/
theorem lifetime_path_weight_identity (V : Fin k → ℝ) (hV : ∀ i, V i ≠ 0)
    (D : ℝ) (d : Fin (2 * R) → ℝ) :
    (∏ i : Fin k, ((J + 1).factorial : ℝ) * ∏ p ∈ P.c 0 i, primeWeight (V i) p) *
      (∏ t : Fin (2 * R),
        ((J + 1 : ℝ) ^ (-(k : ℤ))) * (D / d t) *
        (∏ i ∈ P.returnSet t, (V i)⁻¹) *
        (∏ i ∈ Finset.univ \ P.returnSet t, primeWeight (V i) (P.a t i))) =
    (((J + 1).factorial : ℝ) ^ k) * ((J + 1 : ℝ) ^ (-(2 * k * R : ℤ))) *
      (∏ t : Fin (2 * R), (D / d t)) *
      (∏ i : Fin k, ∏ p ∈ P.visitedPrimes i,
        (V i) ^ (-(P.runCount i p : ℤ)) / ((p : ℝ) + 1)) := by
  have hinit : (∏ i : Fin k, ((J + 1).factorial : ℝ) * ∏ p ∈ P.c 0 i, primeWeight (V i) p) =
      (((J + 1).factorial : ℝ) ^ k) * ∏ i : Fin k, ∏ p ∈ P.c 0 i, primeWeight (V i) p := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hstep_comb : ∀ t : Fin (2 * R),
      (∏ i ∈ P.returnSet t, (V i)⁻¹) *
        (∏ i ∈ Finset.univ \ P.returnSet t, primeWeight (V i) (P.a t i)) =
      ∏ i : Fin k, if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i) := by
    intro t
    have hdisj : Disjoint (P.returnSet t) (Finset.univ \ P.returnSet t) :=
      disjoint_sdiff_self_right
    have hunion : P.returnSet t ∪ (Finset.univ \ P.returnSet t) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    calc (∏ i ∈ P.returnSet t, (V i)⁻¹) *
          (∏ i ∈ Finset.univ \ P.returnSet t, primeWeight (V i) (P.a t i))
        = (∏ i ∈ P.returnSet t,
            if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i)) *
          (∏ i ∈ Finset.univ \ P.returnSet t,
            if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i)) := by
          congr 1
          · refine Finset.prod_congr rfl fun i hi => by simp [hi]
          · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      _ = ∏ i ∈ P.returnSet t ∪ (Finset.univ \ P.returnSet t),
            if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i) :=
          (Finset.prod_union hdisj).symm
      _ = ∏ i : Fin k, if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i) := by
          rw [hunion]
  have hsteps :
      (∏ t : Fin (2 * R),
        ((J + 1 : ℝ) ^ (-(k : ℤ))) * (D / d t) *
        (∏ i ∈ P.returnSet t, (V i)⁻¹) *
        (∏ i ∈ Finset.univ \ P.returnSet t, primeWeight (V i) (P.a t i))) =
      ((J + 1 : ℝ) ^ (-(2 * k * R : ℤ))) *
        (∏ t : Fin (2 * R), (D / d t)) *
        (∏ i : Fin k, ∏ t : Fin (2 * R),
          if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i)) := by
    have hre : ∀ t : Fin (2 * R),
        ((J + 1 : ℝ) ^ (-(k : ℤ))) * (D / d t) *
          (∏ i ∈ P.returnSet t, (V i)⁻¹) *
          (∏ i ∈ Finset.univ \ P.returnSet t, primeWeight (V i) (P.a t i)) =
        (((J + 1 : ℝ) ^ (-(k : ℤ))) * (D / d t)) *
          (∏ i : Fin k, if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i)) := by
      intro t
      rw [← hstep_comb t]
      ring
    simp_rw [hre, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ((J + 1 : ℝ) ^ (-(k : ℤ))) ^ (2 * R) = (J + 1 : ℝ) ^ (-(2 * k * R : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [hpow, Finset.prod_comm]
  rw [hinit, hsteps]
  have hprod_win :
      (∏ i : Fin k, ∏ p ∈ P.c 0 i, primeWeight (V i) p) *
        (∏ i : Fin k, ∏ t : Fin (2 * R),
          if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i)) =
      ∏ i : Fin k, ∏ p ∈ P.visitedPrimes i,
        (V i) ^ (-(P.runCount i p : ℤ)) / ((p : ℝ) + 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => P.window_path_weight_identity i (hV i)
  calc (((J + 1).factorial : ℝ) ^ k * ∏ i : Fin k, ∏ p ∈ P.c 0 i, primeWeight (V i) p) *
        ((J + 1 : ℝ) ^ (-(2 * k * R : ℤ)) * (∏ t : Fin (2 * R), D / d t) *
          ∏ i : Fin k, ∏ t : Fin (2 * R),
            if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i))
      = (((J + 1).factorial : ℝ) ^ k) * ((J + 1 : ℝ) ^ (-(2 * k * R : ℤ))) *
          (∏ t : Fin (2 * R), D / d t) *
          ((∏ i : Fin k, ∏ p ∈ P.c 0 i, primeWeight (V i) p) *
            (∏ i : Fin k, ∏ t : Fin (2 * R),
              if i ∈ P.returnSet t then (V i)⁻¹ else primeWeight (V i) (P.a t i))) := by ring
    _ = _ := by rw [hprod_win]

end ClosedActivePath

/-- Undamped single-window state measure `μ_i(c_i, m_i) = (∏_{p ∈ c_i} ν_i(p)) * (∏_{p ∈ m_i} ν_i(p))`. -/
noncomputable def windowStateWeight (V : ℝ) (c_i m_i : Finset ℕ) : ℝ :=
  (∏ p ∈ c_i, primeWeight V p) * (∏ p ∈ m_i, primeWeight V p)

/-- Single-window transition factor `stepW(inS, inI, x) = if inI then V⁻¹ else ν_i(x)`. -/
noncomputable def windowStepWeight (V : ℝ) (_inS inI : Prop) [Decidable inI] (x : ℕ) : ℝ :=
  if inI then V⁻¹ else primeWeight V x

/-- **PRIORITY #2 (Exact Adjoint Swap Identity)**:
For each window `i`, replacing `b ∈ c_i` by `a ∉ c_i` with memory update `(inS, inI)` yields
`(μ_i(c_i, m_i) * stepW(inS, inI, a)) / (μ_i(c'_i, m'_i) * stepW(inI, inS, b)) =
  if inS ∧ ¬inI then V else if ¬inS ∧ inI then V⁻¹ else 1`. -/
theorem lifetime_adjoint_swap {V : ℝ} (hV : V ≠ 0) {c_i m_i : Finset ℕ} {a b : ℕ}
    (hb : b ∈ c_i) (ha : a ∉ c_i) (hdisj : Disjoint c_i m_i)
    (inS inI : Prop) [Decidable inS] [Decidable inI]
    (hI_iff : inI ↔ a ∈ m_i) :
    let c'_i := insert a (c_i.erase b)
    let m'_i := (if inS then insert b else id) (if inI then m_i.erase a else m_i)
    (windowStateWeight V c_i m_i * windowStepWeight V inS inI a) /
      (windowStateWeight V c'_i m'_i * windowStepWeight V inI inS b) =
    if inS ∧ ¬inI then V else if ¬inS ∧ inI then V⁻¹ else 1 := by
  intro c'_i m'_i
  have hb_notMem_m : b ∉ m_i := Finset.disjoint_left.mp hdisj hb
  have ha_notMem_c_er : a ∉ c_i.erase b := fun h => ha (Finset.mem_of_mem_erase h)
  have hPc_ne : (∏ p ∈ c_i.erase b, primeWeight V p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => primeWeight_ne_zero hV p
  have hPm_ne : (∏ p ∈ m_i, primeWeight V p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => primeWeight_ne_zero hV p
  have hPm_er_ne : (∏ p ∈ m_i.erase a, primeWeight V p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => primeWeight_ne_zero hV p
  have hfa_ne : primeWeight V a ≠ 0 := primeWeight_ne_zero hV a
  have hfb_ne : primeWeight V b ≠ 0 := primeWeight_ne_zero hV b
  have hc_prod : ∏ p ∈ c_i, primeWeight V p =
      primeWeight V b * ∏ p ∈ c_i.erase b, primeWeight V p :=
    (Finset.mul_prod_erase c_i (primeWeight V) hb).symm
  have hc'_prod : ∏ p ∈ c'_i, primeWeight V p =
      primeWeight V a * ∏ p ∈ c_i.erase b, primeWeight V p := by
    dsimp only [c'_i]
    exact Finset.prod_insert ha_notMem_c_er
  unfold windowStateWeight windowStepWeight
  rw [hc_prod, hc'_prod]
  by_cases hS : inS <;> by_cases hI : inI
  · have ha_mem : a ∈ m_i := hI_iff.mp hI
    have hb_notMem_er : b ∉ m_i.erase a := fun h => hb_notMem_m (Finset.mem_of_mem_erase h)
    have hm_prod : ∏ p ∈ m_i, primeWeight V p =
        primeWeight V a * ∏ p ∈ m_i.erase a, primeWeight V p :=
      (Finset.mul_prod_erase m_i (primeWeight V) ha_mem).symm
    have hm'_prod : ∏ p ∈ m'_i, primeWeight V p =
        primeWeight V b * ∏ p ∈ m_i.erase a, primeWeight V p := by
      dsimp only [m'_i]
      simp only [hS, hI, ↓reduceIte]
      exact Finset.prod_insert hb_notMem_er
    simp only [hS, hI, ↓reduceIte, not_true_eq_false, and_false, false_and]
    rw [hm_prod, hm'_prod]
    field_simp [hV, hfa_ne, hfb_ne, hPc_ne, hPm_er_ne]
  · have hm'_prod : ∏ p ∈ m'_i, primeWeight V p =
        primeWeight V b * ∏ p ∈ m_i, primeWeight V p := by
      dsimp only [m'_i]
      simp only [hS, hI, ↓reduceIte]
      exact Finset.prod_insert hb_notMem_m
    simp only [hS, hI, ↓reduceIte, not_false_eq_true, and_self]
    rw [hm'_prod]
    field_simp [hV, hfa_ne, hfb_ne, hPc_ne, hPm_ne]
  · have ha_mem : a ∈ m_i := hI_iff.mp hI
    have hm_prod : ∏ p ∈ m_i, primeWeight V p =
        primeWeight V a * ∏ p ∈ m_i.erase a, primeWeight V p :=
      (Finset.mul_prod_erase m_i (primeWeight V) ha_mem).symm
    have hm'_prod : ∏ p ∈ m'_i, primeWeight V p = ∏ p ∈ m_i.erase a, primeWeight V p := by
      dsimp only [m'_i]
      simp [hS, hI]
    simp only [hS, hI, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_self]
    rw [hm_prod, hm'_prod]
    field_simp [hV, hfa_ne, hfb_ne, hPc_ne, hPm_er_ne]
  · have hm'_prod : ∏ p ∈ m'_i, primeWeight V p = ∏ p ∈ m_i, primeWeight V p := by
      dsimp only [m'_i]
      simp [hS, hI]
    simp only [hS, hI, ↓reduceIte, not_false_eq_true, false_and, and_false]
    rw [hm'_prod]
    field_simp [hV, hfa_ne, hfb_ne, hPc_ne, hPm_ne]

/-- Product-level adjoint cancellation across windows `i : Fin k` for any `(S, I)` block. -/
lemma adjoint_swap_block_cancel {k : ℕ} (S I : Finset (Fin k)) (V : Fin k → ℝ)
    (hV : ∀ i, V i ≠ 0) :
    (∏ i : Fin k, if i ∈ S ∧ i ∉ I then V i else if i ∉ S ∧ i ∈ I then (V i)⁻¹ else 1) *
      (∏ i ∈ S, (V i)⁻¹) =
    ∏ i ∈ I, (V i)⁻¹ := by
  have hS_ind : (∏ i ∈ S, (V i)⁻¹) = ∏ i : Fin k, if i ∈ S then (V i)⁻¹ else 1 := by
    rw [← Finset.prod_filter]
    congr 1; ext i; simp
  have hI_ind : (∏ i ∈ I, (V i)⁻¹) = ∏ i : Fin k, if i ∈ I then (V i)⁻¹ else 1 := by
    rw [← Finset.prod_filter]
    congr 1; ext i; simp
  rw [hS_ind, hI_ind, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiS : i ∈ S <;> by_cases hiI : i ∈ I <;> simp [hiS, hiI, mul_inv_cancel₀ (hV i)]

end UndampedLifetimes

/-! ## Part C.3: Partition-Lattice Möbius Inversion & Zero-`+5` Collision Rank Closure -/

section PartitionMobiusAndCollisionRank

/-- **Partition-Lattice Möbius Inversion via `Equiv.Perm B`**:
For any finite index set `B` and map `f : B → α`,
`1_{Injective f} = ∑_{σ ∈ Perm B} sign(σ) * 1_{f ∘ σ = f}`.
Grouping by cycle partition recovers the exact partition-lattice Möbius function
`μ_part(Π) = (-1)^{|B|-|Π|} ∏_{C ∈ Π} (|C|-1)!`. -/
theorem perm_mobius_injective {B α : Type*} [Fintype B] [DecidableEq B] [DecidableEq α]
    (f : B → α) :
    (if Function.Injective f then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm B,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if ∀ x, f (σ x) = f x then 1 else 0) := by
  by_cases hf : Function.Injective f
  · simp only [hf, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single (1 : Equiv.Perm B)]
    · simp
    · intro σ _ hne
      have hnot : ¬ ∀ x, f (σ x) = f x := by
        intro hfix
        apply hne
        ext x
        exact hf (hfix x)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hf, ↓reduceIte]
    unfold Function.Injective at hf
    push Not at hf
    obtain ⟨x, y, hxy_eq, hxy_ne⟩ := hf
    let τ : Equiv.Perm B := Equiv.swap x y
    have hτ_fix : ∀ z, f (τ z) = f z := by
      intro z
      dsimp only [τ]
      by_cases hzx : z = x
      · subst hzx; simp [hxy_eq]
      · by_cases hzy : z = y
        · subst hzy; simp [hxy_eq]
        · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hxy_ne
    let S : ℝ := ∑ σ : Equiv.Perm B,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if ∀ z, f (σ z) = f z then 1 else 0)
    have hS_neg : S = -S := by
      calc S = ∑ σ : Equiv.Perm B,
            ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) * (if ∀ z, f ((τ * σ) z) = f z then 1 else 0) :=
          (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm B =>
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * (if ∀ z, f (σ z) = f z then 1 else 0))).symm
        _ = ∑ σ : Equiv.Perm B,
            -(((Equiv.Perm.sign σ : ℤ) : ℝ) * (if ∀ z, f (σ z) = f z then 1 else 0)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hcond : (∀ z, f ((τ * σ) z) = f z) ↔ (∀ z, f (σ z) = f z) := by
            constructor <;> intro h z <;> simpa [Equiv.Perm.mul_apply, hτ_fix] using h z
          by_cases hfix : ∀ z, f (σ z) = f z
          · have hfix' : ∀ z, f ((τ * σ) z) = f z := hcond.mpr hfix
            simp only [hfix, hfix', Equiv.Perm.sign_mul, hτ_sign, Units.val_mul,
              Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
            ring
          · have hfix' : ¬ ∀ z, f ((τ * σ) z) = f z := fun h => hfix (hcond.mp h)
            simp only [hfix, hfix', ↓reduceIte, mul_zero, neg_zero]
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- Alias matching the specification name `partition_mobius_inversion`. -/
abbrev partition_mobius_inversion := @perm_mobius_injective

/-- Total number of cycles of `σ : Perm α`, including 1-cycles (fixed points). -/
noncomputable def cycleCount {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  (Fintype.card α - σ.cycleType.sum) + Multiset.card σ.cycleType

/-- Collision rank `l(σ) = |α| - #cycles(σ) = ∑_{C ∈ cycleType σ} (|C| - 1)`. -/
noncomputable def permRank {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  Fintype.card α - cycleCount σ

lemma card_cycleType_le_sum_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : Multiset.card σ.cycleType ≤ σ.cycleType.sum := by
  have haux : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → Multiset.card s ≤ s.sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a t)
      have ht : Multiset.card t ≤ t.sum := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  exact haux σ.cycleType fun x hx => le_of_lt (Equiv.Perm.one_lt_of_mem_cycleType hx)

lemma permRank_eq_sum_sub_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    permRank σ = σ.cycleType.sum - Multiset.card σ.cycleType := by
  unfold permRank cycleCount
  have h1 : σ.cycleType.sum ≤ Fintype.card α := σ.sum_cycleType_le
  have h2 : Multiset.card σ.cycleType ≤ σ.cycleType.sum := card_cycleType_le_sum_cycleType σ
  omega

lemma sign_eq_neg_one_pow_permRank {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ permRank σ := by
  rw [Equiv.Perm.sign_of_cycleType, permRank_eq_sum_sub_card]
  have h2 : Multiset.card σ.cycleType ≤ σ.cycleType.sum := card_cycleType_le_sum_cycleType σ
  have heq : σ.cycleType.sum + Multiset.card σ.cycleType =
      (σ.cycleType.sum - Multiset.card σ.cycleType) + 2 * Multiset.card σ.cycleType := by omega
  rw [heq, pow_add, pow_mul]
  norm_num

/-- Every single cycle `f` is a product of `#f.support - 1` transpositions. -/
lemma isCycle_exists_swap_list {α : Type*} [DecidableEq α] [Fintype α] {f : Equiv.Perm α}
    (hf : f.IsCycle) :
    ∃ L : List (α × α), L.length = #f.support - 1 ∧
      f = (L.map fun p => Equiv.swap p.1 p.2).prod := by
  have ⟨x, hx_ne, _⟩ := hf
  by_cases h1 : f (f x) = x
  · refine ⟨[(x, f x)], ?_, ?_⟩
    · have hswap := hf.eq_swap_of_apply_apply_eq_self hx_ne h1
      rw [hswap, Equiv.Perm.card_support_swap hx_ne.symm]
      rfl
    · simpa using hf.eq_swap_of_apply_apply_eq_self hx_ne h1
  · have hcard : #(Equiv.swap x (f x) * f).support + 1 = #f.support := by
      rw [← Finset.insert_erase (Equiv.Perm.mem_support.2 hx_ne),
        Equiv.Perm.support_swap_mul_eq _ _ h1,
        Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.sdiff_singleton_eq_erase]
    have hlt : #(Equiv.swap x (f x) * f).support < #f.support := by omega
    have hcyc' : (Equiv.swap x (f x) * f).IsCycle := hf.swap_mul hx_ne h1
    obtain ⟨L, hLlen, hLprod⟩ := isCycle_exists_swap_list hcyc'
    refine ⟨(x, f x) :: L, ?_, ?_⟩
    · have h2 : 2 ≤ #f.support := hf.two_le_card_support
      simp only [List.length_cons]
      omega
    · simp only [List.map_cons, List.prod_cons]
      rw [← hLprod, ← mul_assoc, Equiv.swap_mul_self, one_mul]
termination_by #f.support

/-- Every permutation `σ` is a product of `permRank σ` transpositions. -/
lemma perm_exists_swap_list {α : Type*} [DecidableEq α] [Fintype α] (σ : Equiv.Perm α) :
    ∃ L : List (α × α), L.length = permRank σ ∧
      σ = (L.map fun p => Equiv.swap p.1 p.2).prod := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one =>
    refine ⟨[], ?_, by simp⟩
    rw [permRank_eq_sum_sub_card]
    simp
  | base_cycles σ hσ =>
    obtain ⟨L, hLlen, hLprod⟩ := isCycle_exists_swap_list hσ
    refine ⟨L, ?_, hLprod⟩
    rw [permRank_eq_sum_sub_card, hσ.cycleType]
    simpa using hLlen
  | induction_disjoint σ τ hd _ hσ hτ =>
    obtain ⟨L₁, hL₁len, hL₁prod⟩ := hσ
    obtain ⟨L₂, hL₂len, hL₂prod⟩ := hτ
    refine ⟨L₁ ++ L₂, ?_, ?_⟩
    · have hrank : permRank (σ * τ) = permRank σ + permRank τ := by
        rw [permRank_eq_sum_sub_card, permRank_eq_sum_sub_card, permRank_eq_sum_sub_card,
          hd.cycleType_mul, Multiset.sum_add, Multiset.card_add]
        have h1 := card_cycleType_le_sum_cycleType σ
        have h2 := card_cycleType_le_sum_cycleType τ
        omega
      rw [List.length_append, hL₁len, hL₂len, hrank]
    · rw [List.map_append, List.prod_append, ← hL₁prod, ← hL₂prod]

/-- **Collision Rank Count Bound**:
The number of permutations `σ : Equiv.Perm (Fin M)` of collision rank `M - cycleCount σ = l`
is at most `M ^ (2 * l)`. -/
theorem perm_rank_card_le (M l : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => M - cycleCount σ = l).card ≤ M ^ (2 * l) := by
  let evalSwaps : (Fin l → Fin M × Fin M) → Equiv.Perm (Fin M) :=
    fun g => ((List.ofFn fun i : Fin l => Equiv.swap (g i).1 (g i).2).prod)
  have hsub : (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => M - cycleCount σ = l) ⊆
      Finset.univ.image evalSwaps := by
    intro σ hσ
    have hrank : permRank σ = l := by
      have h := (Finset.mem_filter.mp hσ).2
      simpa [permRank, Fintype.card_fin] using h
    obtain ⟨L, hLlen, hLprod⟩ := perm_exists_swap_list σ
    rw [hrank] at hLlen
    let g : Fin l → Fin M × Fin M := fun i => L.get (i.cast hLlen.symm)
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ g, ?_⟩
    dsimp only [evalSwaps, g]
    have hlist : (List.ofFn fun i : Fin l => Equiv.swap (L.get (i.cast hLlen.symm)).1
        (L.get (i.cast hLlen.symm)).2) = L.map (fun p => Equiv.swap p.1 p.2) := by
      refine List.ext_getElem ?_ fun n hn₁ hn₂ => ?_
      · simp [hLlen]
      · simp
    rw [hlist, ← hLprod]
  calc (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => M - cycleCount σ = l).card
      ≤ (Finset.univ.image evalSwaps).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin l → Fin M × Fin M)).card := Finset.card_image_le
    _ = (M * M) ^ l := by simp [Fintype.card_pi]
    _ = M ^ (2 * l) := by rw [← sq, ← pow_mul]

/-- General collision-rank aggregation bound: summing a nonnegative rank-`l` bound `B l`
over all permutations `σ : Equiv.Perm (Fin M)` is bounded by `∑_{l ≤ M} M^(2l) * B l`. -/
theorem collision_rank_bound (M : ℕ) (F : Equiv.Perm (Fin M) → ℝ) (B : ℕ → ℝ)
    (hB_nonneg : ∀ l, 0 ≤ B l)
    (hF_le : ∀ σ : Equiv.Perm (Fin M), |F σ| ≤ B (M - cycleCount σ)) :
    |∑ σ : Equiv.Perm (Fin M), F σ| ≤ ∑ l ∈ Finset.range (M + 1), (M : ℝ) ^ (2 * l) * B l := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))),
      M - cycleCount σ ∈ Finset.range (M + 1) := fun σ _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le M _))
  calc |∑ σ : Equiv.Perm (Fin M), F σ|
      ≤ ∑ σ : Equiv.Perm (Fin M), |F σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l ∈ Finset.range (M + 1),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin M) => M - cycleCount σ = l), |F σ| :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ l ∈ Finset.range (M + 1),
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin M) => M - cycleCount σ = l), B l := by
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun σ hσ => ?_
        rw [← (Finset.mem_filter.mp hσ).2]
        exact hF_le σ
    _ = ∑ l ∈ Finset.range (M + 1),
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin M) => M - cycleCount σ = l)).card : ℝ) *
            B l := by
        refine Finset.sum_congr rfl fun l _ => by simp [Finset.sum_const]
    _ ≤ ∑ l ∈ Finset.range (M + 1), (M : ℝ) ^ (2 * l) * B l := by
        refine Finset.sum_le_sum fun l _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hB_nonneg l)
        exact_mod_cast perm_rank_card_le M l

/-- Elementary geometric partial sum bound `∑_{j < n} q^j ≤ 2` for `0 ≤ q ≤ 1/2`. -/
lemma geom_sum_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ 2
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero]
    have hmul : ∑ j ∈ Finset.range n, q ^ (j + 1) = q * ∑ j ∈ Finset.range n, q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hmul]
    have ih := geom_sum_le_two hq0 hq n
    nlinarith

/-- Helper: `exp (-lam₁ / 2) ≤ 1 / 2` whenever `2 ≤ lam₁`. -/
lemma exp_neg_half_le_half {lam₁ : ℝ} (hlam₁ : 2 ≤ lam₁) : Real.exp (-lam₁ / 2) ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h2 : Real.exp (-lam₁ / 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  exact le_trans h2 h3

/-- **PRIORITY #2 (Zero-`+5` Collision Rank Closure — Finite Sum Form)**:
For any `ε₀ = E₁ - E₀ > 0` (`ε₀ ≤ 20`), with threshold
`l₀ = ⌈2 * (c_crude + E₀ + 10) * (2 * R * log L_val) / lam₁⌉₊`,
the sum of low-rank (`l < l₀`) and high-rank (`l ≥ l₀`) collision terms is bounded by
`3 * L_val ^ (-2 * R * (E₀ + ε₀ / 2))`, eliminating the ad-hoc `+5` exponent gap. -/
theorem collision_rank_closure
    {R M N_max : ℕ} (hR : 1 ≤ R)
    {L_val c_crude E₀ ε₀ Δ lam₁ : ℝ}
    (hL : 2 ≤ L_val) (hML : (M : ℝ) ≤ L_val)
    (hc : 0 < c_crude) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 20)
    (hΔ : 0 < Δ) (hlam₁ : 2 ≤ lam₁)
    (hMΔ : (M : ℝ) ^ 2 * Δ ≤ Real.exp (-lam₁ / 2))
    (hsmall :
      let E₁ := E₀ + ε₀
      let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) / lam₁⌉₊
      (2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) + Real.log ((l₀ : ℝ) + 1) / Real.log L_val ≤
        (R : ℝ) * ε₀) :
    let E₁ := E₀ + ε₀
    let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) / lam₁⌉₊
    (∑ l ∈ Finset.range l₀,
        (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
          L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) +
    (∑ l ∈ Finset.Ico l₀ N_max,
        ((M : ℝ) ^ 2 * Δ) ^ l * L_val ^ (2 * (R : ℝ) * c_crude))
      ≤ 3 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
  intro E₁ l₀
  have hL_pos : 0 < L_val := by linarith
  have hL_gt1 : 1 < L_val := by linarith
  have hL_ge1 : 1 ≤ L_val := by linarith
  have hlogL_pos : 0 < Real.log L_val := Real.log_pos hL_gt1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hE₁_pos : 0 < E₁ := by dsimp only [E₁]; linarith
  -- Part 1: Low-rank sum ≤ 1 * L_val ^ (-2 * R * (E₀ + ε₀ / 2))
  have hlow :
      ∑ l ∈ Finset.range l₀,
        (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
          L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) ≤
      L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
    have hterm : ∀ l ∈ Finset.range l₀,
        (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
          L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) ≤
        L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁) := by
      intro l hl
      have hl_le : (l : ℝ) ≤ (l₀ : ℝ) := by
        exact_mod_cast le_of_lt (Finset.mem_range.mp hl)
      have hMpow : (M : ℝ) ^ (2 * l) ≤ L_val ^ (2 * (l : ℝ)) := by
        calc (M : ℝ) ^ (2 * l)
            ≤ L_val ^ (2 * l) := pow_le_pow_left₀ (Nat.cast_nonneg M) hML (2 * l)
          _ = L_val ^ ((2 * l : ℕ) : ℝ) := (Real.rpow_natCast L_val (2 * l)).symm
          _ = L_val ^ (2 * (l : ℝ)) := by push_cast; rfl
      calc (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
            L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))
          ≤ L_val ^ (2 * (l : ℝ)) * L_val ^ (2 * (l : ℝ) * c_crude) *
              L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by
            gcongr
        _ = L_val ^ (2 * (l : ℝ) + 2 * (l : ℝ) * c_crude + -E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        _ = L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l : ℝ) - 2 * (R : ℝ) * E₁) := by
            congr 1; ring
        _ ≤ L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁) := by
            apply Real.rpow_le_rpow_of_exponent_le hL_ge1
            have hcoef : 0 ≤ 2 + 2 * c_crude + 2 * E₁ := by linarith
            nlinarith
    calc ∑ l ∈ Finset.range l₀,
          (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
            L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))
        ≤ ∑ _l ∈ Finset.range l₀,
            L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁) :=
          Finset.sum_le_sum hterm
      _ = (l₀ : ℝ) * L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁) := by
          simp [Finset.sum_const]
      _ ≤ ((l₀ : ℝ) + 1) * L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁) := by
          gcongr; linarith
      _ = L_val ^ (Real.log ((l₀ : ℝ) + 1) / Real.log L_val) *
            L_val ^ ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁) := by
          congr 1
          rw [Real.rpow_def_of_pos hL_pos, mul_div_cancel₀ _ hlogL_pos.ne',
            Real.exp_log (by positivity)]
      _ = L_val ^ (Real.log ((l₀ : ℝ) + 1) / Real.log L_val +
            ((2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) - 2 * (R : ℝ) * E₁)) :=
          (Real.rpow_add hL_pos _ _).symm
      _ ≤ L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
          apply Real.rpow_le_rpow_of_exponent_le hL_ge1
          dsimp only [E₁] at hsmall ⊢
          linarith
  -- Part 2: High-rank sum ≤ 2 * L_val ^ (-2 * R * (E₀ + ε₀ / 2))
  have hhigh :
      ∑ l ∈ Finset.Ico l₀ N_max,
        ((M : ℝ) ^ 2 * Δ) ^ l * L_val ^ (2 * (R : ℝ) * c_crude) ≤
      2 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
    let q : ℝ := (M : ℝ) ^ 2 * Δ
    have hq0 : 0 ≤ q := by dsimp only [q]; positivity
    have hq_half : q ≤ 1 / 2 := le_trans hMΔ (exp_neg_half_le_half hlam₁)
    have hql0 : q ^ l₀ ≤ L_val ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10)) := by
      have hceil : 2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) / lam₁ ≤ (l₀ : ℝ) :=
        Nat.le_ceil _
      have hexp_le : (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) ≤ (lam₁ / 2) * (l₀ : ℝ) := by
        have hlam_pos : 0 < lam₁ := by linarith
        have := (div_le_iff₀ hlam_pos).mp hceil
        linarith
      calc q ^ l₀
          ≤ (Real.exp (-lam₁ / 2)) ^ l₀ := pow_le_pow_left₀ hq0 hMΔ l₀
        _ = Real.exp ((l₀ : ℝ) * (-lam₁ / 2)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (Real.log L_val * (-2 * (R : ℝ) * (c_crude + E₀ + 10))) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = L_val ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10)) := (Real.rpow_def_of_pos hL_pos _).symm
    have hgeom : ∑ l ∈ Finset.Ico l₀ N_max, q ^ l ≤ 2 * q ^ l₀ := by
      by_cases hle : l₀ ≤ N_max
      · have hshift : ∑ l ∈ Finset.Ico l₀ N_max, q ^ l =
            q ^ l₀ * ∑ j ∈ Finset.range (N_max - l₀), q ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun l _ => l - l₀) ?_ ?_ ?_ ?_
          · intro l hl
            rw [Finset.mem_Ico] at hl
            rw [Finset.mem_range]
            omega
          · intro l₁ hl₁ l₂ hl₂ heq
            rw [Finset.mem_Ico] at hl₁ hl₂
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨l₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l hl
            rw [Finset.mem_Ico] at hl
            rw [← pow_add, Nat.add_sub_of_le hl.1]
        rw [hshift, mul_comm]
        exact mul_le_mul_of_nonneg_right (geom_sum_le_two hq0 hq_half (N_max - l₀))
          (pow_nonneg hq0 l₀)
      · have hemp : Finset.Ico l₀ N_max = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
    calc ∑ l ∈ Finset.Ico l₀ N_max, q ^ l * L_val ^ (2 * (R : ℝ) * c_crude)
        = (∑ l ∈ Finset.Ico l₀ N_max, q ^ l) * L_val ^ (2 * (R : ℝ) * c_crude) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * q ^ l₀) * L_val ^ (2 * (R : ℝ) * c_crude) :=
          mul_le_mul_of_nonneg_right hgeom (le_of_lt (Real.rpow_pos_of_pos hL_pos _))
      _ ≤ (2 * L_val ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10))) *
            L_val ^ (2 * (R : ℝ) * c_crude) := by
          gcongr
      _ = 2 * L_val ^ (-2 * (R : ℝ) * (c_crude + E₀ + 10) + 2 * (R : ℝ) * c_crude) := by
          rw [mul_assoc, ← Real.rpow_add hL_pos]
      _ = 2 * L_val ^ (-2 * (R : ℝ) * (E₀ + 10)) := by
          congr 2; ring
      _ ≤ 2 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by nlinarith))
            (by norm_num)
  linarith

/-- Infinite-tail `tsum` version of `collision_rank_closure`:
`(∑ l < l₀, low_rank l) + (∑' j : ℕ, high_rank (l₀ + j)) ≤ 3 * L_val ^ (-2 * R * (E₀ + ε₀ / 2))`. -/
theorem collision_rank_closure_tsum
    {R M : ℕ} (hR : 1 ≤ R)
    {L_val c_crude E₀ ε₀ Δ lam₁ : ℝ}
    (hL : 2 ≤ L_val) (hML : (M : ℝ) ≤ L_val)
    (hc : 0 < c_crude) (hE₀ : 0 < E₀) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 20)
    (hΔ : 0 < Δ) (hlam₁ : 2 ≤ lam₁)
    (hMΔ : (M : ℝ) ^ 2 * Δ ≤ Real.exp (-lam₁ / 2))
    (hsmall :
      let E₁ := E₀ + ε₀
      let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) / lam₁⌉₊
      (2 + 2 * c_crude + 2 * E₁) * (l₀ : ℝ) + Real.log ((l₀ : ℝ) + 1) / Real.log L_val ≤
        (R : ℝ) * ε₀) :
    let E₁ := E₀ + ε₀
    let l₀ := ⌈2 * (c_crude + E₀ + 10) * (2 * (R : ℝ) * Real.log L_val) / lam₁⌉₊
    (∑ l ∈ Finset.range l₀,
        (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
          L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) +
    (∑' j : ℕ,
        ((M : ℝ) ^ 2 * Δ) ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude))
      ≤ 3 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
  intro E₁ l₀
  let q : ℝ := (M : ℝ) ^ 2 * Δ
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq_half : q ≤ 1 / 2 := le_trans hMΔ (exp_neg_half_le_half hlam₁)
  have hq_lt1 : q < 1 := by linarith
  have hL_pos : 0 < L_val := by linarith
  have hsumm : Summable fun j : ℕ => q ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude) := by
    have hgeom : Summable fun j : ℕ => q ^ j := summable_geometric_of_lt_one hq0 hq_lt1
    have hrewrite : (fun j : ℕ => q ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude)) =
        fun j : ℕ => (q ^ l₀ * L_val ^ (2 * (R : ℝ) * c_crude)) * q ^ j := by
      ext j; rw [pow_add]; ring
    rw [hrewrite]
    exact hgeom.mul_left _
  have htsum_le :
      (∑ l ∈ Finset.range l₀,
          (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
            L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ)))) +
      (∑' j : ℕ, q ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude)) ≤
      3 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) := by
    have hle_b : ∀ n : ℕ,
        ∑ j ∈ Finset.range n, q ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude) ≤
          3 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) -
          ∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
              L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by
      intro n
      have hfin := collision_rank_closure (N_max := l₀ + n) hR hL hML hc hE₀ hε₀ hε₀_le
        hΔ hlam₁ hMΔ hsmall
      have hshift : ∑ j ∈ Finset.range n, q ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude) =
          ∑ l ∈ Finset.Ico l₀ (l₀ + n), q ^ l * L_val ^ (2 * (R : ℝ) * c_crude) := by
        refine Finset.sum_bij (fun j _ => l₀ + j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ heq; omega
        · intro l hl; rw [Finset.mem_Ico] at hl; exact ⟨l - l₀, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      rw [hshift]
      dsimp only [E₁, l₀, q] at hfin ⊢
      linarith
    have htsum_bound :
        (∑' j : ℕ, q ^ (l₀ + j) * L_val ^ (2 * (R : ℝ) * c_crude)) ≤
          3 * L_val ^ (-2 * (R : ℝ) * (E₀ + ε₀ / 2)) -
          ∑ l ∈ Finset.range l₀,
            (M : ℝ) ^ (2 * l) * L_val ^ (2 * (l : ℝ) * c_crude) *
              L_val ^ (-E₁ * (2 * (R : ℝ) - 2 * (l : ℝ))) := by
      exact le_of_tendsto (hsumm.hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall hle_b)
    linarith
  exact htsum_le

end PartitionMobiusAndCollisionRank

end GoldbachE9
