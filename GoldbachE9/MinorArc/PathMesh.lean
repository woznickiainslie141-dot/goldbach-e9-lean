import GoldbachE9.Parameters
import GoldbachE9.MinorArc.Lattice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Lemma 2.1: Primitive 1D-Mesh Active Path Mass

This module formalizes Section 2.2 of the `1 + E_9` manuscript:
1. Linear functional `tauPlusR r̃ w = w₁ + (1 - r̃) w₂` and Bézout slope ratio
   `rhoRatio w ŵ r̃ = tauPlusR r̃ ŵ / tauPlusR r̃ w`.
2. Exact derivative `d/dr̃ [rhoRatio w ŵ r̃] = -1 / (tauPlusR r̃ w)²`, independent of `ŵ`.
3. Uniform `τ_+ ∈ [1/20, 17]` and `|ρ'| ≤ 400` on each 1D mesh interval `I^(m)` of width
   `h₀ ≤ 1 / (2000 C_pos C_psi R D Y)`.
4. MVT perturbation bound `|j₁ (ρ(r_*) - ρ(r_m))| ≤ 2/5 < 1` for all `|j₁| ≤ 2 C_psi D Y`.
5. Exact `≤ 259` step-choice bound (`meshStepCandidates`) for EVERY primitive `w`, covering both
   `j₁ = 0` (unique target `w' = w` using primitivity + positivity) and `j₁ ≠ 0`.
6. Total active primitive closed-path prime count `≤ k(J+1) + 2kR` and total active path mass bound
   `W_R^{active} ≤ 1 + M_r * initMass * stepMass^(2R)`.
-/

open Finset

namespace GoldbachE9

/-- Linear phase functional `τ_+(w; r̃) = w₁ + (1 - r̃) w₂` as a function of `r̃ ∈ ℝ`. -/
def tauPlusR (rTilde : ℝ) (w : Vec2) : ℝ := (w.1 : ℝ) + (1 - rTilde) * (w.2 : ℝ)

/-- Bézout slope ratio `ρ(r̃) = τ_+(ŵ; r̃) / τ_+(w; r̃)`. -/
noncomputable def rhoRatio (w w_hat : Vec2) (rTilde : ℝ) : ℝ :=
  tauPlusR rTilde w_hat / tauPlusR rTilde w

lemma hasDerivAt_tauPlusR (w : Vec2) (r : ℝ) :
    HasDerivAt (fun t => tauPlusR t w) (-(w.2 : ℝ)) r := by
  unfold tauPlusR
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) r :=
    (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * (w.2 : ℝ)) ((0 - 1) * (w.2 : ℝ)) r :=
    h1.mul_const (w.2 : ℝ)
  have h3 : HasDerivAt (fun t : ℝ => (w.1 : ℝ) + (1 - t) * (w.2 : ℝ)) (0 + (0 - 1) * (w.2 : ℝ)) r :=
    (hasDerivAt_const r (w.1 : ℝ)).fun_add h2
  convert h3 using 1
  ring

/-- Exact derivative identity from Lemma 2.1:
whenever `det2 w ŵ = 1` and `τ_+(w; r) ≠ 0`, `ρ'(r) = -1 / τ_+(w; r)²` (independent of `ŵ`). -/
lemma hasDerivAt_rhoRatio {w w_hat : Vec2} (hbez : det2 w w_hat = 1) {r : ℝ}
    (htau : tauPlusR r w ≠ 0) :
    HasDerivAt (rhoRatio w w_hat) (-1 / (tauPlusR r w) ^ 2) r := by
  unfold rhoRatio
  have hdiv := (hasDerivAt_tauPlusR w_hat r).fun_div (hasDerivAt_tauPlusR w r) htau
  convert hdiv using 1
  have hdetR : (w.1 : ℝ) * (w_hat.2 : ℝ) - (w.2 : ℝ) * (w_hat.1 : ℝ) = 1 := by
    unfold det2 at hbez
    exact_mod_cast hbez
  congr 1
  unfold tauPlusR
  linear_combination hdetR

lemma tauPlusR_sub_eq (w : Vec2) (r r_star : ℝ) :
    tauPlusR r w - tauPlusR r_star w = -(r - r_star) * (w.2 : ℝ) := by
  unfold tauPlusR; ring

/-- On any interval of width `h₀ ≤ 1 / (2000 C_pos C_psi R D Y)` around `r_*`,
if `τ_+(w; r_*) ∈ [1/16, 16]` and `|w₂| ≤ C_pos R D Y`, then `τ_+(w; r) ∈ [1/20, 17]`. -/
lemma tauPlusR_mem_Icc_of_close {w : Vec2} {r r_star h₀ C_pos C_psi R D Y : ℝ}
    (hC_pos : 1 ≤ C_pos) (hC_psi : 4 ≤ C_psi) (hR : 1 ≤ R) (hD : 0 < D) (hY : 0 < Y)
    (hh₀_le : h₀ ≤ 1 / (2000 * C_pos * C_psi * R * D * Y))
    (hw2 : |(w.2 : ℝ)| ≤ C_pos * R * D * Y)
    (htau_lo : (1 : ℝ) / 16 ≤ tauPlusR r_star w) (htau_hi : tauPlusR r_star w ≤ 16)
    (hclose : |r - r_star| ≤ h₀) :
    (1 : ℝ) / 20 ≤ tauPlusR r w ∧ tauPlusR r w ≤ 17 := by
  have hden_pos : 0 < 2000 * C_pos * C_psi * R * D * Y := by positivity
  have hshift : |tauPlusR r w - tauPlusR r_star w| ≤ 1 / (2000 * C_psi) := by
    rw [tauPlusR_sub_eq, abs_mul, abs_neg]
    calc |r - r_star| * |(w.2 : ℝ)|
        ≤ h₀ * (C_pos * R * D * Y) :=
          mul_le_mul hclose hw2 (abs_nonneg _) (le_trans (abs_nonneg _) hclose)
      _ ≤ (1 / (2000 * C_pos * C_psi * R * D * Y)) * (C_pos * R * D * Y) := by
          gcongr
      _ = 1 / (2000 * C_psi) := by
          have h1 : C_pos * R * D * Y ≠ 0 := by positivity
          have h2 : 2000 * C_psi ≠ 0 := by positivity
          field_simp [h1, h2]
  have hlo := mesh_tau_lo hC_psi
  have hhi := mesh_tau_hi hC_psi
  rw [abs_le] at hshift
  constructor <;> linarith

/-- MVT bound on `|ρ(r_*) - ρ(r_m)| ≤ 400 * h₀` across a mesh interval `[r_m, r_m + h₀]`. -/
lemma abs_rhoRatio_sub_le {w w_hat : Vec2} {r_m r_star h₀ C_pos C_psi R D Y : ℝ}
    (hbez : det2 w w_hat = 1)
    (hC_pos : 1 ≤ C_pos) (hC_psi : 4 ≤ C_psi) (hR : 1 ≤ R) (hD : 0 < D) (hY : 0 < Y)
    (hh₀_le : h₀ ≤ 1 / (2000 * C_pos * C_psi * R * D * Y))
    (hw2 : |(w.2 : ℝ)| ≤ C_pos * R * D * Y)
    (htau_lo : (1 : ℝ) / 16 ≤ tauPlusR r_star w) (htau_hi : tauPlusR r_star w ≤ 16)
    (hr_lo : r_m ≤ r_star) (hr_hi : r_star ≤ r_m + h₀) :
    |rhoRatio w w_hat r_star - rhoRatio w w_hat r_m| ≤ 400 * h₀ := by
  have hconv : Convex ℝ (Set.Icc r_m r_star) := convex_Icc r_m r_star
  have hderiv : ∀ t ∈ Set.Icc r_m r_star,
      HasDerivWithinAt (rhoRatio w w_hat) (-1 / (tauPlusR t w) ^ 2) (Set.Icc r_m r_star) t ∧
      ‖(-1 / (tauPlusR t w) ^ 2 : ℝ)‖ ≤ 400 := by
    intro t ht
    have hclose : |t - r_star| ≤ h₀ := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have ⟨ht_lo, _⟩ := tauPlusR_mem_Icc_of_close hC_pos hC_psi hR hD hY hh₀_le hw2
      htau_lo htau_hi hclose
    have ht_ne : tauPlusR t w ≠ 0 := by linarith
    refine ⟨(hasDerivAt_rhoRatio hbez ht_ne).hasDerivWithinAt, ?_⟩
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_ne_zero ht_ne)]
    have hsq : (1 : ℝ) / 400 ≤ (tauPlusR t w) ^ 2 := by nlinarith
    rw [div_le_iff₀ (sq_pos_of_ne_zero ht_ne)]
    linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2) hconv
    (Set.left_mem_Icc.mpr hr_lo) (Set.right_mem_Icc.mpr hr_lo)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr_lo)] at hmvt
  calc |rhoRatio w w_hat r_star - rhoRatio w w_hat r_m|
      ≤ 400 * (r_star - r_m) := hmvt
    _ ≤ 400 * h₀ := by linarith

/-- Perturbation bound `|j₁ (ρ(r_*) - ρ(r_m))| ≤ 2/5` for every `|j₁| ≤ 2 C_psi D Y`. -/
lemma j1_rho_perturb_le {w w_hat : Vec2} {j₁ : ℤ} {r_m r_star h₀ C_pos C_psi R D Y : ℝ}
    (hbez : det2 w w_hat = 1)
    (hC_pos : 1 ≤ C_pos) (hC_psi : 4 ≤ C_psi) (hR : 1 ≤ R) (hD : 0 < D) (hY : 0 < Y)
    (hh₀_le : h₀ ≤ 1 / (2000 * C_pos * C_psi * R * D * Y))
    (hw2 : |(w.2 : ℝ)| ≤ C_pos * R * D * Y)
    (hj₁ : |(j₁ : ℝ)| ≤ 2 * C_psi * D * Y)
    (htau_lo : (1 : ℝ) / 16 ≤ tauPlusR r_star w) (htau_hi : tauPlusR r_star w ≤ 16)
    (hr_lo : r_m ≤ r_star) (hr_hi : r_star ≤ r_m + h₀) :
    |(j₁ : ℝ) * rhoRatio w w_hat r_star - (j₁ : ℝ) * rhoRatio w w_hat r_m| ≤ 2 / 5 := by
  have hrho := abs_rhoRatio_sub_le hbez hC_pos hC_psi hR hD hY hh₀_le hw2 htau_lo htau_hi hr_lo hr_hi
  have hh₀_nonneg : 0 ≤ h₀ := by linarith
  have hmul : |(j₁ : ℝ) * rhoRatio w w_hat r_star - (j₁ : ℝ) * rhoRatio w w_hat r_m|
      ≤ (2 * C_psi * D * Y) * (400 * h₀) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hj₁ hrho (abs_nonneg _) (by positivity)
  have hstep : (2 * C_psi * D * Y) * (400 * h₀) ≤ 800 / (2000 * C_pos * R) := by
    calc (2 * C_psi * D * Y) * (400 * h₀)
        ≤ (2 * C_psi * D * Y) * (400 * (1 / (2000 * C_pos * C_psi * R * D * Y))) := by
          gcongr
      _ = 800 / (2000 * C_pos * R) := by
          have h1 : C_psi * D * Y ≠ 0 := by positivity
          have h2 : C_pos * R ≠ 0 := by positivity
          field_simp [h1, h2]
          ring
  exact le_trans (le_trans hmul hstep) (mesh_perturb_le hC_pos hR)

/-- Case `j₁ = 0` of Lemma 2.1: two primitive vectors with `det2 w w' = 0` and positive `τ_+`
must be equal (`w' = w`). -/
lemma primitive_det2_zero_unique {w w' : Vec2} {r_star : ℝ}
    (hw : IsPrimitive w) (hw' : IsPrimitive w') (hdet : det2 w w' = 0)
    (htau : 0 < tauPlusR r_star w) (htau' : 0 < tauPlusR r_star w') :
    w' = w := by
  obtain ⟨w_hat, hbez⟩ := hw.exists_bezout
  obtain ⟨j₀, hj₀⟩ := (det2_eq_iff_linear_comb hbez 0).mp hdet
  have hw'_eq : w' = (j₀ * w.1, j₀ * w.2) := by simpa using hj₀
  have hdvd1 : j₀ ∣ w'.1 := ⟨w.1, congrArg Prod.fst hw'_eq⟩
  have hdvd2 : j₀ ∣ w'.2 := ⟨w.2, congrArg Prod.snd hw'_eq⟩
  have hg : j₀.natAbs ∣ Int.gcd w'.1 w'.2 :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd1) (Int.natAbs_dvd_natAbs.mpr hdvd2)
  rw [hw'] at hg
  have habs1 : j₀.natAbs = 1 := Nat.eq_one_of_dvd_one hg
  have hj₀_cases : j₀ = 1 ∨ j₀ = -1 := Int.natAbs_eq_iff.mp habs1
  rcases hj₀_cases with rfl | rfl
  · simpa using hw'_eq
  · exfalso
    have hneg : tauPlusR r_star w' = -tauPlusR r_star w := by
      rw [hw'_eq]
      unfold tauPlusR
      dsimp only
      push_cast
      ring
    linarith

/-- Explicit finite candidate set of next vectors `w'` for a fixed `(w, ŵ, j₁, r_m)` on a mesh cell:
independent of `r_*`, and of cardinality `≤ 259`. -/
noncomputable def meshStepCandidates (w w_hat : Vec2) (j₁ : ℤ) (r_m : ℝ) : Finset Vec2 :=
  if j₁ = 0 then {w}
  else
    let x₀ : ℝ := (j₁ : ℝ) * rhoRatio w w_hat r_m
    (Finset.Icc (⌈-1 - x₀⌉ : ℤ) (⌊257 - x₀⌋ : ℤ)).image fun j₀ =>
      (j₁ * w_hat.1 + j₀ * w.1, j₁ * w_hat.2 + j₀ * w.2)

lemma card_meshStepCandidates_le_259 (w w_hat : Vec2) (j₁ : ℤ) (r_m : ℝ) :
    (meshStepCandidates w w_hat j₁ r_m).card ≤ 259 := by
  unfold meshStepCandidates
  split_ifs
  · simp
  · exact le_trans Finset.card_image_le (mesh_j0_int_interval_card _)

/-- **Core Lemma 2.1 Step Theorem**: for every primitive `w` and `|j₁| ≤ 2 C_psi D Y`,
EVERY primitive target `w'` with `det2 w w' = j₁` that is simultaneously active with `w`
at SOME `r_* ∈ [r_m, r_m + h₀]` belongs to the fixed `r_*`-independent candidate set
`meshStepCandidates w w_hat j₁ r_m` of size `≤ 259`! -/
theorem mem_meshStepCandidates {w w_hat w' : Vec2} {j₁ : ℤ} {r_m r_star h₀ C_pos C_psi R D Y : ℝ}
    (hw : IsPrimitive w) (hw' : IsPrimitive w') (hbez : det2 w w_hat = 1)
    (hdet : det2 w w' = j₁)
    (hC_pos : 1 ≤ C_pos) (hC_psi : 4 ≤ C_psi) (hR : 1 ≤ R) (hD : 0 < D) (hY : 0 < Y)
    (hh₀_le : h₀ ≤ 1 / (2000 * C_pos * C_psi * R * D * Y))
    (hw2 : |(w.2 : ℝ)| ≤ C_pos * R * D * Y)
    (hj₁ : |(j₁ : ℝ)| ≤ 2 * C_psi * D * Y)
    (htau_lo : (1 : ℝ) / 16 ≤ tauPlusR r_star w) (htau_hi : tauPlusR r_star w ≤ 16)
    (htau'_lo : (1 : ℝ) / 16 ≤ tauPlusR r_star w') (htau'_hi : tauPlusR r_star w' ≤ 16)
    (hr_lo : r_m ≤ r_star) (hr_hi : r_star ≤ r_m + h₀) :
    w' ∈ meshStepCandidates w w_hat j₁ r_m := by
  unfold meshStepCandidates
  split_ifs with h0
  · subst h0
    rw [Finset.mem_singleton]
    exact primitive_det2_zero_unique hw hw' hdet (by linarith) (by linarith)
  · obtain ⟨j₀, hj₀⟩ := (det2_eq_iff_linear_comb hbez j₁).mp hdet
    rw [Finset.mem_image]
    refine ⟨j₀, ?_, hj₀.symm⟩
    have htau_pos : 0 < tauPlusR r_star w := by linarith
    have hratio : tauPlusR r_star w' / tauPlusR r_star w =
        (j₀ : ℝ) + (j₁ : ℝ) * rhoRatio w w_hat r_star := by
      rw [hj₀]
      unfold rhoRatio
      rw [div_eq_iff htau_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ htau_pos.ne']
      unfold tauPlusR
      dsimp only
      push_cast
      ring
    have hrat_lo : (1 : ℝ) / 256 ≤ (j₀ : ℝ) + (j₁ : ℝ) * rhoRatio w w_hat r_star := by
      rw [← hratio, le_div_iff₀ htau_pos]
      linarith
    have hrat_hi : (j₀ : ℝ) + (j₁ : ℝ) * rhoRatio w w_hat r_star ≤ 256 := by
      rw [← hratio, div_le_iff₀ htau_pos]
      linarith
    have hpert := j1_rho_perturb_le hbez hC_pos hC_psi hR hD hY hh₀_le hw2 hj₁
      htau_lo htau_hi hr_lo hr_hi
    have ⟨hlo, hhi⟩ := mesh_j0_bounds hrat_lo hrat_hi hpert
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩

/-- Lemma 2.1(1): A length-`2R` closed path starting with `k(J+1)` primes and introducing at most
`k` new primes per step visits at most `k(J+1) + 2kR` distinct primes. -/
lemma active_path_prime_count_le {k J R : ℕ}
    (initPrimes : Finset ℕ) (stepPrimes : Fin (2 * R) → Finset ℕ)
    (hinit : initPrimes.card ≤ k * (J + 1))
    (hstep : ∀ t, (stepPrimes t).card ≤ k) :
    (initPrimes ∪ Finset.univ.biUnion stepPrimes).card ≤ k * (J + 1) + 2 * k * R := by
  calc (initPrimes ∪ Finset.univ.biUnion stepPrimes).card
      ≤ initPrimes.card + (Finset.univ.biUnion stepPrimes).card := Finset.card_union_le _ _
    _ ≤ initPrimes.card + ∑ t : Fin (2 * R), (stepPrimes t).card := by
        gcongr; exact Finset.card_biUnion_le
    _ ≤ k * (J + 1) + ∑ _t : Fin (2 * R), k := by
        gcongr with t
        exact hstep t
    _ = k * (J + 1) + 2 * k * R := by
        simp [Finset.sum_const]; ring

/-- Recursive total weight of length-`L` walks starting at state `s`. -/
def walkMass {S : Type*} (next : S → Finset S) (edgeW : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, s => ∑ s' ∈ next s, edgeW s s' * walkMass next edgeW n s'

/-- Lemma 2.1(2) finite recursion: if a directed weighted graph on states has per-step outgoing
absolute weight bounded by `B` (uniformly over source states), then the total weight of all
length-`L` walks from any state `s` is at most `B ^ L`. -/
lemma weighted_walk_mass_bound {S : Type*}
    (next : S → Finset S) (edgeW : S → S → ℝ) (hedgeW : ∀ s s', 0 ≤ edgeW s s')
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ s, ∑ s' ∈ next s, edgeW s s' ≤ B) :
    ∀ (L : ℕ) (s : S), walkMass next edgeW L s ≤ B ^ L := by
  intro L
  induction L with
  | zero => intro s; simp [walkMass]
  | succ n ih =>
    intro s
    unfold walkMass
    calc ∑ s' ∈ next s, edgeW s s' * walkMass next edgeW n s'
        ≤ ∑ s' ∈ next s, edgeW s s' * B ^ n :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s') (hedgeW s s')
      _ = (∑ s' ∈ next s, edgeW s s') * B ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ B * B ^ n := mul_le_mul_of_nonneg_right (hrow s) (pow_nonneg hB n)
      _ = B ^ (n + 1) := by rw [pow_succ']

/-- Summing over `M_r` mesh cells yields the total active closed-path mass bound
`1 + M_r * M₀ * B ^ (2 * R)` of Lemma 2.1(2). -/
lemma total_active_path_mass_le {M_r R : ℕ} {M₀ B : ℝ}
    (cellMass : Fin M_r → ℝ) (hcell : ∀ m, cellMass m ≤ M₀ * B ^ (2 * R)) :
    1 + ∑ m : Fin M_r, cellMass m ≤ 1 + (M_r : ℝ) * (M₀ * B ^ (2 * R)) := by
  have hsum : ∑ m : Fin M_r, cellMass m ≤ ∑ _m : Fin M_r, M₀ * B ^ (2 * R) :=
    Finset.sum_le_sum fun m _ => hcell m
  simpa [Finset.sum_const, nsmul_eq_mul] using add_le_add_left hsum 1

end GoldbachE9
