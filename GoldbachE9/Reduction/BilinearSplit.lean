import GoldbachE9.Parameters
import GoldbachE9.Statement
import GoldbachE9.Combinatorics.Windows
import GoldbachE9.Reduction.Vaughan
import GoldbachE9.MinorArc.Lattice
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# Bilinear Reduction: Prime Cauchy–Schwarz, Shared-Prime Bound, Arc Kernel Split, Lemma 4.1, and Fine-Box Covering

This module formalizes the remaining bilinear reduction steps from `rev1` §§3.3–3.5, Lemma 4.1,
and `final-paper.md` §5.3:

1. **Cauchy–Schwarz in prime `u` & Chebyshev bound**:
   - `typeII_cauchy_schwarz_prime`
   - `chebyshev_prime_counting_le_explicit` and `chebyshev_prime_counting_le`
   - `typeII_cauchy_schwarz_prime_chebyshev`
2. **Divisor fourth-moment & Shared-Prime Bound (`rev1` Lemma 3.2)**:
   - `tau3`, `tau_sq_le_sum_tau3_nat`, `tau_sq_le_sum_tau3`
   - `harmonic_le_one_add_log`, `sum_tau3_div_le`, `sum_inv_sq_tail_le`
   - `shared_prime_pairs_card_le`, `shared_prime_pairs_card_le_windows`
   - `sum_tau_sq_ap_le`, `shared_prime_bilinear_bound`
3. **Major & Minor Arc Kernel Split (`rev1` §3.5)**:
   - `torusDist`, `majorArc`, `majorArcs`, `mem_majorArc_iff_abs`
   - `torusDist_rat_sub_ge`, `majorArcs_disjoint`, `volume_majorArcs_le`
   - `H_maj`, `H_min`, `H_maj_add_H_min`, `H_maj_norm_le`, `H_min_norm_le`,
     `H_maj_symm`, `H_min_symm`, `H_maj_im_eq_zero`, `H_min_im_eq_zero`,
     `H_maj_eq_zero_of_abs_gt`, `H_min_eq_zero_of_abs_gt`
4. **Lemma 4.1 (`rev1` §4.1)**:
   - `coprime_of_det_eq`, `det_ne_zero_of_coprime_bs`, `padded_vectors_physical`
5. **Fine-box covering (`final-paper.md` §5.3)**:
   - `fine_box_cover_card` and `fine_box_interior_bounds`
-/

open scoped BigOperators Classical ENNReal
open Finset MeasureTheory

namespace GoldbachE9

/-! ## Section 1: Cauchy–Schwarz in Prime `u` and Chebyshev Prime Counting Bound -/

section PrimeCauchySchwarz

/-- Cauchy–Schwarz over any finite set of primes `U_primes`. -/
theorem typeII_cauchy_schwarz_prime (U_primes : Finset ℕ) (B : ℕ → ℂ) :
    ‖∑ u ∈ U_primes, B u‖ ^ 2 ≤ (U_primes.card : ℝ) * ∑ u ∈ U_primes, ‖B u‖ ^ 2 := by
  have h1 : ‖∑ u ∈ U_primes, B u‖ ≤ ∑ u ∈ U_primes, ‖B u‖ := norm_sum_le U_primes B
  have h2 : ‖∑ u ∈ U_primes, B u‖ ^ 2 ≤ (∑ u ∈ U_primes, ‖B u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h2 (sq_sum_le_card_mul_sum_sq (s := U_primes) (f := fun u => ‖B u‖))

/-- Explicit Chebyshev upper bound on the prime counting function:
for every `x ≥ 2`, `π(x) ≤ (2 log 4 + 2) * x / log x`. -/
theorem chebyshev_prime_counting_le_explicit {x : ℝ} (hx : 2 ≤ x) :
    (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤
      (2 * Real.log 4 + 2) * x / Real.log x := by
  have hx1 : (1 : ℝ) < x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
  rw [hcard]
  have hcheb : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x :=
    Chebyshev.pi_le_log4_mul_div hx1
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0.le
  have hterm1 : Real.log 4 * x / Real.log (Real.sqrt x) = 2 * Real.log 4 * x / Real.log x := by
    rw [hlog_sqrt]
    field_simp [hlog_pos.ne']
  have hlog_le_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    linarith [hlog_sqrt, hlog_le_sqrt]
  have hterm2 : Real.sqrt x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlog_pos]
    calc Real.sqrt x * Real.log x
        ≤ Real.sqrt x * (2 * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left hlog_le hsqrt_pos.le
      _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx0.le]
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ)
      ≤ Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x := hcheb
    _ = 2 * Real.log 4 * x / Real.log x + Real.sqrt x := by rw [hterm1]
    _ ≤ 2 * Real.log 4 * x / Real.log x + 2 * x / Real.log x := by linarith
    _ = (2 * Real.log 4 + 2) * x / Real.log x := by ring

/-- Existential Chebyshev upper bound for `x ≥ 2`:
`∃ C > 0, ∀ x ≥ 2, #{p ≤ x : p prime} ≤ C * x / log x`. -/
theorem chebyshev_prime_counting_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ C * x / Real.log x := by
  refine ⟨2 * Real.log 4 + 2, ?_, fun x hx => chebyshev_prime_counting_le_explicit hx⟩
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  linarith

/-- Combined prime Cauchy–Schwarz + Chebyshev upper bound. -/
theorem typeII_cauchy_schwarz_prime_chebyshev {U_primes : Finset ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hsub : U_primes ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime) (B : ℕ → ℂ) :
    ‖∑ u ∈ U_primes, B u‖ ^ 2 ≤
      ((2 * Real.log 4 + 2) * x / Real.log x) * ∑ u ∈ U_primes, ‖B u‖ ^ 2 := by
  have hcard_le : (U_primes.card : ℝ) ≤ (2 * Real.log 4 + 2) * x / Real.log x := by
    calc (U_primes.card : ℝ)
        ≤ (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (2 * Real.log 4 + 2) * x / Real.log x := chebyshev_prime_counting_le_explicit hx
  have hsum_nonneg : 0 ≤ ∑ u ∈ U_primes, ‖B u‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans (typeII_cauchy_schwarz_prime U_primes B)
    (mul_le_mul_of_nonneg_right hcard_le hsum_nonneg)

end PrimeCauchySchwarz

/-! ## Section 2: Divisor Fourth-Moment and Shared-Prime Bound (`rev1` Lemma 3.2) -/

section SharedPrimeBound

/-- Triple-divisor function `τ_3(m) = ∑_{d ∣ m} τ(d)`. -/
def tau3 (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d.divisors.card

private def quadDivisors (v : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (v.divisors ×ˢ (v.divisors ×ˢ (v.divisors ×ˢ v.divisors))).filter
    (fun q => q.1 * q.2.1 * q.2.2.1 * q.2.2.2 = v)

private lemma card_divisors_sq_le_quadDivisors {v : ℕ} (hv : 1 ≤ v) :
    v.divisors.card ^ 2 ≤ (quadDivisors v).card := by
  have hv0 : v ≠ 0 := by omega
  let f : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun xy =>
    let g := Nat.gcd xy.1 xy.2
    (g, xy.1 / g, xy.2 / g, v / Nat.lcm xy.1 xy.2)
  have hmaps : (v.divisors ×ˢ v.divisors).image f ⊆ quadDivisors v := by
    intro q hq
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
    rcases hxy with ⟨⟨hx_dvd, _⟩, ⟨hy_dvd, _⟩⟩
    have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_dvd hv
    set g := Nat.gcd x y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx_pos
    have hgx : g ∣ x := Nat.gcd_dvd_left x y
    have hgy : g ∣ y := Nat.gcd_dvd_right x y
    have hmul_x : g * (x / g) = x := Nat.mul_div_cancel' hgx
    have hmul_y : g * (y / g) = y := Nat.mul_div_cancel' hgy
    have hlcm_eq : g * (x / g) * (y / g) = Nat.lcm x y := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * (g * (x / g) * (y / g))
          = (g * (x / g)) * (g * (y / g)) := by ring
        _ = x * y := by rw [hmul_x, hmul_y]
        _ = g * Nat.lcm x y := (Nat.gcd_mul_lcm x y).symm
    have hlcm_dvd : Nat.lcm x y ∣ v := Nat.lcm_dvd hx_dvd hy_dvd
    have hprod_eq : g * (x / g) * (y / g) * (v / Nat.lcm x y) = v := by
      rw [hlcm_eq, Nat.mul_div_cancel' hlcm_dvd]
    simp only [quadDivisors, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, f]
    refine ⟨⟨⟨dvd_trans hgx hx_dvd, hv0⟩, ⟨dvd_trans (Nat.div_dvd_of_dvd hgx) hx_dvd, hv0⟩,
      ⟨dvd_trans (Nat.div_dvd_of_dvd hgy) hy_dvd, hv0⟩,
      ⟨Nat.div_dvd_of_dvd hlcm_dvd, hv0⟩⟩, hprod_eq⟩
  have hinj : Set.InjOn f ((v.divisors ×ˢ v.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    simp only [f, Prod.mk.injEq] at heq
    have hx₁ : Nat.gcd x₁ y₁ * (x₁ / Nat.gcd x₁ y₁) = x₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left x₁ y₁)
    have hy₁ : Nat.gcd x₁ y₁ * (y₁ / Nat.gcd x₁ y₁) = y₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right x₁ y₁)
    have hx₂ : Nat.gcd x₂ y₂ * (x₂ / Nat.gcd x₂ y₂) = x₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂ y₂)
    have hy₂ : Nat.gcd x₂ y₂ * (y₂ / Nat.gcd x₂ y₂) = y₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right x₂ y₂)
    ext
    · dsimp only
      rw [← hx₁, ← hx₂, heq.2.1, heq.1]
    · dsimp only
      rw [← hy₁, ← hy₂, heq.2.2.1, heq.1]
  calc v.divisors.card ^ 2
      = (v.divisors ×ˢ v.divisors).card := by rw [Finset.card_product, sq]
    _ = ((v.divisors ×ˢ v.divisors).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (quadDivisors v).card := Finset.card_le_card hmaps

private lemma card_quadDivisors_filter_eq_sum_tau3 {v : ℕ} (hv : 1 ≤ v) :
    ((quadDivisors v).filter (fun q => (q.1 * q.2.1 * q.2.2.1) ^ 4 ≤ v ^ 3)).card =
      ∑ m ∈ v.divisors.filter (fun m => m ^ 4 ≤ v ^ 3), tau3 m := by
  have hv0 : v ≠ 0 := by omega
  let Q₄ := (quadDivisors v).filter (fun q => (q.1 * q.2.1 * q.2.2.1) ^ 4 ≤ v ^ 3)
  let M := v.divisors.filter (fun m => m ^ 4 ≤ v ^ 3)
  have hmaps : ∀ q ∈ Q₄, q.1 * q.2.1 * q.2.2.1 ∈ M := by
    intro q hq
    simp only [Q₄, quadDivisors, M, Finset.mem_filter, Nat.mem_divisors] at hq ⊢
    exact ⟨⟨⟨q.2.2.2, hq.1.2.symm⟩, hv0⟩, hq.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_dvd : m ∣ v := (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hv
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hm_pow : m ^ 4 ≤ v ^ 3 := (Finset.mem_filter.mp hm).2
  let S := m.divisors.sigma (fun e => e.divisors)
  have hS_card : S.card = tau3 m := by
    unfold S tau3
    rw [Finset.card_sigma]
  rw [← hS_card]
  refine Finset.card_bij (fun q _ => (⟨q.1 * q.2.1, q.1⟩ : Σ e : ℕ, ℕ)) ?_ ?_ ?_
  · intro q hq
    simp only [Q₄, quadDivisors, Finset.mem_filter] at hq
    have hprod_m : q.1 * q.2.1 * q.2.2.1 = m := hq.2
    have he_dvd : q.1 * q.2.1 ∣ m := ⟨q.2.2.1, hprod_m.symm⟩
    have he_pos : 0 < q.1 * q.2.1 := Nat.pos_of_dvd_of_pos he_dvd hm_pos
    simp only [S, Finset.mem_sigma, Nat.mem_divisors]
    exact ⟨⟨he_dvd, hm0⟩, ⟨⟨q.2.1, rfl⟩, he_pos.ne'⟩⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨he_eq, ha_eq⟩
    simp only [Q₄, quadDivisors, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hq₁ hq₂
    have ha1_pos : 0 < q₁.1 := Nat.pos_of_dvd_of_pos hq₁.1.1.1.1.1 hv
    have he1_pos : 0 < q₁.1 * q₁.2.1 :=
      Nat.mul_pos ha1_pos (Nat.pos_of_dvd_of_pos hq₁.1.1.1.2.1.1 hv)
    have hb_eq : q₁.2.1 = q₂.2.1 := by
      apply Nat.eq_of_mul_eq_mul_left ha1_pos
      rw [he_eq, ha_eq]
    have hc_eq : q₁.2.2.1 = q₂.2.2.1 := by
      apply Nat.eq_of_mul_eq_mul_left he1_pos
      rw [hq₁.2, ← hq₂.2, he_eq]
    have hd_eq : q₁.2.2.2 = q₂.2.2.2 := by
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      calc m * q₁.2.2.2 = q₁.1 * q₁.2.1 * q₁.2.2.1 * q₁.2.2.2 := by rw [hq₁.2]
        _ = v := hq₁.1.1.2
        _ = q₂.1 * q₂.2.1 * q₂.2.2.1 * q₂.2.2.2 := hq₂.1.1.2.symm
        _ = m * q₂.2.2.2 := by rw [hq₂.2]
    rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
    rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
    dsimp only at ha_eq hb_eq hc_eq hd_eq
    subst ha_eq; subst hb_eq; subst hc_eq; subst hd_eq; rfl
  · intro ⟨e, a⟩ hea
    simp only [S, Finset.mem_sigma, Nat.mem_divisors] at hea
    rcases hea with ⟨⟨he_dvd, _⟩, ⟨ha_dvd, _⟩⟩
    refine ⟨(a, e / a, m / e, v / m), ?_, ?_⟩
    · have hae : a * (e / a) = e := Nat.mul_div_cancel' ha_dvd
      have hem : e * (m / e) = m := Nat.mul_div_cancel' he_dvd
      have hmv : m * (v / m) = v := Nat.mul_div_cancel' hm_dvd
      have hprod_m : a * (e / a) * (m / e) = m := by rw [hae, hem]
      have hprod_v : a * (e / a) * (m / e) * (v / m) = v := by rw [hprod_m, hmv]
      simp only [Q₄, quadDivisors, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      refine ⟨⟨⟨⟨⟨dvd_trans ha_dvd (dvd_trans he_dvd hm_dvd), hv0⟩,
        ⟨dvd_trans (Nat.div_dvd_of_dvd ha_dvd) (dvd_trans he_dvd hm_dvd), hv0⟩,
        ⟨dvd_trans (Nat.div_dvd_of_dvd he_dvd) hm_dvd, hv0⟩,
        ⟨Nat.div_dvd_of_dvd hm_dvd, hv0⟩⟩, hprod_v⟩, ?_⟩, hprod_m⟩
      rw [hprod_m]
      exact hm_pow
    · simp [Nat.mul_div_cancel' ha_dvd]

/-- Elementary divisor fourth-moment bound in `ℕ`:
`τ(v)^2 ≤ τ_4(v) ≤ 4 ∑_{m ∣ v, m^4 ≤ v^3} τ_3(m)` for every `v ≥ 1`. -/
theorem tau_sq_le_sum_tau3_nat {v : ℕ} (hv : 1 ≤ v) :
    v.divisors.card ^ 2 ≤
      4 * ∑ m ∈ v.divisors.filter (fun m => m ^ 4 ≤ v ^ 3), tau3 m := by
  let Q₄ := (quadDivisors v).filter (fun q => (q.1 * q.2.1 * q.2.2.1) ^ 4 ≤ v ^ 3)
  let s1 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1)
  let s2 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (q.1, q.2.2.2, q.2.2.1, q.2.1)
  let s3 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
  have hcover : quadDivisors v ⊆ Q₄ ∪ (Q₄.image s3 ∪ (Q₄.image s2 ∪ Q₄.image s1)) := by
    intro q hq
    rcases q with ⟨a, b, c, d⟩
    simp only [quadDivisors, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨ha, hb, hc, hd⟩, hprod⟩
    have hge : v ≤ a ^ 4 ∨ v ≤ b ^ 4 ∨ v ≤ c ^ 4 ∨ v ≤ d ^ 4 := by
      by_contra hlt
      push Not at hlt
      rcases hlt with ⟨h1, h2, h3, h4⟩
      have hmul : a ^ 4 * b ^ 4 * c ^ 4 * d ^ 4 < v * v * v * v := by
        have h12 : a ^ 4 * b ^ 4 < v * v := Nat.mul_lt_mul'' h1 h2
        have h123 : a ^ 4 * b ^ 4 * c ^ 4 < v * v * v := Nat.mul_lt_mul'' h12 h3
        exact Nat.mul_lt_mul'' h123 h4
      have heq : a ^ 4 * b ^ 4 * c ^ 4 * d ^ 4 = v * v * v * v := by
        calc a ^ 4 * b ^ 4 * c ^ 4 * d ^ 4 = (a * b * c * d) ^ 4 := by ring
          _ = v ^ 4 := by rw [hprod]
          _ = v * v * v * v := by ring
      omega
    have hpow_step : ∀ {x y : ℕ}, x * y = v → v ≤ y ^ 4 → x ^ 4 ≤ v ^ 3 := by
      intro x y hxy hy
      have h1 : x ^ 4 * v ≤ v ^ 3 * v := by
        calc x ^ 4 * v ≤ x ^ 4 * y ^ 4 := Nat.mul_le_mul_left _ hy
          _ = (x * y) ^ 4 := by ring
          _ = v ^ 4 := by rw [hxy]
          _ = v ^ 3 * v := by ring
      exact Nat.le_of_mul_le_mul_right h1 hv
    simp only [Finset.mem_union, Finset.mem_image]
    rcases hge with h1 | h2 | h3 | h4
    · right; right; right
      refine ⟨(d, b, c, a), ?_, rfl⟩
      simp only [Q₄, quadDivisors, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hd, hb, hc, ha⟩, by linarith [hprod]⟩, hpow_step (by linarith [hprod]) h1⟩
    · right; right; left
      refine ⟨(a, d, c, b), ?_, rfl⟩
      simp only [Q₄, quadDivisors, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha, hd, hc, hb⟩, by linarith [hprod]⟩, hpow_step (by linarith [hprod]) h2⟩
    · right; left
      refine ⟨(a, b, d, c), ?_, rfl⟩
      simp only [Q₄, quadDivisors, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨ha, hb, hd, hc⟩, by linarith [hprod]⟩, hpow_step (by linarith [hprod]) h3⟩
    · left
      simp only [Q₄, quadDivisors, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha, hb, hc, hd⟩, hprod⟩, hpow_step hprod h4⟩
  have hcard_quad : (quadDivisors v).card ≤ 4 * Q₄.card := by
    calc (quadDivisors v).card
        ≤ (Q₄ ∪ (Q₄.image s3 ∪ (Q₄.image s2 ∪ Q₄.image s1))).card := Finset.card_le_card hcover
      _ ≤ Q₄.card + (Q₄.image s3 ∪ (Q₄.image s2 ∪ Q₄.image s1)).card := Finset.card_union_le _ _
      _ ≤ Q₄.card + ((Q₄.image s3).card + (Q₄.image s2 ∪ Q₄.image s1).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ Q₄.card + ((Q₄.image s3).card + ((Q₄.image s2).card + (Q₄.image s1).card)) :=
          Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ ≤ Q₄.card + (Q₄.card + (Q₄.card + Q₄.card)) := by
          have c1 := Finset.card_image_le (s := Q₄) (f := s1)
          have c2 := Finset.card_image_le (s := Q₄) (f := s2)
          have c3 := Finset.card_image_le (s := Q₄) (f := s3)
          omega
      _ = 4 * Q₄.card := by ring
  calc v.divisors.card ^ 2
      ≤ (quadDivisors v).card := card_divisors_sq_le_quadDivisors hv
    _ ≤ 4 * Q₄.card := hcard_quad
    _ = 4 * ∑ m ∈ v.divisors.filter (fun m => m ^ 4 ≤ v ^ 3), tau3 m := by
        rw [card_quadDivisors_filter_eq_sum_tau3 hv]

/-- Real-valued elementary divisor bound (`rev1` Lemma 3.2 Step 1):
`τ(v)^2 ≤ 4 ∑_{d ∣ v, d^4 ≤ v^3} τ_3(d)` for every `v ≥ 1`. -/
theorem tau_sq_le_sum_tau3 {v : ℕ} (hv : 1 ≤ v) :
    (v.divisors.card : ℝ) ^ 2 ≤
      4 * ∑ d ∈ v.divisors.filter (fun d : ℕ => (d : ℝ) ^ 4 ≤ (v : ℝ) ^ 3), (tau3 d : ℝ) := by
  have hnat := tau_sq_le_sum_tau3_nat hv
  have hfilt : v.divisors.filter (fun d : ℕ => (d : ℝ) ^ 4 ≤ (v : ℝ) ^ 3) =
      v.divisors.filter (fun d : ℕ => d ^ 4 ≤ v ^ 3) := by
    ext d
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by exact_mod_cast h2⟩
  rw [hfilt]
  exact_mod_cast hnat

/-- Harmonic sum bound: `∑_{n=1}^X 1/n ≤ 1 + log X` for every `X ≥ 1`. -/
theorem harmonic_le_one_add_log {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (X : ℝ) := by
  induction X with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hk1_pos.ne']
          ring
        linarith
      linarith

/-- Bound on `∑_{m=1}^X τ_3(m) / m ≤ (1 + log X)^3` for every `X ≥ 1`. -/
theorem sum_tau3_div_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, (tau3 m : ℝ) / (m : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 3 := by
  let I := Finset.Icc 1 X
  let T := I ×ˢ (I ×ˢ I)
  have htau3_eq : ∀ m ∈ I, (tau3 m : ℝ) / (m : ℝ) =
      ∑ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 = m),
        ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmX : m ≤ X := (Finset.mem_Icc.mp hm).2
    have hm0 : m ≠ 0 := by omega
    have hconst : ∀ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 = m),
        ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) =
          (1 : ℝ) / (m : ℝ) := by
      intro t ht
      have hprod : t.1 * t.2.1 * t.2.2 = m := (Finset.mem_filter.mp ht).2
      have hprodR : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) = (m : ℝ) := by exact_mod_cast hprod
      rw [← hprodR]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (T.filter (fun t => t.1 * t.2.1 * t.2.2 = m)).card = tau3 m := by
      let S := m.divisors.sigma (fun e => e.divisors)
      have hS : S.card = tau3 m := by unfold S tau3; rw [Finset.card_sigma]
      rw [← hS]
      refine Finset.card_bij (fun t _ => (⟨t.1 * t.2.1, t.1⟩ : Σ e : ℕ, ℕ)) ?_ ?_ ?_
      · intro t ht
        have hprod : t.1 * t.2.1 * t.2.2 = m := (Finset.mem_filter.mp ht).2
        have he_dvd : t.1 * t.2.1 ∣ m := ⟨t.2.2, hprod.symm⟩
        have he_pos : 0 < t.1 * t.2.1 := Nat.pos_of_dvd_of_pos he_dvd hm1
        simp only [S, Finset.mem_sigma, Nat.mem_divisors]
        exact ⟨⟨he_dvd, hm0⟩, ⟨⟨t.2.1, rfl⟩, he_pos.ne'⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨he_eq, ha_eq⟩
        simp only [T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht₁ ht₂
        have ha1_pos : 0 < t₁.1 := by omega
        have he1_pos : 0 < t₁.1 * t₁.2.1 := Nat.mul_pos ha1_pos (by omega)
        have hb_eq : t₁.2.1 = t₂.2.1 := by
          apply Nat.eq_of_mul_eq_mul_left ha1_pos
          rw [he_eq, ha_eq]
        have hc_eq : t₁.2.2 = t₂.2.2 := by
          apply Nat.eq_of_mul_eq_mul_left he1_pos
          rw [ht₁.2, ← ht₂.2, he_eq]
        rcases t₁ with ⟨a₁, b₁, c₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂⟩
        dsimp only at ha_eq hb_eq hc_eq
        subst ha_eq; subst hb_eq; subst hc_eq; rfl
      · intro ⟨e, a⟩ hea
        simp only [S, Finset.mem_sigma, Nat.mem_divisors] at hea
        rcases hea with ⟨⟨he_dvd, _⟩, ⟨ha_dvd, _⟩⟩
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (dvd_trans ha_dvd he_dvd) hm1
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hm1
        have ha_le : a ≤ X := le_trans (Nat.le_of_dvd hm1 (dvd_trans ha_dvd he_dvd)) hmX
        have hb_pos : 0 < e / a := Nat.div_pos (Nat.le_of_dvd he_pos ha_dvd) ha_pos
        have hb_le : e / a ≤ X :=
          le_trans (Nat.le_of_dvd hm1 (dvd_trans (Nat.div_dvd_of_dvd ha_dvd) he_dvd)) hmX
        have hc_pos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd hm1 he_dvd) he_pos
        have hc_le : m / e ≤ X := le_trans (Nat.le_of_dvd hm1 (Nat.div_dvd_of_dvd he_dvd)) hmX
        refine ⟨(a, e / a, m / e), ?_, ?_⟩
        · simp only [T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩, ⟨hc_pos, hc_le⟩⟩, ?_⟩
          rw [Nat.mul_div_cancel' ha_dvd, Nat.mul_div_cancel' he_dvd]
        · simp [Nat.mul_div_cancel' ha_dvd]
    rw [hcard]
    ring
  have hsum_le : ∑ m ∈ I, (tau3 m : ℝ) / (m : ℝ) ≤ (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) ^ 3 := by
    rw [Finset.sum_congr rfl htau3_eq]
    have hfilt_eq : ∀ m ∈ I,
        (T.filter (fun t => t.1 * t.2.1 * t.2.2 ∈ I)).filter (fun t => t.1 * t.2.1 * t.2.2 = m) =
        T.filter (fun t => t.1 * t.2.1 * t.2.2 = m) := by
      intro m hm
      ext t
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨ht, _⟩, heq⟩; exact ⟨ht, heq⟩
      · rintro ⟨ht, heq⟩; exact ⟨⟨ht, heq.symm ▸ hm⟩, heq⟩
    have hfib' : ∑ m ∈ I, ∑ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 = m),
          ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) =
        ∑ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 ∈ I),
          ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) := by
      calc ∑ m ∈ I, ∑ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 = m),
            ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ))
          = ∑ m ∈ I, ∑ t ∈ (T.filter (fun t => t.1 * t.2.1 * t.2.2 ∈ I)).filter
              (fun t => t.1 * t.2.1 * t.2.2 = m),
            ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [hfilt_eq m hm]
        _ = ∑ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 ∈ I),
            ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) := by
              refine Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2) ?_ _
              intro t ht; exact (Finset.mem_filter.mp ht).2
    rw [hfib']
    calc ∑ t ∈ T.filter (fun t => t.1 * t.2.1 * t.2.2 ∈ I),
          ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ))
        ≤ ∑ t ∈ T, ((1 : ℝ) / (t.1 : ℝ)) * ((1 : ℝ) / (t.2.1 : ℝ)) * ((1 : ℝ) / (t.2.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) ^ 3 := by
          unfold T
          rw [Finset.sum_product]
          simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
  have hnonneg : 0 ≤ ∑ n ∈ I, (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact le_trans hsum_le (pow_le_pow_left₀ hnonneg (harmonic_le_one_add_log hX) 3)

/-- Tail bound for inverse squares: for any `L > 0` and any finite set `P` of integers
`p ≥ 2` with `p > L`, `∑_{p ∈ P} 1 / p^2 ≤ 2 / L`. -/
theorem sum_inv_sq_tail_le {P : Finset ℕ} {L : ℝ} (hL : 0 < L)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ L < (p : ℝ)) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / L := by
  by_cases hPe : P = ∅
  · subst hPe
    simp only [Finset.sum_empty]
    positivity
  · let M : ℕ := max 1 ⌊L⌋₊
    have hM_pos : 1 ≤ M := le_max_left 1 _
    let N : ℕ := P.sup id
    have hsub : P ⊆ Finset.Icc (M + 1) N := by
      intro p hp
      rw [Finset.mem_Icc]
      have ⟨hp2, hpL⟩ := hP p hp
      have hMp : M + 1 ≤ p := by
        dsimp only [M]
        rcases le_or_gt ⌊L⌋₊ 1 with hfl | hfl
        · rw [max_eq_left hfl]; omega
        · rw [max_eq_right (le_of_lt hfl)]
          have hfl_lt : (⌊L⌋₊ : ℝ) < (p : ℝ) := lt_of_le_of_lt (Nat.floor_le hL.le) hpL
          have hfl_lt_nat : ⌊L⌋₊ < p := by exact_mod_cast hfl_lt
          omega
      exact ⟨hMp, Finset.le_sup (f := id) hp⟩
    have htelesc : ∀ k : ℕ,
        ∑ n ∈ Finset.Icc (M + 1) (M + k),
          ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
        (1 : ℝ) / (M : ℝ) - (1 : ℝ) / ((M + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show M + (k + 1) = (M + k) + 1 by ring,
            Finset.sum_Icc_succ_top (by omega : M + 1 ≤ M + k + 1), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hMN : M ≤ N := by
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hPe
      have h1 := (Finset.mem_Icc.mp (hsub hp)).1
      have h2 := (Finset.mem_Icc.mp (hsub hp)).2
      omega
    have hstep : ∀ n ∈ Finset.Icc (M + 1) N,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega)]
        norm_num
      rw [hcast]
      have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
        have hne : (n : ℝ) - 1 ≠ 0 := by linarith [hcast]
        field_simp [hne, hn_pos.ne']
        ring
      rw [hdiff]
      have hle : ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (mul_pos (by linarith [hcast]) hn_pos) hle
    have hinvM : (1 : ℝ) / (M : ℝ) ≤ 2 / L := by
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      rw [div_le_div_iff₀ hM_posR hL]
      dsimp only [M]
      rcases le_or_gt L 2 with hL2 | hL2
      · have : (1 : ℝ) ≤ ((max 1 ⌊L⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 ⌊L⌋₊
        linarith
      · have hfl_ge1 : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; linarith)
        rw [max_eq_right hfl_ge1]
        have hlt : L < (⌊L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one L
        have hflR : (1 : ℝ) ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
        linarith
    calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Icc (M + 1) N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (1 : ℝ) / (M : ℝ) - (1 : ℝ) / (N : ℝ) := by
          have h := htelesc (N - M)
          rwa [Nat.add_sub_cancel' hMN] at h
      _ ≤ (1 : ℝ) / (M : ℝ) := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
          linarith
      _ ≤ 2 / L := hinvM

/-- Shared-prime pair count bound (`rev1` Lemma 3.2 Step 3):
the number of non-coprime pairs `(a, b) ∈ (A ∩ [Y, 4Y])²` whose prime factors lie in `P_all`
(primes `> exp lam₁`) is at most `∑_{p ∈ P_all} (4 Y / p)² ≤ 32 Y² exp(-lam₁)`. -/
theorem shared_prime_pairs_card_le {P_all A : Finset ℕ} {Y lam₁ : ℝ} (hY : 0 < Y)
    (hP : ∀ p ∈ P_all, p.Prime ∧ Real.exp lam₁ < (p : ℝ))
    (hA : ∀ a ∈ A, 0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_all) :
    let A_Y := A.filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤
      ∑ p ∈ P_all, (4 * Y / (p : ℝ)) ^ 2) ∧
    ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤
      32 * Y ^ 2 * Real.exp (-lam₁)) := by
  intro A_Y
  let S := (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)
  have hcover : S ⊆ P_all.biUnion (fun p => (A_Y.filter (p ∣ ·)) ×ˢ (A_Y.filter (p ∣ ·))) := by
    intro ⟨a, b⟩ hab
    simp only [S, Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, hncop⟩
    have hgcd_ne : Nat.gcd a b ≠ 1 := by
      rwa [Nat.coprime_iff_gcd_eq_one] at hncop
    let p := (Nat.gcd a b).minFac
    have hp : p.Prime := Nat.minFac_prime hgcd_ne
    have hpdvd : p ∣ Nat.gcd a b := Nat.minFac_dvd _
    have hpa : p ∣ a := dvd_trans hpdvd (Nat.gcd_dvd_left a b)
    have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right a b)
    have hp_mem : p ∈ P_all := (hA a (Finset.mem_filter.mp ha).1).2 p hp hpa
    exact Finset.mem_biUnion.mpr ⟨p, hp_mem,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hpa⟩, Finset.mem_filter.mpr ⟨hb, hpb⟩⟩⟩
  have hcard_p : ∀ p ∈ P_all,
      (((A_Y.filter (p ∣ ·)).card : ℝ)) ≤ 4 * Y / (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (hP p hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hinj : Set.InjOn (fun a => a / p) ((A_Y.filter (p ∣ ·) : Finset ℕ) : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 : p ∣ a₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
      have h2 : p ∣ a₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2
      dsimp only at heq
      calc a₁ = p * (a₁ / p) := (Nat.mul_div_cancel' h1).symm
        _ = p * (a₂ / p) := by rw [heq]
        _ = a₂ := Nat.mul_div_cancel' h2
    have hmap : (A_Y.filter (p ∣ ·)).image (fun a => a / p) ⊆ Finset.Icc 1 ⌊4 * Y / (p : ℝ)⌋₊ := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
      have ⟨haY, hpa⟩ := Finset.mem_filter.mp ha
      have ⟨haA, _, ha_le⟩ := Finset.mem_filter.mp haY
      have ha_pos : 0 < a := (hA a haA).1
      rw [Finset.mem_Icc]
      refine ⟨Nat.div_pos (Nat.le_of_dvd ha_pos hpa) hp_prime.pos, Nat.le_floor ?_⟩
      have hdivR : ((a / p : ℕ) : ℝ) = (a : ℝ) / (p : ℝ) := Nat.cast_div hpa hp_pos.ne'
      rw [hdivR]
      exact div_le_div_of_nonneg_right ha_le hp_pos.le
    have hle_nat : (A_Y.filter (p ∣ ·)).card ≤ ⌊4 * Y / (p : ℝ)⌋₊ := by
      calc (A_Y.filter (p ∣ ·)).card
          = ((A_Y.filter (p ∣ ·)).image (fun a => a / p)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ⌊4 * Y / (p : ℝ)⌋₊).card := Finset.card_le_card hmap
        _ = ⌊4 * Y / (p : ℝ)⌋₊ := by simp
    calc ((A_Y.filter (p ∣ ·)).card : ℝ)
        ≤ (⌊4 * Y / (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hle_nat
      _ ≤ 4 * Y / (p : ℝ) := Nat.floor_le (by positivity)
  have h1 : (S.card : ℝ) ≤ ∑ p ∈ P_all, (4 * Y / (p : ℝ)) ^ 2 := by
    have hnat : S.card ≤ ∑ p ∈ P_all, (A_Y.filter (p ∣ ·)).card ^ 2 := by
      calc S.card
          ≤ (P_all.biUnion (fun p => (A_Y.filter (p ∣ ·)) ×ˢ (A_Y.filter (p ∣ ·)))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ p ∈ P_all, ((A_Y.filter (p ∣ ·)) ×ˢ (A_Y.filter (p ∣ ·))).card :=
            Finset.card_biUnion_le
        _ = ∑ p ∈ P_all, (A_Y.filter (p ∣ ·)).card ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_product, sq]
    calc (S.card : ℝ)
        ≤ ∑ p ∈ P_all, ((A_Y.filter (p ∣ ·)).card : ℝ) ^ 2 := by exact_mod_cast hnat
      _ ≤ ∑ p ∈ P_all, (4 * Y / (p : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun p hp => pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard_p p hp) 2
  have h2 : ∑ p ∈ P_all, (4 * Y / (p : ℝ)) ^ 2 ≤ 32 * Y ^ 2 * Real.exp (-lam₁) := by
    have htail : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / Real.exp lam₁ :=
      sum_inv_sq_tail_le (Real.exp_pos lam₁) (fun p hp => ⟨(hP p hp).1.two_le, (hP p hp).2⟩)
    calc ∑ p ∈ P_all, (4 * Y / (p : ℝ)) ^ 2
        = 16 * Y ^ 2 * ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 16 * Y ^ 2 * (2 / Real.exp lam₁) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 32 * Y ^ 2 * Real.exp (-lam₁) := by
          rw [Real.exp_neg]
          ring
  exact ⟨h1, le_trans h1 h2⟩

/-- Specialization of `shared_prime_pairs_card_le` to `WindowConfig.activeProducts`. -/
theorem shared_prime_pairs_card_le_windows {k : ℕ} (hk : 0 < k) (cfg : WindowConfig k) {N : ℕ}
    (hsep : cfg.WindowsSeparated N) {Y : ℝ} (hY : 0 < Y) :
    let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    let P_all := Finset.univ.biUnion (fun i : Fin k => cfg.primeWindow N i)
    let lam₁ := cfg.lam N ⟨0, hk⟩
    ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤
      ∑ p ∈ P_all, (4 * Y / (p : ℝ)) ^ 2) ∧
    ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤
      32 * Y ^ 2 * Real.exp (-lam₁)) := by
  refine shared_prime_pairs_card_le hY ?_ ?_
  · intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    have hmem := (WindowConfig.mem_primeWindow_iff cfg N i).mp hpi
    refine ⟨hmem.1, ?_⟩
    have hlam : cfg.lam N ⟨0, hk⟩ ≤ cfg.lam N i := by
      rcases eq_or_lt_of_le (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le i.1) with heq | hlt
      · rw [heq]
      · have h1 := hsep.2 ⟨0, hk⟩ i hlt
        have hpos := hsep.1 ⟨0, hk⟩
        have hc := cfg.hc ⟨0, hk⟩
        nlinarith
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr hlam) hmem.2.1
  · intro a ha
    obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
    refine ⟨Finset.prod_pos fun i _ => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.pos,
      fun p hp hdvd => ?_⟩
    obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff r).mp hdvd
    have hp_eq : p = r i :=
      (Nat.prime_dvd_prime_iff_eq hp ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1).mp hpi
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp_eq ▸ hr i⟩

/-- Mean square of the divisor function along the shifted progression `h - a * u`
(`rev1` Lemma 3.2 Step 1): for `X ≥ 1`, `0 < Y` with `Y^4 ≤ 4X`, `Y ≤ a`, and `(a, h) = 1`,
`∑_{u : 1 ≤ h - a u ≤ 4X} τ(h - a u)^2 ≤ 256 (X / Y) (log(4X))^3`. -/
theorem sum_tau_sq_ap_le {h X a : ℕ} {Y : ℝ} (hX : 1 ≤ X) (hY : 0 < Y)
    (hY4 : Y ^ 4 ≤ 4 * (X : ℝ)) (ha_pos : 0 < a) (ha_ge : Y ≤ (a : ℝ)) (hcop : Nat.Coprime a h) :
    ∑ u ∈ (Finset.Icc 1 h).filter (fun u => a * u < h ∧ h - a * u ≤ 4 * X),
      ((h - a * u).divisors.card : ℝ) ^ 2 ≤
    256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 := by
  let U := (Finset.Icc 1 h).filter (fun u => a * u < h ∧ h - a * u ≤ 4 * X)
  let D := (Finset.Icc 1 (4 * X)).filter (fun d => d ^ 4 ≤ (4 * X) ^ 3)
  have hstep1 : ∑ u ∈ U, ((h - a * u).divisors.card : ℝ) ^ 2 ≤
      4 * ∑ u ∈ U, ∑ d ∈ D.filter (fun d => d ∣ h - a * u), (tau3 d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have ⟨_, hlt, hle⟩ := Finset.mem_filter.mp hu
    have hv1 : 1 ≤ h - a * u := by omega
    calc ((h - a * u).divisors.card : ℝ) ^ 2
        ≤ 4 * ∑ d ∈ (h - a * u).divisors.filter
              (fun d : ℕ => (d : ℝ) ^ 4 ≤ ((h - a * u : ℕ) : ℝ) ^ 3),
            (tau3 d : ℝ) := tau_sq_le_sum_tau3 hv1
      _ ≤ 4 * ∑ d ∈ D.filter (fun d => d ∣ h - a * u), (tau3 d : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hv1
          have hd_le : d ≤ 4 * X := le_trans (Nat.le_of_dvd hv1 hd.1.1) hle
          have hd_pow_nat : d ^ 4 ≤ (h - a * u) ^ 3 := by exact_mod_cast hd.2
          have hd_pow : d ^ 4 ≤ (4 * X) ^ 3 := le_trans hd_pow_nat (Nat.pow_le_pow_left hle 3)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_pow⟩, hd.1.1⟩
  have hswap : ∑ u ∈ U, ∑ d ∈ D.filter (fun d => d ∣ h - a * u), (tau3 d : ℝ) =
      ∑ d ∈ D, (tau3 d : ℝ) * ((U.filter (fun u => d ∣ h - a * u)).card : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfiber_card : ∀ d ∈ D,
      ((U.filter (fun u => d ∣ h - a * u)).card : ℝ) ≤ 4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) + 1 := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    let F := U.filter (fun u => d ∣ h - a * u)
    change (F.card : ℝ) ≤ 4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) + 1
    by_cases hFe : F = ∅
    · rw [hFe]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
      let u₀ := F.min' hFne
      have hu₀_mem : u₀ ∈ F := Finset.min'_mem F hFne
      have ⟨hu₀_U, hd_u₀⟩ := Finset.mem_filter.mp hu₀_mem
      have ⟨_, hu₀_lt, hu₀_le⟩ := Finset.mem_filter.mp hu₀_U
      have hcop_da : Nat.Coprime d a := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd d a).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d a)
        have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d a)
        have hp_sub : p ∣ h - a * u₀ := dvd_trans hpd hd_u₀
        have hp_au : p ∣ a * u₀ := dvd_mul_of_dvd_left hpa u₀
        have hp_h : p ∣ h := by
          have := Nat.dvd_add hp_sub hp_au
          rwa [Nat.sub_add_cancel (le_of_lt hu₀_lt)] at this
        have hp_gcd : p ∣ Nat.gcd a h := Nat.dvd_gcd hpa hp_h
        rw [hcop.gcd_eq_one] at hp_gcd
        exact hp.ne_one (Nat.eq_one_of_dvd_one hp_gcd)
      have hdiv_diff : ∀ u ∈ F, u₀ ≤ u ∧ d ∣ u - u₀ ∧ a * (u - u₀) ≤ 4 * X := by
        intro u hu
        have hle0 : u₀ ≤ u := Finset.min'_le F u hu
        have ⟨hu_U, hd_u⟩ := Finset.mem_filter.mp hu
        have ⟨_, hu_lt, _⟩ := Finset.mem_filter.mp hu_U
        have heq_sub : (h - a * u₀) - (h - a * u) = a * (u - u₀) := by
          have h1 : a * u₀ ≤ a * u := Nat.mul_le_mul_left a hle0
          rw [Nat.mul_sub_left_distrib]
          omega
        have hd_mul : d ∣ a * (u - u₀) := by
          rw [← heq_sub]
          exact Nat.dvd_sub hd_u₀ hd_u
        have hd_diff : d ∣ u - u₀ := hcop_da.dvd_of_dvd_mul_left hd_mul
        have hbound : a * (u - u₀) ≤ 4 * X := by
          rw [← heq_sub]
          exact le_trans (Nat.sub_le _ _) hu₀_le
        exact ⟨hle0, hd_diff, hbound⟩
      have hinj : Set.InjOn (fun u => (u - u₀) / d) (F : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have ⟨hle1, hd1, _⟩ := hdiv_diff u₁ (Finset.mem_coe.mp hu₁)
        have ⟨hle2, hd2, _⟩ := hdiv_diff u₂ (Finset.mem_coe.mp hu₂)
        dsimp only at heq
        have hsub_eq : u₁ - u₀ = u₂ - u₀ := by
          calc u₁ - u₀ = d * ((u₁ - u₀) / d) := (Nat.mul_div_cancel' hd1).symm
            _ = d * ((u₂ - u₀) / d) := by rw [heq]
            _ = u₂ - u₀ := Nat.mul_div_cancel' hd2
        omega
      have hmap : F.image (fun u => (u - u₀) / d) ⊆ Finset.range (⌊4 * (X : ℝ) / ((a : ℝ) * (d : ℝ))⌋₊ + 1) := by
        intro k hk
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
        have ⟨_, hd_diff, hbound⟩ := hdiv_diff u hu
        rw [Finset.mem_range, Nat.lt_succ_iff]
        apply Nat.le_floor
        have had_pos : (0 : ℝ) < (a : ℝ) * (d : ℝ) := by
          have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
          have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
          positivity
        rw [le_div_iff₀ had_pos]
        have hmul_nat : (u - u₀) / d * (a * d) ≤ 4 * X := by
          calc (u - u₀) / d * (a * d) = a * (d * ((u - u₀) / d)) := by ring
            _ = a * (u - u₀) := by rw [Nat.mul_div_cancel' hd_diff]
            _ ≤ 4 * X := hbound
        exact_mod_cast hmul_nat
      have hcard_nat : F.card ≤ ⌊4 * (X : ℝ) / ((a : ℝ) * (d : ℝ))⌋₊ + 1 := by
        calc F.card = (F.image (fun u => (u - u₀) / d)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (⌊4 * (X : ℝ) / ((a : ℝ) * (d : ℝ))⌋₊ + 1)).card := Finset.card_le_card hmap
          _ = ⌊4 * (X : ℝ) / ((a : ℝ) * (d : ℝ))⌋₊ + 1 := Finset.card_range _
      calc (F.card : ℝ)
          ≤ (⌊4 * (X : ℝ) / ((a : ℝ) * (d : ℝ))⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_nat
        _ ≤ 4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) + 1 := by
            linarith [Nat.floor_le (show (0 : ℝ) ≤ 4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) by positivity)]
  have hd_le_ratio : ∀ d ∈ D, (d : ℝ) ≤ 4 * (X : ℝ) / Y := by
    intro d hd
    have hd_pow : (d : ℝ) ^ 4 ≤ (4 * (X : ℝ)) ^ 3 := by
      exact_mod_cast (Finset.mem_filter.mp hd).2
    rw [le_div_iff₀ hY]
    have hpow4 : ((d : ℝ) * Y) ^ 4 ≤ (4 * (X : ℝ)) ^ 4 := by
      calc ((d : ℝ) * Y) ^ 4 = (d : ℝ) ^ 4 * Y ^ 4 := by ring
        _ ≤ (4 * (X : ℝ)) ^ 3 * (4 * (X : ℝ)) :=
            mul_le_mul hd_pow hY4 (by positivity) (by positivity)
        _ = (4 * (X : ℝ)) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (X : ℝ)) := by
    have h4X : Real.exp 1 ≤ 4 * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * (X : ℝ)) := Real.log_le_log (Real.exp_pos 1) h4X
  have hsum_tau3 : ∑ d ∈ D, (tau3 d : ℝ) / (d : ℝ) ≤ 8 * (Real.log (4 * (X : ℝ))) ^ 3 := by
    calc ∑ d ∈ D, (tau3 d : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 (4 * X), (tau3 d : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3 := sum_tau3_div_le (by omega)
      _ = (1 + Real.log (4 * (X : ℝ))) ^ 3 := by push_cast; rfl
      _ ≤ (2 * Real.log (4 * (X : ℝ))) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 8 * (Real.log (4 * (X : ℝ))) ^ 3 := by ring
  calc ∑ u ∈ U, ((h - a * u).divisors.card : ℝ) ^ 2
      ≤ 4 * ∑ u ∈ U, ∑ d ∈ D.filter (fun d => d ∣ h - a * u), (tau3 d : ℝ) := hstep1
    _ = 4 * ∑ d ∈ D, (tau3 d : ℝ) * ((U.filter (fun u => d ∣ h - a * u)).card : ℝ) := by rw [hswap]
    _ ≤ 4 * ∑ d ∈ D, (tau3 d : ℝ) * (4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) + 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hfiber_card d hd) (Nat.cast_nonneg _)
    _ ≤ 4 * ∑ d ∈ D, (8 * (X : ℝ) / Y) * ((tau3 d : ℝ) / (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by norm_num)
        have hd_posR : (0 : ℝ) < (d : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have h1 : 4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) ≤ (4 * (X : ℝ) / Y) / (d : ℝ) := by
          rw [div_div]
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hY hd_posR)
            (mul_le_mul_of_nonneg_right ha_ge hd_posR.le)
        have h2 : (1 : ℝ) ≤ (4 * (X : ℝ) / Y) / (d : ℝ) :=
          (one_le_div hd_posR).mpr (hd_le_ratio d hd)
        have h3 : 4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) + 1 ≤ (8 * (X : ℝ) / Y) / (d : ℝ) := by
          have : (4 * (X : ℝ) / Y) / (d : ℝ) + (4 * (X : ℝ) / Y) / (d : ℝ) =
              (8 * (X : ℝ) / Y) / (d : ℝ) := by ring
          linarith
        calc (tau3 d : ℝ) * (4 * (X : ℝ) / ((a : ℝ) * (d : ℝ)) + 1)
            ≤ (tau3 d : ℝ) * ((8 * (X : ℝ) / Y) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
          _ = (8 * (X : ℝ) / Y) * ((tau3 d : ℝ) / (d : ℝ)) := by ring
    _ = 4 * ((8 * (X : ℝ) / Y) * ∑ d ∈ D, (tau3 d : ℝ) / (d : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 4 * ((8 * (X : ℝ) / Y) * (8 * (Real.log (4 * (X : ℝ))) ^ 3)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_tau3 (by positivity)) (by norm_num)
    _ = 256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 := by ring

/-- Shared-prime bilinear bound (`rev1` Lemma 3.2):
the contribution of non-coprime pairs `(a, b)` with `a, b ∈ A ∩ [Y, 4Y]` in `S_Y(1)` is bounded by
`8192 * X * Y * (log(4X))^3 * sup_coeff^4 * exp(-lam₁)`. -/
theorem shared_prime_bilinear_bound {P_all A : Finset ℕ} {h X : ℕ} {Y lam₁ sup_coeff : ℝ}
    {η α β : ℕ → ℂ}
    (hX : 1 ≤ X) (hY : 0 < Y) (hY4 : Y ^ 4 ≤ 4 * (X : ℝ)) (hsup : 0 ≤ sup_coeff)
    (hP : ∀ p ∈ P_all, p.Prime ∧ Real.exp lam₁ < (p : ℝ))
    (hA : ∀ a ∈ A, 0 < a ∧ Nat.Coprime a h ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_all)
    (hη : ∀ a, ‖η a‖ ≤ 1)
    (hα : ∀ m, ‖α m‖ ≤ sup_coeff) (hβ : ∀ n, ‖β n‖ ≤ sup_coeff) :
    let A_Y := A.filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    let B_coeff : ℕ → ℕ → ℂ := fun a u =>
      ∑ m ∈ (h - a * u).divisors, α m * β ((h - a * u) / m)
    ‖∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
        η ab.1 * η ab.2 *
          ∑ u ∈ (Finset.Icc 1 h).filter (fun u =>
              ab.1 * u < h ∧ h - ab.1 * u ≤ 4 * X ∧ ab.2 * u < h ∧ h - ab.2 * u ≤ 4 * X),
            B_coeff ab.1 u * starRingEnd ℂ (B_coeff ab.2 u)‖
      ≤ 8192 * (X : ℝ) * Y * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 * Real.exp (-lam₁) := by
  intro A_Y B_coeff
  let S := (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)
  have hB_le : ∀ a u : ℕ, ‖B_coeff a u‖ ≤ sup_coeff ^ 2 * ((h - a * u).divisors.card : ℝ) := by
    intro a u
    calc ‖B_coeff a u‖
        ≤ ∑ m ∈ (h - a * u).divisors, ‖α m * β ((h - a * u) / m)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ (h - a * u).divisors, sup_coeff ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, sq]
          exact mul_le_mul (hα m) (hβ _) (norm_nonneg _) hsup
      _ = sup_coeff ^ 2 * ((h - a * u).divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpair_le : ∀ ab ∈ S,
      ‖η ab.1 * η ab.2 *
        ∑ u ∈ (Finset.Icc 1 h).filter (fun u =>
            ab.1 * u < h ∧ h - ab.1 * u ≤ 4 * X ∧ ab.2 * u < h ∧ h - ab.2 * u ≤ 4 * X),
          B_coeff ab.1 u * starRingEnd ℂ (B_coeff ab.2 u)‖
      ≤ 256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 := by
    intro ⟨a, b⟩ hab
    simp only [S, A_Y, Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨⟨haA, haY, _⟩, ⟨hbA, hbY, _⟩⟩, _⟩
    have ⟨ha_pos, ha_cop, _⟩ := hA a haA
    have ⟨hb_pos, hb_cop, _⟩ := hA b hbA
    let U_ab := (Finset.Icc 1 h).filter (fun u =>
      a * u < h ∧ h - a * u ≤ 4 * X ∧ b * u < h ∧ h - b * u ≤ 4 * X)
    let U_a := (Finset.Icc 1 h).filter (fun u => a * u < h ∧ h - a * u ≤ 4 * X)
    let U_b := (Finset.Icc 1 h).filter (fun u => b * u < h ∧ h - b * u ≤ 4 * X)
    have hsub_a : U_ab ⊆ U_a := fun u hu => by
      simp only [U_ab, U_a, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
    have hsub_b : U_ab ⊆ U_b := fun u hu => by
      simp only [U_ab, U_b, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.2.2.1, hu.2.2.2.2⟩
    have hη_le : ‖η a * η b‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖η a‖ * ‖η b‖ ≤ 1 * 1 := mul_le_mul (hη a) (hη b) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hsum_u : ‖∑ u ∈ U_ab, B_coeff a u * starRingEnd ℂ (B_coeff b u)‖ ≤
        256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 := by
      have hterm : ∀ u ∈ U_ab,
          ‖B_coeff a u * starRingEnd ℂ (B_coeff b u)‖ ≤
            (1 / 2 : ℝ) * sup_coeff ^ 4 *
              (((h - a * u).divisors.card : ℝ) ^ 2 + ((h - b * u).divisors.card : ℝ) ^ 2) := by
        intro u _
        rw [norm_mul, RCLike.norm_conj]
        have h1 := hB_le a u
        have h2 := hB_le b u
        have ham : ((h - a * u).divisors.card : ℝ) * ((h - b * u).divisors.card : ℝ) ≤
            (1 / 2 : ℝ) * (((h - a * u).divisors.card : ℝ) ^ 2 + ((h - b * u).divisors.card : ℝ) ^ 2) := by
          nlinarith [sq_nonneg (((h - a * u).divisors.card : ℝ) - ((h - b * u).divisors.card : ℝ))]
        calc ‖B_coeff a u‖ * ‖B_coeff b u‖
            ≤ (sup_coeff ^ 2 * ((h - a * u).divisors.card : ℝ)) *
                (sup_coeff ^ 2 * ((h - b * u).divisors.card : ℝ)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = sup_coeff ^ 4 * (((h - a * u).divisors.card : ℝ) * ((h - b * u).divisors.card : ℝ)) := by ring
          _ ≤ sup_coeff ^ 4 * ((1 / 2 : ℝ) * (((h - a * u).divisors.card : ℝ) ^ 2 +
                ((h - b * u).divisors.card : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left ham (by positivity)
          _ = (1 / 2 : ℝ) * sup_coeff ^ 4 *
                (((h - a * u).divisors.card : ℝ) ^ 2 + ((h - b * u).divisors.card : ℝ) ^ 2) := by ring
      have hUa := sum_tau_sq_ap_le hX hY hY4 ha_pos haY ha_cop
      have hUb := sum_tau_sq_ap_le hX hY hY4 hb_pos hbY hb_cop
      calc ‖∑ u ∈ U_ab, B_coeff a u * starRingEnd ℂ (B_coeff b u)‖
          ≤ ∑ u ∈ U_ab, ‖B_coeff a u * starRingEnd ℂ (B_coeff b u)‖ := norm_sum_le _ _
        _ ≤ ∑ u ∈ U_ab, (1 / 2 : ℝ) * sup_coeff ^ 4 *
              (((h - a * u).divisors.card : ℝ) ^ 2 + ((h - b * u).divisors.card : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) * sup_coeff ^ 4 *
              ((∑ u ∈ U_ab, ((h - a * u).divisors.card : ℝ) ^ 2) +
                (∑ u ∈ U_ab, ((h - b * u).divisors.card : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (1 / 2 : ℝ) * sup_coeff ^ 4 *
              ((∑ u ∈ U_a, ((h - a * u).divisors.card : ℝ) ^ 2) +
                (∑ u ∈ U_b, ((h - b * u).divisors.card : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · exact Finset.sum_le_sum_of_subset_of_nonneg hsub_a (fun _ _ _ => sq_nonneg _)
            · exact Finset.sum_le_sum_of_subset_of_nonneg hsub_b (fun _ _ _ => sq_nonneg _)
        _ ≤ (1 / 2 : ℝ) * sup_coeff ^ 4 *
              (256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 +
                256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3) :=
            mul_le_mul_of_nonneg_left (add_le_add hUa hUb) (by positivity)
        _ = 256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 := by ring
    rw [norm_mul]
    calc ‖η a * η b‖ * ‖∑ u ∈ U_ab, B_coeff a u * starRingEnd ℂ (B_coeff b u)‖
        ≤ 1 * (256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4) :=
          mul_le_mul hη_le hsum_u (norm_nonneg _) zero_le_one
      _ = 256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 := one_mul _
  have hpairs : (S.card : ℝ) ≤ 32 * Y ^ 2 * Real.exp (-lam₁) :=
    (shared_prime_pairs_card_le hY hP (fun a ha => ⟨(hA a ha).1, (hA a ha).2.2⟩)).2
  have hlog_nonneg : 0 ≤ Real.log (4 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith
  calc ‖∑ ab ∈ S, η ab.1 * η ab.2 *
          ∑ u ∈ (Finset.Icc 1 h).filter (fun u =>
              ab.1 * u < h ∧ h - ab.1 * u ≤ 4 * X ∧ ab.2 * u < h ∧ h - ab.2 * u ≤ 4 * X),
            B_coeff ab.1 u * starRingEnd ℂ (B_coeff ab.2 u)‖
      ≤ ∑ ab ∈ S, ‖η ab.1 * η ab.2 *
          ∑ u ∈ (Finset.Icc 1 h).filter (fun u =>
              ab.1 * u < h ∧ h - ab.1 * u ≤ 4 * X ∧ ab.2 * u < h ∧ h - ab.2 * u ≤ 4 * X),
            B_coeff ab.1 u * starRingEnd ℂ (B_coeff ab.2 u)‖ := norm_sum_le _ _
    _ ≤ ∑ _ab ∈ S, (256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4) :=
        Finset.sum_le_sum hpair_le
    _ = (S.card : ℝ) * (256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (32 * Y ^ 2 * Real.exp (-lam₁)) *
          (256 * ((X : ℝ) / Y) * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4) :=
        mul_le_mul_of_nonneg_right hpairs (by positivity)
    _ = 8192 * (X : ℝ) * Y * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 * Real.exp (-lam₁) := by
        field_simp [hY.ne']
        ring

/-- Specialization of `shared_prime_bilinear_bound` to `WindowConfig.activeProducts` with shift `h = N`. -/
theorem shared_prime_bilinear_bound_windows {k : ℕ} (hk : 0 < k) (cfg : WindowConfig k)
    {N X : ℕ} {Y sup_coeff : ℝ} {η α β : ℕ → ℂ}
    (hsep : cfg.WindowsSeparated N)
    (hX : 1 ≤ X) (hY : 0 < Y) (hY4 : Y ^ 4 ≤ 4 * (X : ℝ)) (hsup : 0 ≤ sup_coeff)
    (hη : ∀ a, ‖η a‖ ≤ 1)
    (hα : ∀ m, ‖α m‖ ≤ sup_coeff) (hβ : ∀ n, ‖β n‖ ≤ sup_coeff) :
    let A_Y := (cfg.activeProducts N).filter (fun a : ℕ => Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    let B_coeff : ℕ → ℕ → ℂ := fun a u =>
      ∑ m ∈ (N - a * u).divisors, α m * β ((N - a * u) / m)
    let lam₁ := cfg.lam N ⟨0, hk⟩
    ‖∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
        η ab.1 * η ab.2 *
          ∑ u ∈ (Finset.Icc 1 N).filter (fun u =>
              ab.1 * u < N ∧ N - ab.1 * u ≤ 4 * X ∧ ab.2 * u < N ∧ N - ab.2 * u ≤ 4 * X),
            B_coeff ab.1 u * starRingEnd ℂ (B_coeff ab.2 u)‖
      ≤ 8192 * (X : ℝ) * Y * (Real.log (4 * (X : ℝ))) ^ 3 * sup_coeff ^ 4 * Real.exp (-lam₁) := by
  refine shared_prime_bilinear_bound (P_all := Finset.univ.biUnion (fun i : Fin k => cfg.primeWindow N i))
    hX hY hY4 hsup ?_ ?_ hη hα hβ
  · intro p hp
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    have hmem := (WindowConfig.mem_primeWindow_iff cfg N i).mp hpi
    refine ⟨hmem.1, ?_⟩
    have hlam : cfg.lam N ⟨0, hk⟩ ≤ cfg.lam N i := by
      rcases eq_or_lt_of_le (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le i.1) with heq | hlt
      · rw [heq]
      · have h1 := hsep.2 ⟨0, hk⟩ i hlt
        have hpos := hsep.1 ⟨0, hk⟩
        have hc := cfg.hc ⟨0, hk⟩
        nlinarith
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr hlam) hmem.2.1
  · intro a ha
    have hcop := WindowConfig.activeProduct_coprime_N ha
    obtain ⟨r, hr, rfl⟩ := (WindowConfig.mem_activeProducts_iff cfg N).mp ha
    refine ⟨Finset.prod_pos fun i _ => ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1.pos,
      hcop, fun p hp hdvd => ?_⟩
    obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff r).mp hdvd
    have hp_eq : p = r i :=
      (Nat.prime_dvd_prime_iff_eq hp ((WindowConfig.mem_primeWindow_iff cfg N i).mp (hr i)).1).mp hpi
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp_eq ▸ hr i⟩

end SharedPrimeBound

/-! ## Section 3: Major & Minor Arc Kernel Split (`rev1` §3.5) -/

section MajorMinorArcs

/-- Distance to the nearest integer `‖x‖ = |x - round x|` on `ℝ / ℤ`.
Definitionally identical to `circDist` in `GoldbachE9.MinorArc.Lifetimes`. -/
noncomputable def torusDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma torusDist_nonneg (x : ℝ) : 0 ≤ torusDist x := abs_nonneg _

lemma torusDist_le_abs_sub_int (x : ℝ) (m : ℤ) : torusDist x ≤ |x - (m : ℝ)| :=
  round_le x m

lemma torusDist_le_iff (x δ : ℝ) : torusDist x ≤ δ ↔ ∃ m : ℤ, |x - (m : ℝ)| ≤ δ :=
  ⟨fun h => ⟨round x, h⟩, fun ⟨m, hm⟩ => le_trans (torusDist_le_abs_sub_int x m) hm⟩

lemma torusDist_add_int (x : ℝ) (m : ℤ) : torusDist (x + (m : ℝ)) = torusDist x := by
  unfold torusDist
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma torusDist_sub_int (x : ℝ) (m : ℤ) : torusDist (x - (m : ℝ)) = torusDist x := by
  simpa [sub_eq_add_neg] using torusDist_add_int x (-m)

lemma torusDist_neg (x : ℝ) : torusDist (-x) = torusDist x := by
  apply le_antisymm
  · calc torusDist (-x)
        ≤ |-x - ((-round x : ℤ) : ℝ)| := torusDist_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = |x - (round x : ℝ)| := abs_neg _
  · calc torusDist x
        ≤ |x - ((-round (-x) : ℤ) : ℝ)| := torusDist_le_abs_sub_int x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = |-x - (round (-x) : ℝ)| := abs_neg _

lemma torusDist_add_le (x y : ℝ) : torusDist (x + y) ≤ torusDist x + torusDist y := by
  calc torusDist (x + y)
      ≤ |(x + y) - (((round x + round y : ℤ) : ℝ))| :=
        torusDist_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma torusDist_sub_le (x y : ℝ) : torusDist (x - y) ≤ torusDist x + torusDist y := by
  rw [sub_eq_add_neg]
  simpa [torusDist_neg] using torusDist_add_le x (-y)

/-- Individual major arc around `j / q` inside `[0, 1)` of radius `2 L^{A₀} / Y`. -/
noncomputable def majorArc (L_val A₀ Y : ℝ) (q j : ℕ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) 1 | torusDist (θ - (j : ℝ) / (q : ℝ)) ≤ 2 * L_val ^ A₀ / Y}

/-- Union of all major arcs `𝔐` inside `[0, 1)` (`rev1` §3.5). -/
noncomputable def majorArcs (L_val A₀ Y : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊L_val ^ A₀⌋₊,
    ⋃ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
      majorArc L_val A₀ Y q j

lemma majorArcs_subset_Ico (L_val A₀ Y : ℝ) : majorArcs L_val A₀ Y ⊆ Set.Ico (0 : ℝ) 1 := by
  intro θ hθ
  simp only [majorArcs, majorArc, Set.mem_iUnion, Set.mem_ofPred_eq] at hθ
  obtain ⟨_, _, _, _, hIco, _⟩ := hθ
  exact hIco

/-- Equivalence between `torusDist`-based and explicit 3-interval major arc membership on `[0, 1)`. -/
lemma mem_majorArc_iff_abs {L_val A₀ Y : ℝ} {q j : ℕ} {θ : ℝ}
    (hq : 1 ≤ q) (hj : j < q) (hδ : 2 * L_val ^ A₀ / Y < 1 / 2) :
    θ ∈ majorArc L_val A₀ Y q j ↔
      θ ∈ Set.Ico (0 : ℝ) 1 ∧
        (|θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L_val ^ A₀ / Y ∨
         |θ - 1 - (j : ℝ) / (q : ℝ)| ≤ 2 * L_val ^ A₀ / Y ∨
         |θ + 1 - (j : ℝ) / (q : ℝ)| ≤ 2 * L_val ^ A₀ / Y) := by
  set c := (j : ℝ) / (q : ℝ)
  set δ := 2 * L_val ^ A₀ / Y
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg j) hq_pos.le
  have hc1 : c < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hj)
  constructor
  · rintro ⟨hIco, htd⟩
    refine ⟨hIco, ?_⟩
    obtain ⟨m, hm⟩ := (torusDist_le_iff _ _).mp htd
    have hdiff_lo : -1 < θ - c := by linarith [hIco.1, hc1]
    have hdiff_hi : θ - c < 1 := by linarith [hIco.2, hc0]
    have hm_abs := abs_le.mp hm
    have hm_lo : (-3 : ℝ) / 2 < (m : ℝ) := by linarith
    have hm_hi : (m : ℝ) < 3 / 2 := by linarith
    have hm_ge : (-1 : ℤ) ≤ m := by
      by_contra hlt
      have : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      linarith
    have hm_le : m ≤ 1 := by
      by_contra hgt
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      linarith
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; right
      simpa [show θ + 1 - c = θ - c - ((-1 : ℤ) : ℝ) by push_cast; ring] using hm
    · left
      simpa using hm
    · right; left
      simpa [show θ - 1 - c = θ - c - ((1 : ℤ) : ℝ) by push_cast; ring] using hm
  · rintro ⟨hIco, h | h | h⟩
    · exact ⟨hIco, (torusDist_le_iff _ _).mpr ⟨0, by simpa using h⟩⟩
    · exact ⟨hIco, (torusDist_le_iff _ _).mpr ⟨1, by
        have hsub : θ - (j : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) = θ - 1 - c := by
          dsimp only [c]; push_cast; ring
        rw [hsub]
        exact h⟩⟩
    · exact ⟨hIco, (torusDist_le_iff _ _).mpr ⟨-1, by
        have hsub : θ - (j : ℝ) / (q : ℝ) - ((-1 : ℤ) : ℝ) = θ + 1 - c := by
          dsimp only [c]; push_cast; ring
        rw [hsub]
        exact h⟩⟩

/-- Separation of distinct reduced fractions on `ℝ / ℤ`:
`torusDist (j₁ / q₁ - j₂ / q₂) ≥ 1 / (q₁ * q₂)`. -/
theorem torusDist_rat_sub_ge {q₁ j₁ q₂ j₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hj₁ : j₁ < q₁) (hcop₁ : Nat.Coprime j₁ q₁)
    (hq₂ : 1 ≤ q₂) (hj₂ : j₂ < q₂) (hcop₂ : Nat.Coprime j₂ q₂)
    (hne : (q₁, j₁) ≠ (q₂, j₂)) :
    1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ torusDist ((j₁ : ℝ) / (q₁ : ℝ) - (j₂ : ℝ) / (q₂ : ℝ)) := by
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂
  have hrat_ne : (j₁ : ℝ) / (q₁ : ℝ) ≠ (j₂ : ℝ) / (q₂ : ℝ) := by
    intro heq
    rw [div_eq_div_iff hq₁_pos.ne' hq₂_pos.ne'] at heq
    have hnat : j₁ * q₂ = j₂ * q₁ := by exact_mod_cast heq
    have hq1_dvd : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨j₂, by linarith⟩
    have hq2_dvd : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨j₁, by linarith⟩
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq1_dvd hq2_dvd
    subst hq_eq
    have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hq₁ hnat
    exact hne (by rw [hj_eq])
  have hc1_lo : 0 ≤ (j₁ : ℝ) / (q₁ : ℝ) := div_nonneg (Nat.cast_nonneg _) hq₁_pos.le
  have hc1_hi : (j₁ : ℝ) / (q₁ : ℝ) < 1 := (div_lt_one hq₁_pos).mpr (by exact_mod_cast hj₁)
  have hc2_lo : 0 ≤ (j₂ : ℝ) / (q₂ : ℝ) := div_nonneg (Nat.cast_nonneg _) hq₂_pos.le
  have hc2_hi : (j₂ : ℝ) / (q₂ : ℝ) < 1 := (div_lt_one hq₂_pos).mpr (by exact_mod_cast hj₂)
  set x := (j₁ : ℝ) / (q₁ : ℝ) - (j₂ : ℝ) / (q₂ : ℝ)
  set m := round x
  let N : ℤ := (j₁ : ℤ) * (q₂ : ℤ) - (j₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ)
  have hxm : x - (m : ℝ) = (N : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    dsimp only [x, N]
    push_cast
    field_simp [hq₁_pos.ne', hq₂_pos.ne']
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hxm0 : x - (m : ℝ) = 0 := by rw [hxm, hN0]; simp
    have hxm_eq : x = (m : ℝ) := sub_eq_zero.mp hxm0
    have hx_lo : (-1 : ℝ) < (m : ℝ) := by linarith [hc1_lo, hc2_hi]
    have hx_hi : (m : ℝ) < 1 := by linarith [hc1_hi, hc2_lo]
    have hm0 : m = 0 := by
      have hm_ge : (0 : ℤ) ≤ m := by
        by_contra hlt
        have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        linarith
      have hm_le : m ≤ 0 := by
        by_contra hgt
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        linarith
      omega
    rw [hm0, Int.cast_zero] at hxm_eq
    exact hrat_ne (sub_eq_zero.mp hxm_eq)
  have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast this
  unfold torusDist
  change 1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |x - (m : ℝ)|
  rw [hxm, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
  exact div_le_div_of_nonneg_right hN_abs (mul_pos hq₁_pos hq₂_pos).le

/-- Pairwise disjointness of the major arcs when `4 L^{3 A₀} < Y` (`rev1` §3.5). -/
theorem majorArcs_disjoint {L_val A₀ Y : ℝ}
    (hL : 1 ≤ L_val) (hY : 0 < Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    {q₁ j₁ q₂ j₂ : ℕ}
    (hq₁ : q₁ ∈ Finset.Icc 1 ⌊L_val ^ A₀⌋₊)
    (hj₁ : j₁ ∈ (Finset.range q₁).filter (fun j => Nat.Coprime j q₁))
    (hq₂ : q₂ ∈ Finset.Icc 1 ⌊L_val ^ A₀⌋₊)
    (hj₂ : j₂ ∈ (Finset.range q₂).filter (fun j => Nat.Coprime j q₂))
    (hne : (q₁, j₁) ≠ (q₂, j₂)) :
    Disjoint (majorArc L_val A₀ Y q₁ j₁) (majorArc L_val A₀ Y q₂ j₂) := by
  rw [Set.disjoint_left]
  intro θ hθ₁ hθ₂
  have ⟨hq₁_1, hq₁_hi⟩ := Finset.mem_Icc.mp hq₁
  have ⟨hq₂_1, hq₂_hi⟩ := Finset.mem_Icc.mp hq₂
  have ⟨hj₁_lt, hcop₁⟩ := Finset.mem_filter.mp hj₁
  have ⟨hj₂_lt, hcop₂⟩ := Finset.mem_filter.mp hj₂
  rw [Finset.mem_range] at hj₁_lt hj₂_lt
  have hdist_ge := torusDist_rat_sub_ge hq₁_1 hj₁_lt hcop₁ hq₂_1 hj₂_lt hcop₂ hne
  have hdist_le : torusDist ((j₁ : ℝ) / (q₁ : ℝ) - (j₂ : ℝ) / (q₂ : ℝ)) ≤
      4 * L_val ^ A₀ / Y := by
    have heq : (j₁ : ℝ) / (q₁ : ℝ) - (j₂ : ℝ) / (q₂ : ℝ) =
        (θ - (j₂ : ℝ) / (q₂ : ℝ)) - (θ - (j₁ : ℝ) / (q₁ : ℝ)) := by ring
    rw [heq]
    calc torusDist ((θ - (j₂ : ℝ) / (q₂ : ℝ)) - (θ - (j₁ : ℝ) / (q₁ : ℝ)))
        ≤ torusDist (θ - (j₂ : ℝ) / (q₂ : ℝ)) + torusDist (θ - (j₁ : ℝ) / (q₁ : ℝ)) :=
          torusDist_sub_le _ _
      _ ≤ 2 * L_val ^ A₀ / Y + 2 * L_val ^ A₀ / Y := add_le_add hθ₂.2 hθ₁.2
      _ = 4 * L_val ^ A₀ / Y := by ring
  have hLA_pos : 0 < L_val ^ A₀ := Real.rpow_pos_of_pos (by linarith) A₀
  have hq₁_le : (q₁ : ℝ) ≤ L_val ^ A₀ :=
    le_trans (by exact_mod_cast hq₁_hi) (Nat.floor_le hLA_pos.le)
  have hq₂_le : (q₂ : ℝ) ≤ L_val ^ A₀ :=
    le_trans (by exact_mod_cast hq₂_hi) (Nat.floor_le hLA_pos.le)
  have hq_prod : (q₁ : ℝ) * (q₂ : ℝ) ≤ (L_val ^ A₀) ^ 2 := by
    rw [sq]
    exact mul_le_mul hq₁_le hq₂_le (Nat.cast_nonneg _) hLA_pos.le
  have hpow3 : L_val ^ (3 * A₀) = (L_val ^ A₀) ^ 3 := by
    rw [mul_comm (3 : ℝ) A₀, Real.rpow_mul (by linarith)]
    norm_cast
  have hstrict : 4 * L_val ^ A₀ / Y < 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have hq_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) :=
      mul_pos (by exact_mod_cast hq₁_1) (by exact_mod_cast hq₂_1)
    rw [div_lt_div_iff₀ hY hq_pos, one_mul]
    calc 4 * L_val ^ A₀ * ((q₁ : ℝ) * (q₂ : ℝ))
        ≤ 4 * L_val ^ A₀ * (L_val ^ A₀) ^ 2 :=
          mul_le_mul_of_nonneg_left hq_prod (by positivity)
      _ = 4 * (L_val ^ A₀) ^ 3 := by ring
      _ = 4 * L_val ^ (3 * A₀) := by rw [← hpow3]
      _ < Y := hsep
  linarith

lemma measurableSet_majorArc (L_val A₀ Y : ℝ) (q j : ℕ) :
    MeasurableSet (majorArc L_val A₀ Y q j) := by
  have heq : majorArc L_val A₀ Y q j =
      Set.Ico (0 : ℝ) 1 ∩ ⋃ m : ℤ, {θ : ℝ | |θ - (j : ℝ) / (q : ℝ) - (m : ℝ)| ≤ 2 * L_val ^ A₀ / Y} := by
    ext θ
    simp only [majorArc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, torusDist_le_iff]
  rw [heq]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun m => ?_)
  exact isClosed_le (continuous_abs.comp ((continuous_id.sub continuous_const).sub continuous_const))
    continuous_const |>.measurableSet

lemma measurableSet_majorArcs (L_val A₀ Y : ℝ) : MeasurableSet (majorArcs L_val A₀ Y) := by
  unfold majorArcs
  exact Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun j _ => measurableSet_majorArc L_val A₀ Y q j

private lemma volume_torusDist_sub_le {c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hδ_half : δ < 1 / 2) :
    volume {θ ∈ Set.Ico (0 : ℝ) 1 | torusDist (θ - c) ≤ δ} ≤ ENNReal.ofReal (2 * δ) := by
  let S := {θ ∈ Set.Ico (0 : ℝ) 1 | torusDist (θ - c) ≤ δ}
  have h3 : ∀ θ ∈ S, |θ - c| ≤ δ ∨ |θ - 1 - c| ≤ δ ∨ |θ + 1 - c| ≤ δ := by
    intro θ ⟨hIco, htd⟩
    obtain ⟨m, hm⟩ := (torusDist_le_iff _ _).mp htd
    have hm_abs := abs_le.mp hm
    have hm_lo : (-3 : ℝ) / 2 < (m : ℝ) := by linarith [hIco.1, hc1, hδ_half]
    have hm_hi : (m : ℝ) < 3 / 2 := by linarith [hIco.2, hc0, hδ_half]
    have hm_ge : (-1 : ℤ) ≤ m := by
      by_contra hlt
      have : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      linarith
    have hm_le : m ≤ 1 := by
      by_contra hgt
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      linarith
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; right; simpa [show θ + 1 - c = θ - c - ((-1 : ℤ) : ℝ) by push_cast; ring] using hm
    · left; simpa using hm
    · right; left; simpa [show θ - 1 - c = θ - c - ((1 : ℤ) : ℝ) by push_cast; ring] using hm
  by_cases h1 : c < δ
  · have hsub : S ⊆ Set.Icc 0 (c + δ) ∪ Set.Icc (c + 1 - δ) 1 := by
      intro θ hθ
      have hIco := hθ.1
      rcases h3 θ hθ with h0 | hp | hm
      · left
        have := abs_le.mp h0
        exact ⟨hIco.1, by linarith⟩
      · right
        have := abs_le.mp hp
        exact ⟨by linarith, hIco.2.le⟩
      · exfalso
        have := abs_le.mp hm
        linarith [hIco.1, h1, hδ_half]
    calc volume S
        ≤ volume (Set.Icc 0 (c + δ) ∪ Set.Icc (c + 1 - δ) 1) := measure_mono hsub
      _ ≤ volume (Set.Icc 0 (c + δ)) + volume (Set.Icc (c + 1 - δ) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (c + δ - 0) + ENNReal.ofReal (1 - (c + 1 - δ)) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ = ENNReal.ofReal ((c + δ - 0) + (1 - (c + 1 - δ))) :=
          (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal (2 * δ) := by congr 1; ring
  · by_cases h2 : c ≤ 1 - δ
    · have hsub : S ⊆ ({0} : Set ℝ) ∪ Set.Icc (c - δ) (c + δ) := by
        intro θ hθ
        have hIco := hθ.1
        rcases h3 θ hθ with h0 | hp | hm
        · right
          have := abs_le.mp h0
          exact ⟨by linarith, by linarith⟩
        · exfalso
          have := abs_le.mp hp
          linarith [hIco.2, h1]
        · left
          have := abs_le.mp hm
          have hθ0 : θ = 0 := by linarith [hIco.1, h2]
          exact Set.mem_singleton_iff.mpr hθ0
      calc volume S
          ≤ volume (({0} : Set ℝ) ∪ Set.Icc (c - δ) (c + δ)) := measure_mono hsub
        _ ≤ volume ({0} : Set ℝ) + volume (Set.Icc (c - δ) (c + δ)) := measure_union_le _ _
        _ = 0 + ENNReal.ofReal (c + δ - (c - δ)) := by
            rw [Real.volume_singleton, Real.volume_Icc]
        _ = ENNReal.ofReal (2 * δ) := by rw [zero_add]; congr 1; ring
    · have hsub : S ⊆ Set.Icc (c - δ) 1 ∪ Set.Icc 0 (c + δ - 1) := by
        intro θ hθ
        have hIco := hθ.1
        rcases h3 θ hθ with h0 | hp | hm
        · left
          have := abs_le.mp h0
          exact ⟨by linarith, hIco.2.le⟩
        · exfalso
          have := abs_le.mp hp
          linarith [hIco.2, h2, hδ_half]
        · right
          have := abs_le.mp hm
          exact ⟨hIco.1, by linarith⟩
      calc volume S
          ≤ volume (Set.Icc (c - δ) 1 ∪ Set.Icc 0 (c + δ - 1)) := measure_mono hsub
        _ ≤ volume (Set.Icc (c - δ) 1) + volume (Set.Icc 0 (c + δ - 1)) := measure_union_le _ _
        _ = ENNReal.ofReal (1 - (c - δ)) + ENNReal.ofReal (c + δ - 1 - 0) := by
            rw [Real.volume_Icc, Real.volume_Icc]
        _ = ENNReal.ofReal ((1 - (c - δ)) + (c + δ - 1 - 0)) :=
            (ENNReal.ofReal_add (by linarith) (by linarith)).symm
        _ = ENNReal.ofReal (2 * δ) := by congr 1; ring

/-- Measure bound on the major arcs: `volume (majorArcs L_val A₀ Y) ≤ 4 L^{3 A₀} / Y`. -/
theorem volume_majorArcs_le {L_val A₀ Y : ℝ}
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 0 < Y) (hsep : 4 * L_val ^ (3 * A₀) < Y) :
    volume (majorArcs L_val A₀ Y) ≤ ENNReal.ofReal (4 * L_val ^ (3 * A₀) / Y) := by
  have hLA_ge1 : 1 ≤ L_val ^ A₀ := Real.one_le_rpow hL hA₀
  have hLA_pos : 0 < L_val ^ A₀ := by linarith
  have hpow3 : L_val ^ (3 * A₀) = (L_val ^ A₀) ^ 3 := by
    rw [mul_comm (3 : ℝ) A₀, Real.rpow_mul (by linarith)]
    norm_cast
  have hδ_half : 2 * L_val ^ A₀ / Y < 1 / 2 := by
    rw [div_lt_div_iff₀ hY (by norm_num : (0 : ℝ) < 2)]
    have hsq : L_val ^ A₀ ≤ (L_val ^ A₀) ^ 2 := by nlinarith
    have hcube : (L_val ^ A₀) ^ 2 ≤ (L_val ^ A₀) ^ 3 := by nlinarith
    linarith [hpow3, hsep]
  set Q := ⌊L_val ^ A₀⌋₊
  have hsum_q : ∀ n : ℕ, ∑ q ∈ Finset.Icc 1 n, q ≤ n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      nlinarith
  calc volume (majorArcs L_val A₀ Y)
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          volume (⋃ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q), majorArc L_val A₀ Y q j) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
          volume (majorArc L_val A₀ Y q j) :=
        Finset.sum_le_sum fun q _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ _j ∈ (Finset.range q).filter (fun j => Nat.Coprime j q),
          ENNReal.ofReal (2 * (2 * L_val ^ A₀ / Y)) := by
        refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hj_lt : j < q := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        exact volume_torusDist_sub_le (div_nonneg (Nat.cast_nonneg _) hq_pos.le)
          ((div_lt_one hq_pos).mpr (by exact_mod_cast hj_lt)) hδ_half
    _ = ((∑ q ∈ Finset.Icc 1 Q, ((Finset.range q).filter (fun j => Nat.Coprime j q)).card : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (4 * L_val ^ A₀ / Y) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        congr 1
        · norm_cast
        · congr 1; ring
    _ ≤ ((Q ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * L_val ^ A₀ / Y) := by
        gcongr
        calc ∑ q ∈ Finset.Icc 1 Q, ((Finset.range q).filter (fun j => Nat.Coprime j q)).card
            ≤ ∑ q ∈ Finset.Icc 1 Q, q := by
              refine Finset.sum_le_sum fun q _ => ?_
              calc ((Finset.range q).filter (fun j => Nat.Coprime j q)).card
                  ≤ (Finset.range q).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = q := Finset.card_range q
          _ ≤ Q ^ 2 := hsum_q Q
    _ = ENNReal.ofReal (((Q : ℝ) ^ 2) * (4 * L_val ^ A₀ / Y)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast; rfl
    _ ≤ ENNReal.ofReal (4 * L_val ^ (3 * A₀) / Y) := by
        apply ENNReal.ofReal_le_ofReal
        have hQ_le : (Q : ℝ) ≤ L_val ^ A₀ := Nat.floor_le hLA_pos.le
        have hQ2 : (Q : ℝ) ^ 2 ≤ (L_val ^ A₀) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        calc (Q : ℝ) ^ 2 * (4 * L_val ^ A₀ / Y)
            ≤ (L_val ^ A₀) ^ 2 * (4 * L_val ^ A₀ / Y) :=
              mul_le_mul_of_nonneg_right hQ2 (by positivity)
          _ = 4 * (L_val ^ A₀) ^ 3 / Y := by ring
          _ = 4 * L_val ^ (3 * A₀) / Y := by rw [← hpow3]

/-- Major-arc kernel `H_maj(t_tilde; a, b)` (`rev1` §3.5). -/
noncomputable def H_maj (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) : ℂ :=
  (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) *
    ∫ θ in majorArcs L_val A₀ Y,
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)))

/-- Minor-arc kernel `H_min(t_tilde; a, b)` (`rev1` §3.5). -/
noncomputable def H_min (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) : ℂ :=
  (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) *
    ∫ θ in (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y),
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)))

private lemma norm_exp_two_pi_I_mul_int (θ : ℝ) (k : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖ = 1 := by
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ) =
      (((2 * Real.pi * θ * (k : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma integrableOn_exp_Ico (k : ℤ) :
    IntegrableOn (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)))
      (Set.Ico (0 : ℝ) 1) volume := by
  have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) := by
    fun_prop
  exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma integral_Ico_exp_int (k : ℤ) :
    ∫ θ in Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  have hIco_eq : ∫ θ in Set.Ico (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) =
      ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [hIco_eq]
  split_ifs with hk
  · subst hk
    simp
  · let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := h1.cexp
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ)) * c / c) θ := h2.div_const c
      have heq1 : Complex.exp (c * (θ : ℂ)) * c / c =
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        congr 1; dsimp only [c]; ring
      rwa [heq1] at h3
    have hint : IntervalIntegrable
        (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) volume 0 1 := by
      have hcont : Continuous (fun θ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) := by
        fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      have : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1, div_eq_mul_inv]

/-- Exact orthogonality split: `H_maj + H_min = ψ₁(t_tilde / Y) * δ_{t_tilde = b - a}`. -/
theorem H_maj_add_H_min_general (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) :
    H_maj L_val A₀ Y ψ₁ t_tilde a b + H_min L_val A₀ Y ψ₁ t_tilde a b =
      (ψ₁ ((t_tilde : ℝ) / Y) : ℂ) * (if t_tilde = b - a then (1 : ℂ) else 0) := by
  unfold H_maj H_min
  rw [← mul_add]
  congr 1
  set M := majorArcs L_val A₀ Y
  set k : ℤ := t_tilde - b + a
  have hcast : ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) = (k : ℂ) := by
    dsimp only [k]; push_cast; ring
  simp_rw [hcast]
  have hsub : M ⊆ Set.Ico (0 : ℝ) 1 := majorArcs_subset_Ico L_val A₀ Y
  have hM_meas : MeasurableSet M := measurableSet_majorArcs L_val A₀ Y
  have hdiff_meas : MeasurableSet (Set.Ico (0 : ℝ) 1 \ M) := measurableSet_Ico.diff hM_meas
  have hint := integrableOn_exp_Ico k
  rw [← MeasureTheory.setIntegral_union disjoint_sdiff_self_right hdiff_meas
      (hint.mono_set hsub) (hint.mono_set Set.sdiff_subset),
      Set.union_sdiff_cancel hsub, integral_Ico_exp_int k]
  have hiff : k = 0 ↔ t_tilde = b - a := by dsimp only [k]; omega
  simp [hiff]

/-- Exact Kronecker delta identity on the active range `a, b ∈ [Y, 4Y]` (`rev1` §3.5):
`H_maj t_tilde a b + H_min t_tilde a b = if t_tilde = b - a then 1 else 0`. -/
theorem H_maj_add_H_min {L_val A₀ Y : ℝ} {ψ₁ : ℝ → ℝ} {t_tilde a b : ℤ}
    (hY : 0 < Y) (hψ_one : ∀ x ∈ Set.Icc (-4 : ℝ) 4, ψ₁ x = 1)
    (ha_lo : Y ≤ (a : ℝ)) (ha_hi : (a : ℝ) ≤ 4 * Y)
    (hb_lo : Y ≤ (b : ℝ)) (hb_hi : (b : ℝ) ≤ 4 * Y) :
    H_maj L_val A₀ Y ψ₁ t_tilde a b + H_min L_val A₀ Y ψ₁ t_tilde a b =
      if t_tilde = b - a then (1 : ℂ) else 0 := by
  rw [H_maj_add_H_min_general]
  split_ifs with h
  · have ht_lo : -4 * Y ≤ (t_tilde : ℝ) := by
      have : (t_tilde : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast h
      linarith
    have ht_hi : (t_tilde : ℝ) ≤ 4 * Y := by
      have : (t_tilde : ℝ) = (b : ℝ) - (a : ℝ) := by exact_mod_cast h
      linarith
    have hmem : (t_tilde : ℝ) / Y ∈ Set.Icc (-4 : ℝ) 4 := by
      rw [Set.mem_Icc, le_div_iff₀ hY, div_le_iff₀ hY]
      exact ⟨ht_lo, ht_hi⟩
    rw [hψ_one _ hmem]
    simp
  · simp

/-- Major-arc kernel `L^∞` bound (`rev1` §3.5):
`‖H_maj t_tilde a b‖ ≤ 4 L^{3 A₀} / Y`. -/
theorem H_maj_norm_le {L_val A₀ Y : ℝ} {ψ₁ : ℝ → ℝ} (t_tilde a b : ℤ)
    (hL : 1 ≤ L_val) (hA₀ : 0 ≤ A₀) (hY : 0 < Y) (hsep : 4 * L_val ^ (3 * A₀) < Y)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) :
    ‖H_maj L_val A₀ Y ψ₁ t_tilde a b‖ ≤ 4 * L_val ^ (3 * A₀) / Y := by
  unfold H_maj
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bdd _).1]
  have hvol : volume (majorArcs L_val A₀ Y) ≤ ENNReal.ofReal (4 * L_val ^ (3 * A₀) / Y) :=
    volume_majorArcs_le hL hA₀ hY hsep
  have hlt_top : volume (majorArcs L_val A₀ Y) < ∞ :=
    lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
  set k : ℤ := t_tilde - b + a
  have hcast : ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) = (k : ℂ) := by dsimp only [k]; push_cast; ring
  simp_rw [hcast]
  have hint_le : ‖∫ θ in majorArcs L_val A₀ Y,
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖ ≤
      1 * volume.real (majorArcs L_val A₀ Y) :=
    norm_setIntegral_le_of_norm_le_const hlt_top (fun θ _ => by rw [norm_exp_two_pi_I_mul_int])
  have hvol_real : volume.real (majorArcs L_val A₀ Y) ≤ 4 * L_val ^ (3 * A₀) / Y := by
    rw [Measure.real_def]
    have hnonneg : 0 ≤ 4 * L_val ^ (3 * A₀) / Y := by positivity
    calc (volume (majorArcs L_val A₀ Y)).toReal
        ≤ (ENNReal.ofReal (4 * L_val ^ (3 * A₀) / Y)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
      _ = 4 * L_val ^ (3 * A₀) / Y := ENNReal.toReal_ofReal hnonneg
  calc ψ₁ ((t_tilde : ℝ) / Y) * ‖∫ θ in majorArcs L_val A₀ Y,
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖
      ≤ 1 * (4 * L_val ^ (3 * A₀) / Y) :=
        mul_le_mul (hψ_bdd _).2 (by linarith [hint_le, hvol_real]) (norm_nonneg _) zero_le_one
    _ = 4 * L_val ^ (3 * A₀) / Y := one_mul _

/-- Sharp direct minor-arc kernel bound `‖H_min t_tilde a b‖ ≤ 1`. -/
theorem H_min_norm_le_one {L_val A₀ Y : ℝ} {ψ₁ : ℝ → ℝ} (t_tilde a b : ℤ)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) :
    ‖H_min L_val A₀ Y ψ₁ t_tilde a b‖ ≤ 1 := by
  unfold H_min
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_bdd _).1]
  have hvol : volume (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y) ≤ 1 := by
    calc volume (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y)
        ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono Set.sdiff_subset
      _ = 1 := by rw [Real.volume_Ico]; simp
  have hlt_top : volume (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y) < ∞ :=
    lt_of_le_of_lt hvol ENNReal.one_lt_top
  set k : ℤ := t_tilde - b + a
  have hcast : ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) = (k : ℂ) := by dsimp only [k]; push_cast; ring
  simp_rw [hcast]
  have hint_le : ‖∫ θ in (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y),
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖ ≤
      1 * volume.real (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y) :=
    norm_setIntegral_le_of_norm_le_const hlt_top (fun θ _ => by rw [norm_exp_two_pi_I_mul_int])
  have hvol_real : volume.real (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y) ≤ 1 := by
    rw [Measure.real_def]
    calc (volume (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y)).toReal
        ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hvol
      _ = 1 := by simp
  calc ψ₁ ((t_tilde : ℝ) / Y) * ‖∫ θ in (Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))‖
      ≤ 1 * 1 := mul_le_mul (hψ_bdd _).2 (by linarith [hint_le, hvol_real]) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Minor-arc kernel `L^∞` bound (`rev1` §3.5):
`‖H_min t_tilde a b‖ ≤ 1 + 4 L^{3 A₀} / Y`. -/
theorem H_min_norm_le {L_val A₀ Y : ℝ} {ψ₁ : ℝ → ℝ} (t_tilde a b : ℤ)
    (hL : 0 ≤ L_val) (hY : 0 < Y)
    (hψ_bdd : ∀ x, 0 ≤ ψ₁ x ∧ ψ₁ x ≤ 1) :
    ‖H_min L_val A₀ Y ψ₁ t_tilde a b‖ ≤ 1 + 4 * L_val ^ (3 * A₀) / Y := by
  have hnonneg : 0 ≤ 4 * L_val ^ (3 * A₀) / Y := by positivity
  linarith [H_min_norm_le_one (L_val := L_val) (A₀ := A₀) (Y := Y) t_tilde a b hψ_bdd]

private lemma majorArcs_reflect_iff {L_val A₀ Y θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - θ ∈ majorArcs L_val A₀ Y ↔ θ ∈ majorArcs L_val A₀ Y := by
  have hdir : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → x ∈ majorArcs L_val A₀ Y →
      1 - x ∈ majorArcs L_val A₀ Y := by
    intro x hx hxM
    simp only [majorArcs, majorArc, Set.mem_iUnion, Set.mem_ofPred_eq] at hxM ⊢
    obtain ⟨q, hq, j, hj, _, htd⟩ := hxM
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have ⟨hj_lt, hcop⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj_lt
    have h1x : 1 - x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨q, hq, 0, hj, h1x, ?_⟩
      simp only [Nat.cast_zero, zero_div, sub_zero] at htd ⊢
      calc torusDist (1 - x)
          = torusDist (-x + ((1 : ℤ) : ℝ)) := by push_cast; ring_nf
        _ = torusDist (-x) := torusDist_add_int (-x) 1
        _ = torusDist x := torusDist_neg x
        _ ≤ 2 * L_val ^ A₀ / Y := htd
    · refine ⟨q, hq, q - j, ?_, h1x, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (Nat.gcd (q - j) q).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp1 : p ∣ q - j := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hp2 : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hpj : p ∣ j := by
          have := Nat.dvd_sub hp2 hp1
          rwa [Nat.sub_sub_self (le_of_lt hj_lt)] at this
        have hpgcd : p ∣ Nat.gcd j q := Nat.dvd_gcd hpj hp2
        rw [hcop.gcd_eq_one] at hpgcd
        exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)
      · have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
        have hcast : ((q - j : ℕ) : ℝ) / (q : ℝ) = 1 - (j : ℝ) / (q : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hj_lt)]
          field_simp [hq_pos.ne']
        rw [hcast]
        have heq : 1 - x - (1 - (j : ℝ) / (q : ℝ)) = -(x - (j : ℝ) / (q : ℝ)) := by ring
        rw [heq, torusDist_neg]
        exact htd
  refine ⟨fun h => ?_, hdir hθ⟩
  have h1θ : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  simpa [sub_sub_cancel] using hdir h1θ h

private lemma integral_exp_reflect_eq {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ico (0 : ℝ) 1)
    (hS_symm : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 1 - θ ∈ S ↔ θ ∈ S) (k : ℤ) :
    ∫ θ in S, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((-k : ℤ) : ℂ)) =
      ∫ θ in S, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
  let S' := S ∩ Set.Ioo (0 : ℝ) 1
  have hS'_meas : MeasurableSet S' := hS_meas.inter measurableSet_Ioo
  have hae : S =ᵐ[volume] S' := by
    have hdiff_sub : S \ S' ⊆ ({0} : Set ℝ) := by
      intro x hx
      have hxIco := hS_sub hx.1
      have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := fun h => hx.2 ⟨hx.1, h⟩
      have hx0 : x = 0 := by
        by_contra hne
        exact hnot ⟨lt_of_le_of_ne hxIco.1 (Ne.symm hne), hxIco.2⟩
      exact Set.mem_singleton_iff.mpr hx0
    have hmeas0 : volume (S \ S') = 0 :=
      measure_mono_null hdiff_sub Real.volume_singleton
    have hmeas0' : volume (S' \ S) = 0 := by
      have : S' \ S = ∅ := Set.sdiff_eq_empty.mpr Set.inter_subset_left
      rw [this, measure_empty]
    exact MeasureTheory.ae_eq_set.mpr ⟨hmeas0, hmeas0'⟩
  have hS'_symm : ∀ θ : ℝ, 1 - θ ∈ S' ↔ θ ∈ S' := by
    intro θ
    constructor
    · rintro ⟨h1, h2⟩
      have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h2.2], by linarith [h2.1]⟩
      exact ⟨(hS_symm θ hθ_Ioo).mp h1, hθ_Ioo⟩
    · rintro ⟨h1, h2⟩
      have h1θ_Ioo : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h2.2], by linarith [h2.1]⟩
      exact ⟨(hS_symm θ h2).mpr h1, h1θ_Ioo⟩
  rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_congr_set hae]
  let f : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))
  let g : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((-k : ℤ) : ℂ))
  have hf_sub : ∀ θ : ℝ, f (1 - θ) = g θ := by
    intro θ
    dsimp only [f, g]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((1 - θ : ℝ) : ℂ) * (k : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (θ : ℂ) * ((-k : ℤ) : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hind : ∀ θ : ℝ, S'.indicator g θ = S'.indicator f (1 + (-θ)) := by
    intro θ
    rw [← sub_eq_add_neg]
    by_cases hθ : θ ∈ S'
    · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem ((hS'_symm θ).mpr hθ), hf_sub]
    · rw [Set.indicator_of_notMem hθ,
          Set.indicator_of_notMem (fun h => hθ ((hS'_symm θ).mp h))]
  change ∫ θ in S', g θ = ∫ θ in S', f θ
  rw [← MeasureTheory.integral_indicator hS'_meas, ← MeasureTheory.integral_indicator hS'_meas]
  calc ∫ θ, S'.indicator g θ
      = ∫ θ, S'.indicator f (1 + (-θ)) := by
        congr 1; ext θ; exact hind θ
    _ = ∫ θ, S'.indicator f (1 + θ) :=
        MeasureTheory.integral_neg_eq_self (fun θ => S'.indicator f (1 + θ)) volume
    _ = ∫ θ, S'.indicator f θ :=
        MeasureTheory.integral_add_left_eq_self (S'.indicator f) 1

private lemma integral_exp_im_eq_zero {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ico (0 : ℝ) 1)
    (hS_symm : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 1 - θ ∈ S ↔ θ ∈ S) (k : ℤ) :
    (∫ θ in S, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))).im = 0 := by
  have hconj : starRingEnd ℂ (∫ θ in S, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) =
      ∫ θ in S, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ)) := by
    rw [← integral_conj]
    have hfun : ∀ θ : ℝ,
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (k : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((-k : ℤ) : ℂ)) := by
      intro θ
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
      ring
    simp_rw [hfun]
    exact integral_exp_reflect_eq hS_meas hS_sub hS_symm k
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Symmetry of the major-arc kernel: `H_maj(-t_tilde; a, b) = H_maj(t_tilde; b, a)` (`rev1` §3.5). -/
theorem H_maj_symm {L_val A₀ Y : ℝ} {ψ₁ : ℝ → ℝ} (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) (t_tilde a b : ℤ) :
    H_maj L_val A₀ Y ψ₁ (-t_tilde) a b = H_maj L_val A₀ Y ψ₁ t_tilde b a := by
  unfold H_maj
  have harg : ((-t_tilde : ℤ) : ℝ) / Y = -((t_tilde : ℝ) / Y) := by push_cast; ring
  rw [harg, hψ_even]
  congr 1
  set k : ℤ := t_tilde - a + b
  have h1 : (((-t_tilde : ℤ) : ℂ) - (b : ℂ) + (a : ℂ)) = ((-k : ℤ) : ℂ) := by
    dsimp only [k]; push_cast; ring
  have h2 : ((t_tilde : ℂ) - (a : ℂ) + (b : ℂ)) = (k : ℂ) := by
    dsimp only [k]; push_cast; ring
  simp_rw [h1, h2]
  exact integral_exp_reflect_eq (measurableSet_majorArcs L_val A₀ Y)
    (majorArcs_subset_Ico L_val A₀ Y) (fun _ hθ => majorArcs_reflect_iff hθ) k

/-- Symmetry of the minor-arc kernel: `H_min(-t_tilde; a, b) = H_min(t_tilde; b, a)` (`rev1` §3.5). -/
theorem H_min_symm {L_val A₀ Y : ℝ} {ψ₁ : ℝ → ℝ} (hψ_even : ∀ x, ψ₁ (-x) = ψ₁ x) (t_tilde a b : ℤ) :
    H_min L_val A₀ Y ψ₁ (-t_tilde) a b = H_min L_val A₀ Y ψ₁ t_tilde b a := by
  unfold H_min
  have harg : ((-t_tilde : ℤ) : ℝ) / Y = -((t_tilde : ℝ) / Y) := by push_cast; ring
  rw [harg, hψ_even]
  congr 1
  set k : ℤ := t_tilde - a + b
  have h1 : (((-t_tilde : ℤ) : ℂ) - (b : ℂ) + (a : ℂ)) = ((-k : ℤ) : ℂ) := by
    dsimp only [k]; push_cast; ring
  have h2 : ((t_tilde : ℂ) - (a : ℂ) + (b : ℂ)) = (k : ℂ) := by
    dsimp only [k]; push_cast; ring
  simp_rw [h1, h2]
  refine integral_exp_reflect_eq (measurableSet_Ico.diff (measurableSet_majorArcs L_val A₀ Y))
    Set.sdiff_subset (fun θ hθ => ?_) k
  have h1θ : 1 - θ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hθIco : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
  simp only [Set.mem_sdiff, h1θ, hθIco, true_and, majorArcs_reflect_iff hθ]

/-- The major-arc kernel is real-valued (`(H_maj t_tilde a b).im = 0`) (`rev1` §3.5). -/
theorem H_maj_im_eq_zero (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) :
    (H_maj L_val A₀ Y ψ₁ t_tilde a b).im = 0 := by
  unfold H_maj
  rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
  set k : ℤ := t_tilde - b + a
  have hcast : ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) = (k : ℂ) := by dsimp only [k]; push_cast; ring
  simp_rw [hcast]
  rw [integral_exp_im_eq_zero (measurableSet_majorArcs L_val A₀ Y) (majorArcs_subset_Ico L_val A₀ Y)
    (fun _ hθ => majorArcs_reflect_iff hθ) k, mul_zero]

/-- The minor-arc kernel is real-valued (`(H_min t_tilde a b).im = 0`) (`rev1` §3.5). -/
theorem H_min_im_eq_zero (L_val A₀ Y : ℝ) (ψ₁ : ℝ → ℝ) (t_tilde a b : ℤ) :
    (H_min L_val A₀ Y ψ₁ t_tilde a b).im = 0 := by
  unfold H_min
  rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
  set k : ℤ := t_tilde - b + a
  have hcast : ((t_tilde : ℂ) - (b : ℂ) + (a : ℂ)) = (k : ℂ) := by dsimp only [k]; push_cast; ring
  simp_rw [hcast]
  have him := integral_exp_im_eq_zero (S := Set.Ico (0 : ℝ) 1 \ majorArcs L_val A₀ Y)
    (measurableSet_Ico.diff (measurableSet_majorArcs L_val A₀ Y))
    Set.sdiff_subset (fun θ hθ => by
      have h1θ : 1 - θ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      have hθIco : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
      simp only [Set.mem_sdiff, h1θ, hθIco, true_and, majorArcs_reflect_iff hθ]) k
  rw [him, mul_zero]

/-- Support of `H_maj`: vanishes whenever `C_psi * Y < |t_tilde|`. -/
theorem H_maj_eq_zero_of_abs_gt {L_val A₀ Y C_psi : ℝ} {ψ₁ : ℝ → ℝ} {t_tilde a b : ℤ}
    (hY : 0 < Y) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0) (ht : C_psi * Y < |(t_tilde : ℝ)|) :
    H_maj L_val A₀ Y ψ₁ t_tilde a b = 0 := by
  unfold H_maj
  have hgt : C_psi < |(t_tilde : ℝ) / Y| := by
    rw [abs_div, abs_of_pos hY, lt_div_iff₀ hY]
    exact ht
  rw [hψ_supp _ hgt]
  simp

/-- Support of `H_min`: vanishes whenever `C_psi * Y < |t_tilde|`. -/
theorem H_min_eq_zero_of_abs_gt {L_val A₀ Y C_psi : ℝ} {ψ₁ : ℝ → ℝ} {t_tilde a b : ℤ}
    (hY : 0 < Y) (hψ_supp : ∀ x, C_psi < |x| → ψ₁ x = 0) (ht : C_psi * Y < |(t_tilde : ℝ)|) :
    H_min L_val A₀ Y ψ₁ t_tilde a b = 0 := by
  unfold H_min
  have hgt : C_psi < |(t_tilde : ℝ) / Y| := by
    rw [abs_div, abs_of_pos hY, lt_div_iff₀ hY]
    exact ht
  rw [hψ_supp _ hgt]
  simp

end MajorMinorArcs

/-! ## Section 4: Lemma 4.1 (`rev1` §4.1) — Coprimality and Physicality of Padded Vectors -/

section Lemma41

/-- `rev1` Lemma 4.1(1): from `(a, b) = (b, h) = (a, h) = 1` and
`b m n - a r s = h (b - a)`, deduce `(b, s) = 1` and `(a, n) = 1`. -/
theorem coprime_of_det_eq {a b m n r s h : ℕ}
    (hcop_ab : Nat.Coprime a b) (hcop_bh : Nat.Coprime b h) (hcop_ah : Nat.Coprime a h)
    (hdet : (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) =
      (h : ℤ) * ((b : ℤ) - (a : ℤ))) :
    Nat.Coprime b s ∧ Nat.Coprime a n := by
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd b s).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpb : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left b s)
    have hps : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right b s)
    have hpbZ : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
    have hpsZ : (p : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr hps
    have hhaZ : (p : ℤ) ∣ (h : ℤ) * (a : ℤ) := by
      have heq : (h : ℤ) * (a : ℤ) =
          (h : ℤ) * (b : ℤ) - (b : ℤ) * (m : ℤ) * (n : ℤ) + (a : ℤ) * (r : ℤ) * (s : ℤ) := by
        linarith
      rw [heq]
      refine dvd_add (dvd_sub (dvd_mul_of_dvd_right hpbZ _) ?_) (dvd_mul_of_dvd_right hpsZ _)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpbZ _) _
    have hha : p ∣ h * a := Int.natCast_dvd_natCast.mp (by exact_mod_cast hhaZ)
    rcases hp.dvd_mul.mp hha with hph | hpa
    · have hpgcd : p ∣ Nat.gcd b h := Nat.dvd_gcd hpb hph
      rw [hcop_bh.gcd_eq_one] at hpgcd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)
    · have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop_ab.gcd_eq_one] at hpgcd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)
  · rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd a n).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a n)
    have hpn : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a n)
    have hpaZ : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr hpa
    have hpnZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
    have hhbZ : (p : ℤ) ∣ (h : ℤ) * (b : ℤ) := by
      have heq : (h : ℤ) * (b : ℤ) =
          (h : ℤ) * (a : ℤ) + (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) := by
        linarith
      rw [heq]
      refine dvd_sub (dvd_add (dvd_mul_of_dvd_right hpaZ _) (dvd_mul_of_dvd_right hpnZ _)) ?_
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpaZ _) _
    have hhb : p ∣ h * b := Int.natCast_dvd_natCast.mp (by exact_mod_cast hhbZ)
    rcases hp.dvd_mul.mp hhb with hph | hpb
    · have hpgcd : p ∣ Nat.gcd a h := Nat.dvd_gcd hpa hph
      rw [hcop_ah.gcd_eq_one] at hpgcd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)
    · have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop_ab.gcd_eq_one] at hpgcd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)

/-- Auxiliary `t = 0` exclusion from `rev1` Lemma 4.1(2):
if `(a, b) = (b, s) = 1`, `b ≥ 2` is `z`-smooth, and `r` is `z`-rough, then `b m n - a r s ≠ 0`. -/
theorem det_ne_zero_of_coprime_bs {a b m n r s z : ℕ}
    (hcop_ab : Nat.Coprime a b) (hcop_bs : Nat.Coprime b s) (hb2 : 2 ≤ b)
    (hb_sm : isSmooth z b) (hr_rgh : isRough z r) :
    (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) ≠ 0 := by
  intro h0
  have heq : b * (m * n) = a * (r * s) := by
    have : (b : ℤ) * ((m : ℤ) * (n : ℤ)) = (a : ℤ) * ((r : ℤ) * (s : ℤ)) := by linarith
    exact_mod_cast this
  have hb_dvd_rs : b ∣ r * s := hcop_ab.symm.dvd_of_dvd_mul_left ⟨m * n, heq.symm⟩
  have hcop_br : Nat.Coprime b r := isSmooth_coprime_isRough hb_sm hr_rgh
  have hb_dvd_s : b ∣ s := hcop_br.dvd_of_dvd_mul_left hb_dvd_rs
  have hb_gcd : b ∣ Nat.gcd b s := Nat.dvd_gcd (dvd_refl b) hb_dvd_s
  rw [hcop_bs.gcd_eq_one] at hb_gcd
  have := Nat.eq_one_of_dvd_one hb_gcd
  omega

/-- `rev1` Lemma 4.1(3): the padded vectors `v = (b d m, s)` and `v' = (a d r, n)`
are both physical with respect to `h`, and `det2 v v' = d * t`. -/
theorem padded_vectors_physical {a b d m n r s h z : ℕ} {t t_tilde : ℤ}
    (_hcop_ab : Nat.Coprime a b) (hcop_bs : Nat.Coprime b s) (hcop_an : Nat.Coprime a n)
    (hcop_d : Nat.Coprime d (a * b * n * s))
    (hm : isRough z m) (hr : isRough z r)
    (hcop_h : Nat.Coprime (b * d * m * s * a * r * n) h)
    (ht_def : t = (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ))
    (ht_eq : t = (h : ℤ) * t_tilde)
    (ht_pos : 0 < |t_tilde|) (ht_le : |t_tilde| ≤ (z : ℤ))
    (hv_ge : 2 ≤ b * d * m) (hv'_ge : 2 ≤ a * d * r) :
    let v : Vec2 := ((b : ℤ) * (d : ℤ) * (m : ℤ), (s : ℤ))
    let v' : Vec2 := ((a : ℤ) * (d : ℤ) * (r : ℤ), (n : ℤ))
    IsPhysical h v ∧ IsPhysical h v' ∧ det2 v v' = (d : ℤ) * t := by
  intro v v'
  have ht_abs_pos : 0 < t_tilde.natAbs := Int.natAbs_pos.mpr (abs_pos.mp ht_pos)
  have ht_abs_le : t_tilde.natAbs ≤ z := by
    have : (t_tilde.natAbs : ℤ) ≤ (z : ℤ) := by rwa [Int.natCast_natAbs]
    exact_mod_cast this
  have hcop_v1h : Nat.Coprime (b * d * m) h :=
    Nat.Coprime.coprime_dvd_left ⟨s * a * r * n, by ring⟩ hcop_h
  have hcop_v2h : Nat.Coprime s h :=
    Nat.Coprime.coprime_dvd_left ⟨b * d * m * a * r * n, by ring⟩ hcop_h
  have hcop_v1'h : Nat.Coprime (a * d * r) h :=
    Nat.Coprime.coprime_dvd_left ⟨b * m * s * n, by ring⟩ hcop_h
  have hcop_v2'h : Nat.Coprime n h :=
    Nat.Coprime.coprime_dvd_left ⟨b * d * m * s * a * r, by ring⟩ hcop_h
  have hcop_mh : Nat.Coprime m h :=
    Nat.Coprime.coprime_dvd_left ⟨b * d * s * a * r * n, by ring⟩ hcop_h
  have hcop_rh : Nat.Coprime r h :=
    Nat.Coprime.coprime_dvd_left ⟨b * d * m * s * a * n, by ring⟩ hcop_h
  have hcop_ds : Nat.Coprime d s :=
    Nat.Coprime.coprime_dvd_right ⟨a * b * n, by ring⟩ hcop_d
  have hcop_dn : Nat.Coprime d n :=
    Nat.Coprime.coprime_dvd_right ⟨a * b * s, by ring⟩ hcop_d
  have hprim_v : IsPrimitive v := by
    unfold IsPrimitive v
    dsimp only
    rw [show (b : ℤ) * (d : ℤ) * (m : ℤ) = ((b * d * m : ℕ) : ℤ) by push_cast; rfl,
        Int.gcd_natCast_natCast]
    by_contra hne
    let p := (Nat.gcd (b * d * m) s).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_bdm : p ∣ b * d * m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_s : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    rcases hp.dvd_mul.mp hp_bdm with hp_bd | hp_m
    · rcases hp.dvd_mul.mp hp_bd with hp_b | hp_d
      · have := Nat.dvd_gcd hp_b hp_s
        rw [hcop_bs.gcd_eq_one] at this
        exact hp.ne_one (Nat.eq_one_of_dvd_one this)
      · have := Nat.dvd_gcd hp_d hp_s
        rw [hcop_ds.gcd_eq_one] at this
        exact hp.ne_one (Nat.eq_one_of_dvd_one this)
    · have hp_gt_z : z < p := hm.2 p hp hp_m
      have hp_t : (p : ℤ) ∣ t := by
        rw [ht_def]
        have h1 : (p : ℤ) ∣ (b : ℤ) * (m : ℤ) * (n : ℤ) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_m) _) _
        have h2 : (p : ℤ) ∣ (a : ℤ) * (r : ℤ) * (s : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_s) _
        exact dvd_sub h1 h2
      rw [ht_eq] at hp_t
      have hp_ht : p ∣ h * t_tilde.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hp_t
        simpa [Int.natAbs_mul] using this
      rcases hp.dvd_mul.mp hp_ht with hp_h | hp_tt
      · have := Nat.dvd_gcd hp_m hp_h
        rw [hcop_mh.gcd_eq_one] at this
        exact hp.ne_one (Nat.eq_one_of_dvd_one this)
      · have hp_le_z : p ≤ z := le_trans (Nat.le_of_dvd ht_abs_pos hp_tt) ht_abs_le
        omega
  have hprim_v' : IsPrimitive v' := by
    unfold IsPrimitive v'
    dsimp only
    rw [show (a : ℤ) * (d : ℤ) * (r : ℤ) = ((a * d * r : ℕ) : ℤ) by push_cast; rfl,
        Int.gcd_natCast_natCast]
    by_contra hne
    let p := (Nat.gcd (a * d * r) n).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_adr : p ∣ a * d * r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_n : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    rcases hp.dvd_mul.mp hp_adr with hp_ad | hp_r
    · rcases hp.dvd_mul.mp hp_ad with hp_a | hp_d
      · have := Nat.dvd_gcd hp_a hp_n
        rw [hcop_an.gcd_eq_one] at this
        exact hp.ne_one (Nat.eq_one_of_dvd_one this)
      · have := Nat.dvd_gcd hp_d hp_n
        rw [hcop_dn.gcd_eq_one] at this
        exact hp.ne_one (Nat.eq_one_of_dvd_one this)
    · have hp_gt_z : z < p := hr.2 p hp hp_r
      have hp_t : (p : ℤ) ∣ t := by
        rw [ht_def]
        have h1 : (p : ℤ) ∣ (b : ℤ) * (m : ℤ) * (n : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_n) _
        have h2 : (p : ℤ) ∣ (a : ℤ) * (r : ℤ) * (s : ℤ) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_r) _) _
        exact dvd_sub h1 h2
      rw [ht_eq] at hp_t
      have hp_ht : p ∣ h * t_tilde.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hp_t
        simpa [Int.natAbs_mul] using this
      rcases hp.dvd_mul.mp hp_ht with hp_h | hp_tt
      · have := Nat.dvd_gcd hp_r hp_h
        rw [hcop_rh.gcd_eq_one] at this
        exact hp.ne_one (Nat.eq_one_of_dvd_one this)
      · have hp_le_z : p ≤ z := le_trans (Nat.le_of_dvd ht_abs_pos hp_tt) ht_abs_le
        omega
  refine ⟨⟨hprim_v, ?_, ?_, ?_⟩, ⟨hprim_v', ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [v]
    rw [show (b : ℤ) * (d : ℤ) * (m : ℤ) = ((b * d * m : ℕ) : ℤ) by push_cast; rfl,
        Int.gcd_natCast_natCast]
    exact hcop_v1h.gcd_eq_one
  · dsimp only [v]
    rw [Int.gcd_natCast_natCast]
    exact hcop_v2h.gcd_eq_one
  · dsimp only [v]
    exact_mod_cast hv_ge
  · dsimp only [v']
    rw [show (a : ℤ) * (d : ℤ) * (r : ℤ) = ((a * d * r : ℕ) : ℤ) by push_cast; rfl,
        Int.gcd_natCast_natCast]
    exact hcop_v1'h.gcd_eq_one
  · dsimp only [v']
    rw [Int.gcd_natCast_natCast]
    exact hcop_v2'h.gcd_eq_one
  · dsimp only [v']
    exact_mod_cast hv'_ge
  · unfold det2 v v'
    dsimp only
    rw [ht_def]
    ring

end Lemma41

/-! ## Section 5: Fine-Box Covering and Interior Containment (`final-paper.md` §5.3) -/

section FineBoxCovering

/-- Geometric fine-box covering (`final-paper.md` §5.3):
for `0 < η ≤ 1/10` and `1 ≤ U < W`, `(U, W]` is covered by
`K = ⌈log(W / U) / log(1 + η / 10)⌉₊` pairwise disjoint half-open intervals
`(M_j, M_j * (1 + η / 10)]` with `M_j = U * (1 + η / 10)^j`. -/
theorem fine_box_cover_card {η U W : ℝ}
    (hη_pos : 0 < η) (_hη_le : η ≤ 1 / 10) (hU : 1 ≤ U) (hUW : U < W) :
    let K := ⌈Real.log (W / U) / Real.log (1 + η / 10)⌉₊
    let M : ℕ → ℝ := fun j => U * (1 + η / 10) ^ j
    (Set.Ioc U W ⊆ ⋃ j ∈ Finset.range K, Set.Ioc (M j) (M j * (1 + η / 10))) ∧
    (∀ j₁ j₂ : ℕ, j₁ ≠ j₂ →
      Disjoint (Set.Ioc (M j₁) (M j₁ * (1 + η / 10)))
               (Set.Ioc (M j₂) (M j₂ * (1 + η / 10)))) ∧
    (Finset.range K).card ≤ ⌈Real.log (W / U) / Real.log (1 + η / 10)⌉₊ := by
  intro K M
  set ρ : ℝ := 1 + η / 10
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ_gt1
  have hU_pos : 0 < U := by linarith
  have hW_le : W ≤ U * ρ ^ K := by
    have hceil : Real.log (W / U) / Real.log ρ ≤ (K : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log (W / U) ≤ Real.log (ρ ^ K) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlogρ_pos).mp hceil
    have hdiv_le : W / U ≤ ρ ^ K := by
      have := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos (by linarith) hU_pos), Real.exp_log (pow_pos hρ_pos K)] at this
    linarith [(div_le_iff₀ hU_pos).mp hdiv_le]
  have hunion : ∀ n : ℕ, ⋃ j ∈ Finset.range n, Set.Ioc (M j) (M j * ρ) = Set.Ioc U (U * ρ ^ n) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        pow_zero, mul_one, Set.Ioc_self]
    | succ k ih =>
      have hsplit : (⋃ j ∈ Finset.range (k + 1), Set.Ioc (M j) (M j * ρ)) =
          (⋃ j ∈ Finset.range k, Set.Ioc (M j) (M j * ρ)) ∪ Set.Ioc (M k) (M k * ρ) := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨j, hj, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · left; exact ⟨j, hlt, hx⟩
          · right; exact hx
        · rintro (⟨j, hj, hx⟩ | hx)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
          · exact ⟨k, Nat.lt_succ_self k, hx⟩
      rw [hsplit, ih]
      have hMk : M k = U * ρ ^ k := rfl
      have hMkρ : M k * ρ = U * ρ ^ (k + 1) := by dsimp only [M]; rw [pow_succ]; ring
      rw [hMk, hMkρ]
      have h1 : U ≤ U * ρ ^ k := by
        calc U = U * 1 := (mul_one U).symm
          _ ≤ U * ρ ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hρ_gt1.le) hU_pos.le
      have h2 : U * ρ ^ k ≤ U * ρ ^ (k + 1) := by
        rw [pow_succ]
        have hpos : 0 ≤ U * ρ ^ k := mul_nonneg hU_pos.le (pow_nonneg hρ_pos.le k)
        calc U * ρ ^ k = (U * ρ ^ k) * 1 := (mul_one _).symm
          _ ≤ (U * ρ ^ k) * ρ := mul_le_mul_of_nonneg_left hρ_gt1.le hpos
          _ = U * (ρ ^ k * ρ) := by ring
      exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
  refine ⟨?_, ?_, by rw [Finset.card_range]⟩
  · rw [hunion K]
    exact Set.Ioc_subset_Ioc_right hW_le
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : ρ ^ (j₁ + 1) ≤ ρ ^ j₂ := pow_le_pow_right₀ hρ_gt1.le (Nat.succ_le_of_lt hlt)
      have hle : M j₁ * ρ ≤ M j₂ := by
        dsimp only [M]
        calc U * ρ ^ j₁ * ρ = U * ρ ^ (j₁ + 1) := by rw [pow_succ]; ring
          _ ≤ U * ρ ^ j₂ := mul_le_mul_of_nonneg_left hpow hU_pos.le
      linarith [hx₁.2, hx₂.1]
    · have hpow : ρ ^ (j₂ + 1) ≤ ρ ^ j₁ := pow_le_pow_right₀ hρ_gt1.le (Nat.succ_le_of_lt hgt)
      have hle : M j₂ * ρ ≤ M j₁ := by
        dsimp only [M]
        calc U * ρ ^ j₂ * ρ = U * ρ ^ (j₂ + 1) := by rw [pow_succ]; ring
          _ ≤ U * ρ ^ j₁ := mul_le_mul_of_nonneg_left hpow hU_pos.le
      linarith [hx₂.2, hx₁.1]

/-- Fine-box interior containment (`final-paper.md` §5.3):
any fine box `(M, M'] × (N₀, N₀']` (ratio `1 + η / 10`) intersecting
`{(d, r) | (η/2) N ≤ d * r ≤ (1 - η/2) N}` lies strictly inside
`{(d, r) | (η/4) N < N - d * r < (1 - η/4) N}`. -/
theorem fine_box_interior_bounds {η N M N₀ : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10) (hN : 0 < N) (hM : 0 < M) (hN₀ : 0 < N₀)
    (hinter : ∃ d₀ ∈ Set.Ioc M (M * (1 + η / 10)),
      ∃ r₀ ∈ Set.Ioc N₀ (N₀ * (1 + η / 10)),
        (η / 2) * N ≤ d₀ * r₀ ∧ d₀ * r₀ ≤ (1 - η / 2) * N) :
    ∀ d ∈ Set.Ioc M (M * (1 + η / 10)),
      ∀ r ∈ Set.Ioc N₀ (N₀ * (1 + η / 10)),
        (η / 4) * N < N - d * r ∧ N - d * r < (1 - η / 4) * N := by
  obtain ⟨d₀, hd₀, r₀, hr₀, hlo₀, hhi₀⟩ := hinter
  intro d hd r hr
  have hρ_pos : 0 < 1 + η / 10 := by linarith
  have hd_pos : 0 < d := lt_trans hM hd.1
  have hr_pos : 0 < r := lt_trans hN₀ hr.1
  have hd₀_pos : 0 < d₀ := lt_trans hM hd₀.1
  have hr₀_pos : 0 < r₀ := lt_trans hN₀ hr₀.1
  have hupper : d * r < (1 - η / 4) * N := by
    have hd_lt : d < d₀ * (1 + η / 10) :=
      lt_of_le_of_lt hd.2 (mul_lt_mul_of_pos_right hd₀.1 hρ_pos)
    have hr_lt : r < r₀ * (1 + η / 10) :=
      lt_of_le_of_lt hr.2 (mul_lt_mul_of_pos_right hr₀.1 hρ_pos)
    have hprod_lt : d * r < (d₀ * r₀) * (1 + η / 10) ^ 2 := by
      calc d * r < (d₀ * (1 + η / 10)) * (r₀ * (1 + η / 10)) :=
            mul_lt_mul'' hd_lt hr_lt hd_pos.le hr_pos.le
        _ = (d₀ * r₀) * (1 + η / 10) ^ 2 := by ring
    have hbox : (1 - η / 2) * (1 + η / 10) ^ 2 < 1 - η / 4 :=
      fine_box_interior_containment hη_pos
    calc d * r < (d₀ * r₀) * (1 + η / 10) ^ 2 := hprod_lt
      _ ≤ ((1 - η / 2) * N) * (1 + η / 10) ^ 2 :=
          mul_le_mul_of_nonneg_right hhi₀ (sq_nonneg _)
      _ = ((1 - η / 2) * (1 + η / 10) ^ 2) * N := by ring
      _ < (1 - η / 4) * N := mul_lt_mul_of_pos_right hbox hN
  have hlower : (η / 4) * N < d * r := by
    have hd₀_lt : d₀ < d * (1 + η / 10) :=
      lt_of_le_of_lt hd₀.2 (mul_lt_mul_of_pos_right hd.1 hρ_pos)
    have hr₀_lt : r₀ < r * (1 + η / 10) :=
      lt_of_le_of_lt hr₀.2 (mul_lt_mul_of_pos_right hr.1 hρ_pos)
    have hprod₀_lt : d₀ * r₀ < (d * r) * (1 + η / 10) ^ 2 := by
      calc d₀ * r₀ < (d * (1 + η / 10)) * (r * (1 + η / 10)) :=
            mul_lt_mul'' hd₀_lt hr₀_lt hd₀_pos.le hr₀_pos.le
        _ = (d * r) * (1 + η / 10) ^ 2 := by ring
    have hsq2 : (1 + η / 10) ^ 2 < 2 := fine_box_sq_lt_two hη_pos hη_le
    have h2 : (η / 2) * N < 2 * (d * r) := by
      calc (η / 2) * N ≤ d₀ * r₀ := hlo₀
        _ < (d * r) * (1 + η / 10) ^ 2 := hprod₀_lt
        _ < (d * r) * 2 := mul_lt_mul_of_pos_left hsq2 (mul_pos hd_pos hr_pos)
        _ = 2 * (d * r) := by ring
    linarith
  exact ⟨by linarith, by linarith⟩

end FineBoxCovering

end GoldbachE9
