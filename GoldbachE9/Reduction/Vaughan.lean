import GoldbachE9.Combinatorics.Windows
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# `z`-Sieved Vaughan Identity, Rough-Möbius Convolution, Determinant Equation, and `D/d` Padding

This module formalizes the core algebraic reductions of §2.1, §4, §5.2, and §5.3:
1. `isRough z n`, `isSmooth z n`, unique smooth–rough splitting `n = smoothPart z n * roughPart z n`.
2. Exact convolution identity `μ(n) R_z(n) = ∑_{a ∣ n, P^+(a) ≤ z} μ(n / a)`.
3. Exact `z`-sieved Vaughan identity: for all `n > V`,
   `R_z(n) Λ(n) = T_1(n) - T_2(n) + T_3(n)` with explicit `c_V` satisfying `0 ≤ c_V r ≤ log r`,
   and the small-prime-power defect bound `∑_{n < N} (1 - R_z(n)) Λ(n) ≤ z * log N`.
4. Exact reflected determinant equivalence (Lemma 3.3):
   for coprime `a, b > 0` and `mn, rs < h`,
   `((h - mn)/a = (h - rs)/b ∈ ℕ) ↔ b m n - a r s = h (b - a)`.
5. Exact `D/d` padding normalization identity:
   `D⁻¹ κ_J (J+1)^{-k} V⁻¹ (D/d) = V⁻² (J!)^k / (d V^J)`.
-/

open scoped Classical ArithmeticFunction ArithmeticFunction.Moebius
open Finset

namespace GoldbachE9

/-- `n` is `z`-rough (`P^-(n) > z`, i.e., `n > 0` and every prime factor of `n` is `> z`). -/
def isRough (z n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- `n` is `z`-smooth (`P^+(n) ≤ z`, i.e., `n > 0` and every prime factor of `n` is `≤ z`). -/
def isSmooth (z n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ z

/-- Real indicator `R_z(n) = 1_{P^-(n) > z}`. -/
noncomputable def roughInd (z n : ℕ) : ℝ :=
  if isRough z n then 1 else 0

lemma isRough_one (z : ℕ) : isRough z 1 :=
  ⟨Nat.one_pos, fun _ hp h => absurd (Nat.eq_one_of_dvd_one h) hp.ne_one⟩

lemma isSmooth_one (z : ℕ) : isSmooth z 1 :=
  ⟨Nat.one_pos, fun _ hp h => absurd (Nat.eq_one_of_dvd_one h) hp.ne_one⟩

lemma isRough_mul_iff {z m n : ℕ} :
    isRough z (m * n) ↔ isRough z m ∧ isRough z n := by
  constructor
  · rintro ⟨hpos, hall⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_right hpos
    have hn : 0 < n := Nat.pos_of_mul_pos_left hpos
    exact ⟨⟨hm, fun p hp h => hall p hp (dvd_mul_of_dvd_left h n)⟩,
           ⟨hn, fun p hp h => hall p hp (dvd_mul_of_dvd_right h m)⟩⟩
  · rintro ⟨⟨hm, h1⟩, ⟨hn, h2⟩⟩
    refine ⟨Nat.mul_pos hm hn, fun p hp hdvd => ?_⟩
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact h1 p hp h
    · exact h2 p hp h

lemma isSmooth_mul_iff {z m n : ℕ} :
    isSmooth z (m * n) ↔ isSmooth z m ∧ isSmooth z n := by
  constructor
  · rintro ⟨hpos, hall⟩
    have hm : 0 < m := Nat.pos_of_mul_pos_right hpos
    have hn : 0 < n := Nat.pos_of_mul_pos_left hpos
    exact ⟨⟨hm, fun p hp h => hall p hp (dvd_mul_of_dvd_left h n)⟩,
           ⟨hn, fun p hp h => hall p hp (dvd_mul_of_dvd_right h m)⟩⟩
  · rintro ⟨⟨hm, h1⟩, ⟨hn, h2⟩⟩
    refine ⟨Nat.mul_pos hm hn, fun p hp hdvd => ?_⟩
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact h1 p hp h
    · exact h2 p hp h

lemma roughInd_mul (z m n : ℕ) :
    roughInd z (m * n) = roughInd z m * roughInd z n := by
  unfold roughInd
  rw [isRough_mul_iff]
  split_ifs <;> simp_all

lemma isSmooth_coprime_isRough {z s r : ℕ} (hs : isSmooth z s) (hr : isRough z r) :
    Nat.Coprime s r := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hpos : 0 < Nat.gcd s r := Nat.gcd_pos_of_pos_left r hs.1
  let p := (Nat.gcd s r).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd : p ∣ Nat.gcd s r := Nat.minFac_dvd _
  have h1 := hs.2 p hp (dvd_trans hdvd (Nat.gcd_dvd_left s r))
  have h2 := hr.2 p hp (dvd_trans hdvd (Nat.gcd_dvd_right s r))
  omega

/-- Every positive integer `n` factors as `n = s * r` with `s` `z`-smooth and `r` `z`-rough. -/
lemma exists_smooth_mul_rough (z : ℕ) :
    ∀ n : ℕ, 0 < n → ∃ s r : ℕ, isSmooth z s ∧ isRough z r ∧ n = s * r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      exact ⟨1, 1, isSmooth_one z, isRough_one z, by ring⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      obtain ⟨s, r, hs, hr, heq⟩ := ih (n / p) hdiv_lt hdiv_pos
      have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
      by_cases hpz : p ≤ z
      · refine ⟨p * s, r, ?_, hr, by rw [hmul, heq]; ring⟩
        refine isSmooth_mul_iff.mpr ⟨⟨hp.pos, fun q hq hqp => ?_⟩, hs⟩
        have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        omega
      · refine ⟨s, p * r, hs, ?_, by rw [hmul, heq]; ring⟩
        refine isRough_mul_iff.mpr ⟨⟨hp.pos, fun q hq hqp => ?_⟩, hr⟩
        have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        omega

lemma sum_divisors_moebius {m : ℕ} (hm : 0 < m) :
    ∑ a ∈ m.divisors, μ a = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y => μ x * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) y)] at h
  have hterm' : ∀ x ∈ m.divisors,
      μ x * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (m / x) = μ x := by
    intro x hx
    have hpos : m / x ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm (Nat.mem_divisors.mp hx).1)
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 hm)).ne'
    simp [ArithmeticFunction.zeta_apply, hpos]
  rwa [Finset.sum_congr rfl hterm'] at h

/-- Exact convolution identity `μ(n) R_z(n) = ∑_{a ∣ n, P^+(a) ≤ z} μ(n / a)` for `n > 0`.
Shared by both Major Arc (Lemma 5.5) and Type I (`W_{U,V,z}`). -/
theorem moebius_mul_rough_eq_conv {z n : ℕ} (hn : 0 < n) :
    ((μ n : ℤ) : ℝ) * roughInd z n =
      ∑ a ∈ n.divisors.filter (isSmooth z), ((μ (n / a) : ℤ) : ℝ) := by
  obtain ⟨s, r, hs, hr, rfl⟩ := exists_smooth_mul_rough z n hn
  have hcop : Nat.Coprime s r := isSmooth_coprime_isRough hs hr
  have hfilt : (s * r).divisors.filter (isSmooth z) = s.divisors := by
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨ha_dvd, hs0, _⟩, ha_sm⟩
      have hcop_ar : Nat.Coprime a r := isSmooth_coprime_isRough ha_sm hr
      exact ⟨(Nat.Coprime.dvd_mul_right hcop_ar).mp ha_dvd, hs0⟩
    · rintro ⟨ha_dvd, hs0⟩
      refine ⟨⟨dvd_mul_of_dvd_left ha_dvd r, hs0, hr.1.ne'⟩, ?_⟩
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hs.1
      exact ⟨ha_pos, fun p hp hpa => hs.2 p hp (dvd_trans hpa ha_dvd)⟩
  rw [hfilt]
  have hterm : ∀ a ∈ s.divisors, ((μ (s * r / a) : ℤ) : ℝ) = ((μ (s / a) : ℤ) : ℝ) * ((μ r : ℤ) : ℝ) := by
    intro a ha
    have ha_dvd : a ∣ s := (Nat.mem_divisors.mp ha).1
    rw [Nat.mul_div_right_comm ha_dvd]
    have hcop' : Nat.Coprime (s / a) r := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd ha_dvd) hcop
    have hmul : μ (s / a * r) = μ (s / a) * μ r :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop'
    rw [hmul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  -- Evaluate `∑ a ∈ s.divisors, μ(s / a) = if s = 1 then 1 else 0`.
  have hsum_div : ∑ a ∈ s.divisors, ((μ (s / a) : ℤ) : ℝ) = if s = 1 then 1 else 0 := by
    have h1 : ∑ a ∈ s.divisors, μ (s / a) = ∑ a ∈ s.divisors, μ a :=
      Nat.sum_div_divisors s (fun d => μ d)
    have h2 : ∑ a ∈ s.divisors, μ a = if s = 1 then 1 else 0 := sum_divisors_moebius hs.1
    have hcast : ∑ a ∈ s.divisors, ((μ (s / a) : ℤ) : ℝ) = ((∑ a ∈ s.divisors, μ (s / a) : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, h1, h2]
    split_ifs <;> simp
  rw [hsum_div]
  by_cases hs1 : s = 1
  · subst hs1
    simp [roughInd, hr]
  · simp only [hs1, ↓reduceIte, zero_mul]
    have hnot : ¬ isRough z (s * r) := by
      intro hsr
      have hs_rough := (isRough_mul_iff.mp hsr).1
      let p := s.minFac
      have hp : p.Prime := Nat.minFac_prime hs1
      have hdvd : p ∣ s := Nat.minFac_dvd s
      have h1 := hs.2 p hp hdvd
      have h2 := hs_rough.2 p hp hdvd
      omega
    simp [roughInd, hnot]

/-! ### Exact `z`-Sieved Vaughan Identity -/

/-- Vaughan Type II cofactor `c_V(r) = ∑_{ℓ ∣ r, ℓ > V} Λ(ℓ)`. -/
noncomputable def vaughanCV (V r : ℕ) : ℝ :=
  ∑ ℓ ∈ r.divisors.filter (fun ℓ => V < ℓ), Λ ℓ

lemma vaughanCV_nonneg (V r : ℕ) : 0 ≤ vaughanCV V r :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma vaughanCV_le_log (V r : ℕ) : vaughanCV V r ≤ Real.log (r : ℝ) := by
  unfold vaughanCV
  calc ∑ ℓ ∈ r.divisors.filter (fun ℓ => V < ℓ), Λ ℓ
      ≤ ∑ ℓ ∈ r.divisors, Λ ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma vaughanCV_eq_zero_of_le {V r : ℕ} (hr : r ≤ V) : vaughanCV V r = 0 := by
  unfold vaughanCV
  refine Finset.sum_eq_zero fun ℓ hℓ => ?_
  simp only [Finset.mem_filter, Nat.mem_divisors] at hℓ
  have hle : ℓ ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hℓ.1.2) hℓ.1.1
  omega

/-- Pointwise Vaughan Type I term `T₁(n)`. -/
noncomputable def vaughanT1 (z U n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
    ((μ d : ℤ) : ℝ) * roughInd z d * roughInd z (n / d) * Real.log ((n / d : ℕ) : ℝ)

/-- Pointwise Vaughan Type I/II mixed term `T₂(n)`. -/
noncomputable def vaughanT2 (z U V n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
    ∑ ℓ ∈ (n / d).divisors.filter (fun ℓ => ℓ ≤ V),
      ((μ d : ℤ) : ℝ) * Λ ℓ * roughInd z (d * ℓ) * roughInd z (n / (d * ℓ))

/-- Pointwise Vaughan Type II term `T₃(n)`. -/
noncomputable def vaughanT3 (z U V n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => U < d),
    ((μ d : ℤ) : ℝ) * roughInd z d * vaughanCV V (n / d) * roughInd z (n / d)

/-- Exact `z`-sieved Vaughan identity: for EVERY `n > V`,
`R_z(n) Λ(n) = T₁(n) - T₂(n) + T₃(n)`. -/
theorem vaughan_sieved_identity {z U V n : ℕ} (hnV : V < n) :
    roughInd z n * Λ n = vaughanT1 z U n - vaughanT2 z U V n + vaughanT3 z U V n := by
  have hn0 : n ≠ 0 := by omega
  by_cases hrough : isRough z n
  · -- Case 1: `n` is `z`-rough; every divisor factor has `roughInd = 1`.
    have hrough_dvd : ∀ d ∈ n.divisors, roughInd z d = 1 ∧ roughInd z (n / d) = 1 := by
      intro d hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have ⟨h1, h2⟩ := isRough_mul_iff.mp (hmul.symm ▸ hrough)
      exact ⟨if_pos h1, if_pos h2⟩
    have hT1 : vaughanT1 z U n =
        ∑ d ∈ n.divisors.filter (· ≤ U), ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
      unfold vaughanT1
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨h1, h2⟩ := hrough_dvd d (Finset.mem_filter.mp hd).1
      rw [h1, h2]; ring
    have hT2 : vaughanT2 z U V n =
        ∑ d ∈ n.divisors.filter (· ≤ U),
          ((μ d : ℤ) : ℝ) * ∑ ℓ ∈ (n / d).divisors.filter (· ≤ V), Λ ℓ := by
      unfold vaughanT2
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hℓ_dvd : ℓ ∣ n / d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hℓ).1).1
      have hdl_dvd : d * ℓ ∣ n := by
        obtain ⟨k, hk⟩ := hℓ_dvd
        refine ⟨k, ?_⟩
        calc n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = d * (ℓ * k) := by rw [hk]
          _ = d * ℓ * k := by ring
      have ⟨h1, h2⟩ := hrough_dvd (d * ℓ) (Nat.mem_divisors.mpr ⟨hdl_dvd, hn0⟩)
      rw [h1, h2]; ring
    have hT3 : vaughanT3 z U V n =
        ∑ d ∈ n.divisors.filter (U < ·), ((μ d : ℤ) : ℝ) * vaughanCV V (n / d) := by
      unfold vaughanT3
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨h1, h2⟩ := hrough_dvd d (Finset.mem_filter.mp hd).1
      rw [h1, h2]; ring
    have hdiff : vaughanT1 z U n - vaughanT2 z U V n =
        ∑ d ∈ n.divisors.filter (· ≤ U), ((μ d : ℤ) : ℝ) * vaughanCV V (n / d) := by
      rw [hT1, hT2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_sub]
      congr 1
      have hlog : Real.log ((n / d : ℕ) : ℝ) = ∑ ℓ ∈ (n / d).divisors, Λ ℓ :=
        ArithmeticFunction.vonMangoldt_sum.symm
      rw [hlog, vaughanCV]
      have hsplit := Finset.sum_filter_add_sum_filter_not (n / d).divisors (fun ℓ => ℓ ≤ V) (fun ℓ => Λ ℓ)
      have hnot : (n / d).divisors.filter (fun ℓ => ¬ ℓ ≤ V) = (n / d).divisors.filter (fun ℓ => V < ℓ) := by
        congr 1; ext ℓ; simp [not_le]
      rw [hnot] at hsplit
      linarith
    have htotal : vaughanT1 z U n - vaughanT2 z U V n + vaughanT3 z U V n =
        ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) * vaughanCV V (n / d) := by
      rw [hdiff, hT3]
      have hnot : n.divisors.filter (fun d => ¬ d ≤ U) = n.divisors.filter (fun d => U < d) := by
        congr 1; ext d; simp [not_le]
      rw [← hnot]
      exact Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ U) _
    rw [htotal]
    -- Expand `∑_{d ∣ n} μ(d) ∑_{ℓ ∣ (n/d), ℓ > V} Λ(ℓ) = ∑_{ℓ ∣ n, ℓ > V} Λ(ℓ) ∑_{d ∣ (n/ℓ)} μ(d) = Λ(n)`.
    have hswap : ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) * vaughanCV V (n / d) =
        ∑ ℓ ∈ n.divisors.filter (V < ·), Λ ℓ * ∑ d ∈ (n / ℓ).divisors, ((μ d : ℤ) : ℝ) := by
      simp_rw [vaughanCV, Finset.mul_sum]
      -- Swap double sum over `(d, ℓ)` with `d * ℓ ∣ n` and `V < ℓ`.
      let S := (n.divisors ×ˢ n.divisors.filter (V < ·)).filter (fun p => p.1 * p.2 ∣ n)
      have hLHS : (∑ d ∈ n.divisors, ∑ ℓ ∈ (n / d).divisors.filter (V < ·), ((μ d : ℤ) : ℝ) * Λ ℓ) =
          ∑ p ∈ S, ((μ p.1 : ℤ) : ℝ) * Λ p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
        have hsub : (n / d).divisors.filter (V < ·) =
            (n.divisors.filter (V < ·)).filter (fun ℓ => d * ℓ ∣ n) := by
          ext ℓ
          simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
          constructor
          · rintro ⟨⟨hℓ, _⟩, hV⟩
            have hdl : d * ℓ ∣ n := by
              obtain ⟨k, hk⟩ := hℓ
              exact ⟨k, by rw [← Nat.mul_div_cancel' hd_dvd, hk]; ring⟩
            exact ⟨⟨⟨dvd_trans (dvd_mul_left ℓ d) hdl, hn0⟩, hV⟩, hdl⟩
          · rintro ⟨⟨⟨_, _⟩, hV⟩, hdl⟩
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)
            have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd) hd_pos).ne'
            have hℓ : ℓ ∣ n / d := by
              obtain ⟨k, hk⟩ := hdl
              exact ⟨k, by
                apply Nat.eq_of_mul_eq_mul_left hd_pos
                rw [Nat.mul_div_cancel' hd_dvd, hk]; ring⟩
            exact ⟨⟨hℓ, hnd0⟩, hV⟩
        rw [hsub, Finset.sum_filter]
      have hRHS : (∑ p ∈ S, ((μ p.1 : ℤ) : ℝ) * Λ p.2) =
          ∑ ℓ ∈ n.divisors.filter (V < ·), Λ ℓ * ∑ d ∈ (n / ℓ).divisors, ((μ d : ℤ) : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rw [Finset.mul_sum]
        have hℓ_dvd : ℓ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hℓ).1).1
        have hsub : (n / ℓ).divisors = n.divisors.filter (fun d => d * ℓ ∣ n) := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq]
          constructor
          · rintro ⟨hd, _⟩
            have hdl : d * ℓ ∣ n := by
              obtain ⟨k, hk⟩ := hd
              exact ⟨k, by rw [← Nat.mul_div_cancel' hℓ_dvd, hk]; ring⟩
            exact ⟨⟨dvd_trans (dvd_mul_right d ℓ) hdl, hn0⟩, hdl⟩
          · rintro ⟨⟨_, _⟩, hdl⟩
            have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ_dvd (Nat.pos_of_ne_zero hn0)
            have hnℓ0 : n / ℓ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hℓ_dvd) hℓ_pos).ne'
            have hd : d ∣ n / ℓ := by
              obtain ⟨k, hk⟩ := hdl
              exact ⟨k, by
                apply Nat.eq_of_mul_eq_mul_left hℓ_pos
                rw [Nat.mul_div_cancel' hℓ_dvd, hk]; ring⟩
            exact ⟨hd, hnℓ0⟩
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl fun ℓ _ => Finset.mul_sum _ _ _
    rw [hswap]
    have hmu : ∀ ℓ ∈ n.divisors.filter (V < ·),
        (∑ d ∈ (n / ℓ).divisors, ((μ d : ℤ) : ℝ)) = if ℓ = n then 1 else 0 := by
      intro ℓ hℓ
      have hℓ_dvd : ℓ ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hℓ).1).1
      have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ_dvd (Nat.pos_of_ne_zero hn0)
      have hnℓ_pos : 0 < n / ℓ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hℓ_dvd) hℓ_pos
      have h2 : ∑ d ∈ (n / ℓ).divisors, μ d = if n / ℓ = 1 then 1 else 0 :=
        sum_divisors_moebius hnℓ_pos
      have hcast : (∑ d ∈ (n / ℓ).divisors, ((μ d : ℤ) : ℝ)) = ((∑ d ∈ (n / ℓ).divisors, μ d : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, h2]
      have hiff : n / ℓ = 1 ↔ ℓ = n := by
        have hℓ_pos : 0 < ℓ := Nat.pos_of_dvd_of_pos hℓ_dvd (Nat.pos_of_ne_zero hn0)
        constructor
        · intro h1
          have := Nat.mul_div_cancel' hℓ_dvd
          rw [h1, mul_one] at this
          exact this
        · rintro rfl
          exact Nat.div_self (Nat.pos_of_ne_zero hn0)
      simp [hiff]
    rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [hmu ℓ hℓ]]
    have hn_mem : n ∈ n.divisors.filter (V < ·) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩, hnV⟩
    rw [Finset.sum_eq_single n]
    · simp [roughInd, hrough]
    · intro ℓ _ hne; simp [hne]
    · intro hnot; exact absurd hn_mem hnot
  · -- Case 2: `n` is NOT `z`-rough; both sides vanish identically.
    have hzero : roughInd z n = 0 := if_neg hrough
    have hT1 : vaughanT1 z U n = 0 := by
      unfold vaughanT1
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hmul : roughInd z d * roughInd z (n / d) = 0 := by
        rw [← roughInd_mul, Nat.mul_div_cancel' hdvd, hzero]
      calc ((μ d : ℤ) : ℝ) * roughInd z d * roughInd z (n / d) * Real.log ((n / d : ℕ) : ℝ)
          = ((μ d : ℤ) : ℝ) * (roughInd z d * roughInd z (n / d)) * Real.log ((n / d : ℕ) : ℝ) := by ring
        _ = 0 := by rw [hmul]; ring
    have hT2 : vaughanT2 z U V n = 0 := by
      unfold vaughanT2
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun ℓ hℓ => ?_
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hℓ_dvd : ℓ ∣ n / d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hℓ).1).1
      have hdl_dvd : d * ℓ ∣ n := by
        obtain ⟨k, hk⟩ := hℓ_dvd
        exact ⟨k, by rw [← Nat.mul_div_cancel' hd_dvd, hk]; ring⟩
      have hmul : roughInd z (d * ℓ) * roughInd z (n / (d * ℓ)) = 0 := by
        rw [← roughInd_mul, Nat.mul_div_cancel' hdl_dvd, hzero]
      calc ((μ d : ℤ) : ℝ) * Λ ℓ * roughInd z (d * ℓ) * roughInd z (n / (d * ℓ))
          = ((μ d : ℤ) : ℝ) * Λ ℓ * (roughInd z (d * ℓ) * roughInd z (n / (d * ℓ))) := by ring
        _ = 0 := by rw [hmul]; ring
    have hT3 : vaughanT3 z U V n = 0 := by
      unfold vaughanT3
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hmul : roughInd z d * roughInd z (n / d) = 0 := by
        rw [← roughInd_mul, Nat.mul_div_cancel' hdvd, hzero]
      calc ((μ d : ℤ) : ℝ) * roughInd z d * vaughanCV V (n / d) * roughInd z (n / d)
          = ((μ d : ℤ) : ℝ) * vaughanCV V (n / d) * (roughInd z d * roughInd z (n / d)) := by ring
        _ = 0 := by rw [hmul]; ring
    rw [hzero, hT1, hT2, hT3]
    ring

/-- Prime powers supported on primes `≤ z` below `N` contribute at most `z * log N` to `∑ Λ`. -/
lemma sum_nonrough_vonMangoldt_le {z N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, (1 - roughInd z n) * Λ n ≤ (z : ℝ) * Real.log (N : ℝ) := by
  -- Every nonzero term has `IsPrimePow n`, hence `n = p^k` with `p = n.minFac ≤ z` and `k ≥ 1`.
  let S := (Finset.range N).filter (fun n => IsPrimePow n ∧ n.minFac ≤ z)
  have hle_S : ∑ n ∈ Finset.range N, (1 - roughInd z n) * Λ n ≤ ∑ n ∈ S, Λ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hpp' : IsPrimePow (p ^ k) := ⟨p, k, hp, hk, rfl⟩
      have hp_nat : p.Prime := Nat.prime_iff.mpr hp
      have hmf : (p ^ k).minFac = p := by
        rw [Nat.pow_minFac (by omega), hp_nat.minFac_eq]
      by_cases hpz : p ≤ z
      · have hnot : ¬ isRough z (p ^ k) := by
          intro hr
          have := hr.2 p hp_nat (dvd_pow_self p (by omega))
          omega
        simp [roughInd, hnot, hpp', hmf, hpz]
      · have hrough : isRough z (p ^ k) := by
          refine ⟨pow_pos hp_nat.pos k, fun q hq hqdvd => ?_⟩
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_nat).mp (hq.dvd_of_dvd_pow hqdvd)
          omega
        simp [roughInd, hrough, hpp', hmf, hpz]
    · have hzero : Λ n = 0 := by simp [ArithmeticFunction.vonMangoldt_apply, hpp]
      simp [hzero]
  -- Group `S` by `p = n.minFac ∈ (Icc 2 z).filter Nat.Prime`.
  let P := (Finset.Icc 2 z).filter Nat.Prime
  have hgroup : ∑ n ∈ S, Λ n = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => n.minFac = p), Λ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := P)]
    intro n hn
    simp only [S, Finset.mem_filter] at hn
    have hp : n.minFac.Prime := Nat.minFac_prime hn.2.1.ne_one
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hn.2.2⟩, hp⟩
  have hfiber : ∀ p ∈ P, ∑ n ∈ S.filter (fun n => n.minFac = p), Λ n ≤ Real.log (N : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    let F := S.filter (fun n => n.minFac = p)
    have hconst : ∀ n ∈ F, Λ n = Real.log (p : ℝ) := by
      intro n hn
      simp only [F, S, Finset.mem_filter] at hn
      simp [ArithmeticFunction.vonMangoldt_apply, hn.1.2.1, hn.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    -- Show `p ^ F.card ≤ N` (since every `n ∈ F` is `p^k` for distinct `k ∈ [1, ...]` with `p^k < N`).
    by_cases hF0 : F.card = 0
    · simp [hF0, Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
    · -- Map `n ∈ F` injectively to `k = Nat.log p n ∈ Icc 1 (Nat.log p N)`.
      have hcard_le : F.card ≤ Nat.log p N := by
        have hinj : Set.InjOn (Nat.log p) (F : Set ℕ) := by
          intro n₁ hn₁ n₂ hn₂ hlogeq
          replace hn₁ := Finset.mem_coe.mp hn₁
          replace hn₂ := Finset.mem_coe.mp hn₂
          simp only [F, S, Finset.mem_filter] at hn₁ hn₂
          obtain ⟨q₁, k₁, hq₁, hk₁, rfl⟩ := hn₁.1.2.1
          obtain ⟨q₂, k₂, hq₂, hk₂, rfl⟩ := hn₂.1.2.1
          have hq₁p : q₁ = p := by
            have := hn₁.2
            rw [Nat.pow_minFac (by omega), (Nat.prime_iff.mpr hq₁).minFac_eq] at this
            exact this
          have hq₂p : q₂ = p := by
            have := hn₂.2
            rw [Nat.pow_minFac (by omega), (Nat.prime_iff.mpr hq₂).minFac_eq] at this
            exact this
          subst hq₁p hq₂p
          rw [Nat.log_pow hp_prime.one_lt, Nat.log_pow hp_prime.one_lt] at hlogeq
          rw [hlogeq]
        have hmap : F.image (Nat.log p) ⊆ Finset.Icc 1 (Nat.log p N) := by
          intro k hk
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
          simp only [F, S, Finset.mem_filter, Finset.mem_range] at hn
          obtain ⟨q, m, hq, hm, rfl⟩ := hn.1.2.1
          have hqp : q = p := by
            have := hn.2
            rw [Nat.pow_minFac (by omega), (Nat.prime_iff.mpr hq).minFac_eq] at this
            exact this
          subst hqp
          rw [Nat.log_pow hp_prime.one_lt, Finset.mem_Icc]
          exact ⟨hm, Nat.le_log_of_pow_le hp_prime.one_lt (le_of_lt hn.1.1)⟩
        calc F.card = (F.image (Nat.log p)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (Nat.log p N)).card := Finset.card_le_card hmap
          _ = Nat.log p N := by simp
      have hpow_le : (p : ℝ) ^ F.card ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.pow_le_pow_right hp_prime.pos hcard_le)
          (Nat.pow_log_le_self p (by omega))
      have hlog_pow : (F.card : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ F.card) := by
        rw [Real.log_pow]
      rw [hlog_pow]
      exact Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _) hpow_le
  have hP_card : P.card ≤ z := by
    calc P.card ≤ (Finset.Icc 2 z).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ z := by simp
  calc ∑ n ∈ Finset.range N, (1 - roughInd z n) * Λ n
      ≤ ∑ n ∈ S, Λ n := hle_S
    _ = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => n.minFac = p), Λ n := hgroup
    _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) := Finset.sum_le_sum hfiber
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (z : ℝ) * Real.log (N : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card)
          (Real.log_nonneg (by exact_mod_cast hN))

/-! ### Reflected Determinant Equation (Lemma 3.3) -/

/-- Exact reflected bilinear determinant equivalence (`rev1` Lemma 3.3):
for coprime `a, b > 0` and `mn, rs < h`,
`((h - mn)/a = (h - rs)/b ∈ ℕ)` iff `b m n - a r s = h (b - a)`. -/
theorem reflected_det_eq_iff {a b m n r s h : ℕ}
    (hcop : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (hmn : m * n < h) (hrs : r * s < h) :
    (a ∣ h - m * n ∧ b ∣ h - r * s ∧ (h - m * n) / a = (h - r * s) / b) ↔
      (b : ℤ) * (m * n) - (a : ℤ) * (r * s) = (h : ℤ) * ((b : ℤ) - a) := by
  constructor
  · rintro ⟨ha_dvd, hb_dvd, hq⟩
    have hmul : b * (h - m * n) = a * (h - r * s) := by
      calc b * (h - m * n) = b * (a * ((h - m * n) / a)) := by rw [Nat.mul_div_cancel' ha_dvd]
        _ = a * (b * ((h - r * s) / b)) := by rw [hq]; ring
        _ = a * (h - r * s) := by rw [Nat.mul_div_cancel' hb_dvd]
    have hmulZ : (b : ℤ) * ((h : ℤ) - m * n) = (a : ℤ) * ((h : ℤ) - r * s) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hmul
      push_cast [Nat.cast_sub (le_of_lt hmn), Nat.cast_sub (le_of_lt hrs)] at this
      exact this
    linarith
  · intro heqZ
    have hmulZ : (b : ℤ) * ((h : ℤ) - m * n) = (a : ℤ) * ((h : ℤ) - r * s) := by linarith
    have hmul : b * (h - m * n) = a * (h - r * s) := by
      have : ((b * (h - m * n) : ℕ) : ℤ) = ((a * (h - r * s) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (le_of_lt hmn), Nat.cast_sub (le_of_lt hrs)]
        exact hmulZ
      exact_mod_cast this
    have ha_dvd : a ∣ h - m * n :=
      hcop.dvd_of_dvd_mul_left ⟨h - r * s, hmul⟩
    have hb_dvd : b ∣ h - r * s :=
      hcop.symm.dvd_of_dvd_mul_left ⟨h - m * n, hmul.symm⟩
    refine ⟨ha_dvd, hb_dvd, ?_⟩
    have h1 : a * b * ((h - m * n) / a) = a * b * ((h - r * s) / b) := by
      calc a * b * ((h - m * n) / a) = b * (a * ((h - m * n) / a)) := by ring
        _ = b * (h - m * n) := by rw [Nat.mul_div_cancel' ha_dvd]
        _ = a * (h - r * s) := hmul
        _ = a * (b * ((h - r * s) / b)) := by rw [Nat.mul_div_cancel' hb_dvd]
        _ = a * b * ((h - r * s) / b) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hb) h1

/-! ### Exact `D/d` Padding Normalization Identity -/

/-- Exact `D/d` padding normalization weight `κ_J = ((J+1)!)^k V^{-(J+1)}`. -/
noncomputable def kappaJ (k J : ℕ) (V : ℝ) : ℝ :=
  (((J + 1).factorial : ℝ) ^ k) * V⁻¹ ^ (J + 1)

/-- Exact pairing identity from §2.1 & Plan §2.1:
`D⁻¹ κ_J (J+1)^{-k} V⁻¹ (D / d) = V⁻² (J!)^k / (d V^J)`. -/
theorem padding_weight_identity (k J : ℕ) {D d V : ℝ}
    (hD : D ≠ 0) (hd : d ≠ 0) (hV : V ≠ 0) :
    D⁻¹ * kappaJ k J V * (((J + 1 : ℝ) ^ k)⁻¹) * V⁻¹ * (D / d) =
      V⁻¹ ^ 2 * ((J.factorial : ℝ) ^ k / (d * V ^ J)) := by
  unfold kappaJ
  have hfac : ((J + 1).factorial : ℝ) = (J + 1 : ℝ) * (J.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hJ1 : (J + 1 : ℝ) ≠ 0 := by positivity
  rw [hfac, mul_pow, inv_pow, inv_pow]
  field_simp [hD, hd, hV, hJ1]
  ring

end GoldbachE9
