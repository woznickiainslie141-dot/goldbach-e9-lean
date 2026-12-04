import GoldbachE9.Analysis.HybridLargeSieve
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Fin

/-!
# Unconditional Major Arc Components (Lemmas 5.1, 5.2, and 5.3)

This module formalizes the three unconditional analytic engines for the Major Arc analysis:
1. **Lemma 5.1 (`exact_char_expansion`, `major_arc_char_expansion`)**:
   Exact Dirichlet character expansion for `q = c * c'` with `rad(c) ∣ h` and `Nat.Coprime c' h`,
   together with the coefficient bounds `norm_OmegaChar_le_one` (`‖Ω_{c',h,j₂}(ψ; n)‖ ≤ 1`)
   and `norm_C_coeff_le` (`‖C_{c,h,j₁}(χ, η)‖ ≤ c`).
2. **Lemma 5.2 (`major_arc_small_values`, `sum_char_MN_sq_le`, `sum_divisors_sq_le`)**:
   Fixed-`τ` character-orthogonality mean value bound for `MN(χ, τ)` when `X ≤ Q`,
   the elementary divisor-square mean bound `∑_{v ≤ M} d(v)² ≤ M (1 + log M)³`,
   and the resulting small-value integral bound.
3. **Lemma 5.3 (`major_arc_large_value_set_card`, `P_tilde_pow_eq_dirichletPoly`,
   `sum_powerCoeff_sq_le`)**:
   Large-value set cardinality bound `|E| ≤ 1600 * (2 ℓ / δ_s²)^ℓ * (1 + ℓ log(2 P_scale))`
   via `ℓ`-th power Dirichlet polynomial expansion, unique prime factorization, parity splitting
   for `1`-separation, and `GoldbachE9.hybrid_large_sieve`.
-/

open Finset MeasureTheory Real
open scoped Classical ComplexConjugate

namespace GoldbachE9

/-! ### Section 1: Lemma 5.1 — Exact Character Expansion -/

/-- Character Fourier weight `Ω_{c', h, j₂}(ψ; n)` for the coprime part `c'` (`Nat.Coprime c' h`). -/
noncomputable def OmegaChar (c' h : ℕ) [NeZero c'] (j₂ : ℤ)
    (ψ : DirichletCharacter ℂ c') (n : ℕ) : ℂ :=
  (1 / (Nat.totient c' : ℂ)) *
    ∑ x : (ZMod c')ˣ,
      starRingEnd ℂ (ψ (x : ZMod c')) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) /
            (c' : ℂ))

/-- Coupled character coefficient `C_{c, h, j₁}(χ, η)` for the `rad(c) ∣ h` part. -/
noncomputable def C_coeff (c h : ℕ) [NeZero c] [NeZero h] (j₁ : ℤ)
    (χ : DirichletCharacter ℂ (c * h)) (η : DirichletCharacter ℂ c) : ℂ :=
  ∑ r : ZMod c,
    starRingEnd ℂ (χ ((1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))))) *
      ((1 / (Nat.totient c : ℂ)) *
        ∑ v : (ZMod c)ˣ,
          starRingEnd ℂ (η (v : ZMod c)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)))

private lemma norm_cexp_two_pi_I_div (a : ℤ) (m : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ) =
      (((2 * Real.pi * (a : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma cexp_two_pi_I_div_eq_of_zmod_eq {m : ℕ} [NeZero m] {a b : ℤ}
    (hab : (a : ZMod m) = (b : ZMod m)) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / (m : ℂ)) := by
  have hdvd : (m : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).mp hab
  obtain ⟨k, hk⟩ := hdvd
  have ha : a = b + (m : ℤ) * (-k) := by linarith
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have harg : 2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (b : ℂ) / (m : ℂ) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [ha]
    push_cast
    field_simp [hm0]
  rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨-k, rfl⟩, mul_one]

/-- Pointwise unit bound `‖OmegaChar c' h j₂ ψ n‖ ≤ 1`. -/
theorem norm_OmegaChar_le_one (c' h : ℕ) [NeZero c'] (j₂ : ℤ)
    (ψ : DirichletCharacter ℂ c') (n : ℕ) :
    ‖OmegaChar c' h j₂ ψ n‖ ≤ 1 := by
  unfold OmegaChar
  have htot_pos : (0 : ℝ) < (Nat.totient c' : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c')))
  rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
  have hsum :
      ‖∑ x : (ZMod c')ˣ,
          starRingEnd ℂ (ψ (x : ZMod c')) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) /
                (c' : ℂ))‖ ≤
        (Nat.totient c' : ℝ) := by
    calc ‖∑ x : (ZMod c')ˣ,
            starRingEnd ℂ (ψ (x : ZMod c')) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) /
                  (c' : ℂ))‖
        ≤ ∑ x : (ZMod c')ˣ,
            ‖starRingEnd ℂ (ψ (x : ZMod c')) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) /
                  (c' : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _x : (ZMod c')ˣ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, Complex.norm_conj]
            have hexp : ‖Complex.exp (2 * Real.pi * Complex.I *
                ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) /
                  (c' : ℂ))‖ = 1 := by
              have hcast : ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) *
                  (n : ℤ) : ℤ) : ℂ) =
                  ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) := by
                push_cast; rfl
              rw [← hcast]
              exact norm_cexp_two_pi_I_div _ c'
            rw [hexp, mul_one]
            exact DirichletCharacter.norm_le_one ψ (x : ZMod c')
      _ = (Fintype.card (ZMod c')ˣ : ℝ) := by simp
      _ = (Nat.totient c' : ℝ) := by rw [ZMod.card_units_eq_totient]
  calc (Nat.totient c' : ℝ)⁻¹ *
        ‖∑ x : (ZMod c')ˣ,
            starRingEnd ℂ (ψ (x : ZMod c')) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (n : ℤ)) : ℂ) /
                  (c' : ℂ))‖
      ≤ (Nat.totient c' : ℝ)⁻¹ * (Nat.totient c' : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr htot_pos.le)
    _ = 1 := inv_mul_cancel₀ htot_pos.ne'

/-- Pointwise bound `‖C_coeff c h j₁ χ η‖ ≤ c`. -/
theorem norm_C_coeff_le (c h : ℕ) [NeZero c] [NeZero h] (j₁ : ℤ)
    (χ : DirichletCharacter ℂ (c * h)) (η : DirichletCharacter ℂ c) :
    ‖C_coeff c h j₁ χ η‖ ≤ (c : ℝ) := by
  unfold C_coeff
  have htot_pos : (0 : ℝ) < (Nat.totient c : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c)))
  calc ‖∑ r : ZMod c,
          starRingEnd ℂ (χ ((1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))))) *
            ((1 / (Nat.totient c : ℂ)) *
              ∑ v : (ZMod c)ˣ,
                starRingEnd ℂ (η (v : ZMod c)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)))‖
      ≤ ∑ r : ZMod c,
          ‖starRingEnd ℂ (χ ((1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))))) *
            ((1 / (Nat.totient c : ℂ)) *
              ∑ v : (ZMod c)ˣ,
                starRingEnd ℂ (η (v : ZMod c)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r : ZMod c, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, Complex.norm_conj]
          have hχ : ‖χ ((1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))))‖ ≤ 1 :=
            DirichletCharacter.norm_le_one χ _
          have hinner :
              ‖(1 / (Nat.totient c : ℂ)) *
                ∑ v : (ZMod c)ˣ,
                  starRingEnd ℂ (η (v : ZMod c)) *
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))‖ ≤ 1 := by
            rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
            have hsum_v :
                ‖∑ v : (ZMod c)ˣ,
                    starRingEnd ℂ (η (v : ZMod c)) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))‖ ≤
                  (Nat.totient c : ℝ) := by
              calc ‖∑ v : (ZMod c)ˣ,
                      starRingEnd ℂ (η (v : ZMod c)) *
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))‖
                  ≤ ∑ v : (ZMod c)ˣ,
                      ‖starRingEnd ℂ (η (v : ZMod c)) *
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))‖ :=
                    norm_sum_le _ _
                _ ≤ ∑ _v : (ZMod c)ˣ, (1 : ℝ) := by
                      refine Finset.sum_le_sum fun v _ => ?_
                      rw [norm_mul, Complex.norm_conj]
                      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I *
                          ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))‖ = 1 := by
                        have hcast : ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ) : ℤ) : ℂ) =
                            ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) := by
                          push_cast; rfl
                        rw [← hcast]
                        exact norm_cexp_two_pi_I_div _ c
                      rw [hexp, mul_one]
                      exact DirichletCharacter.norm_le_one η (v : ZMod c)
                _ = (Fintype.card (ZMod c)ˣ : ℝ) := by simp
                _ = (Nat.totient c : ℝ) := by rw [ZMod.card_units_eq_totient]
            calc (Nat.totient c : ℝ)⁻¹ *
                  ‖∑ v : (ZMod c)ˣ,
                      starRingEnd ℂ (η (v : ZMod c)) *
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))‖
                ≤ (Nat.totient c : ℝ)⁻¹ * (Nat.totient c : ℝ) :=
                  mul_le_mul_of_nonneg_left hsum_v (inv_nonneg.mpr htot_pos.le)
              _ = 1 := inv_mul_cancel₀ htot_pos.ne'
          exact (mul_le_mul_of_nonneg_left hinner (norm_nonneg _)).trans (by linarith)
    _ = (Fintype.card (ZMod c) : ℝ) := by simp
    _ = (c : ℝ) := by rw [ZMod.card]

private lemma coprime_of_rad_dvd {a c h : ℕ} (hrad : ∀ p, p.Prime → p ∣ c → p ∣ h)
    (hah : Nat.Coprime a h) : Nat.Coprime a c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd a c).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd : p ∣ Nat.gcd a c := Nat.minFac_dvd _
  have hpa : p ∣ a := dvd_trans hdvd (Nat.gcd_dvd_left a c)
  have hpc : p ∣ c := dvd_trans hdvd (Nat.gcd_dvd_right a c)
  have hph : p ∣ h := hrad p hp hpc
  have hpgcd : p ∣ Nat.gcd a h := Nat.dvd_gcd hpa hph
  rw [hah.gcd_eq_one] at hpgcd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpgcd)

private lemma coprime_one_add_mul_of_rad_dvd {c h : ℕ}
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ h) (k : ℕ) :
    Nat.Coprime (1 + h * k) (c * h) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd (1 + h * k) (c * h)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hdvd : p ∣ Nat.gcd (1 + h * k) (c * h) := Nat.minFac_dvd _
  have hp1 : p ∣ 1 + h * k := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
  have hpch : p ∣ c * h := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
  have hph : p ∣ h := by
    rcases hp.dvd_mul.mp hpch with hpc | hph
    · exact hrad p hp hpc
    · exact hph
  have hphk : p ∣ h * k := dvd_mul_of_dvd_left hph k
  have hpone : p ∣ 1 := (Nat.dvd_add_left hphk).mp hp1
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpone)

private lemma sum_units_char_eval {m : ℕ} [NeZero m] {u : ℕ} (hu : Nat.Coprime u m)
    (F : (ZMod m)ˣ → ℂ) :
    (1 / (Nat.totient m : ℂ)) *
      ∑ x : (ZMod m)ˣ,
        (∑ ψ : DirichletCharacter ℂ m, ψ u * starRingEnd ℂ (ψ (x : ZMod m))) * F x =
      F (ZMod.unitOfCoprime u hu) := by
  have htot0 : (Nat.totient m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
  have hinner : ∀ x : (ZMod m)ˣ,
      (∑ ψ : DirichletCharacter ℂ m, ψ u * starRingEnd ℂ (ψ (x : ZMod m))) =
        if x = ZMod.unitOfCoprime u hu then (Nat.totient m : ℂ) else 0 := by
    intro x
    have hxval : ((x : ZMod m).val : ZMod m) = (x : ZMod m) := ZMod.natCast_zmod_val _
    have hcop_x : Nat.Coprime (x : ZMod m).val m := by
      apply (ZMod.isUnit_iff_coprime _ _).mp
      rw [hxval]
      exact x.isUnit
    have heq_sum : ∑ ψ : DirichletCharacter ℂ m, ψ u * starRingEnd ℂ (ψ (x : ZMod m)) =
        ∑ ψ : DirichletCharacter ℂ m, ψ u * starRingEnd ℂ (ψ ((x : ZMod m).val : ZMod m)) := by
      simp_rw [hxval]
    rw [heq_sum, dirichletChar_orthogonality u (x : ZMod m).val]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · ext
      rw [ZMod.coe_unitOfCoprime, h.2.2, hxval]
    · subst h
      refine ⟨hu, hcop_x, ?_⟩
      rw [hxval, ZMod.coe_unitOfCoprime]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (ZMod.unitOfCoprime u hu)]
  · simp only [↓reduceIte]
    field_simp [htot0]
  · intro x _ hne
    simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma sum_psi_mul_OmegaChar {c' h : ℕ} [NeZero c'] (j₂ : ℤ)
    {u₁ u₂ : ℕ} (hu₁ : Nat.Coprime u₁ c') :
    ∑ ψ : DirichletCharacter ℂ c', ψ u₁ * OmegaChar c' h j₂ ψ u₂ =
      Complex.exp (2 * Real.pi * Complex.I *
        ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((u₁ * u₂ : ℕ) : ℤ)) : ℂ) / (c' : ℂ)) := by
  unfold OmegaChar
  have hswap :
      ∑ ψ : DirichletCharacter ℂ c',
        ψ u₁ * ((1 / (Nat.totient c' : ℂ)) *
          ∑ x : (ZMod c')ˣ,
            starRingEnd ℂ (ψ (x : ZMod c')) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) /
                  (c' : ℂ))) =
      (1 / (Nat.totient c' : ℂ)) *
        ∑ x : (ZMod c')ˣ,
          (∑ ψ : DirichletCharacter ℂ c', ψ u₁ * starRingEnd ℂ (ψ (x : ZMod c'))) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) /
                (c' : ℂ)) := by
    calc ∑ ψ : DirichletCharacter ℂ c',
            ψ u₁ * ((1 / (Nat.totient c' : ℂ)) *
              ∑ x : (ZMod c')ˣ,
                starRingEnd ℂ (ψ (x : ZMod c')) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) /
                      (c' : ℂ)))
        = ∑ ψ : DirichletCharacter ℂ c',
            (1 / (Nat.totient c' : ℂ)) *
              ∑ x : (ZMod c')ˣ,
                (ψ u₁ * starRingEnd ℂ (ψ (x : ZMod c'))) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) /
                      (c' : ℂ)) := by
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [← mul_assoc, mul_comm (ψ u₁), mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
      _ = (1 / (Nat.totient c' : ℂ)) *
            ∑ ψ : DirichletCharacter ℂ c',
              ∑ x : (ZMod c')ˣ,
                (ψ u₁ * starRingEnd ℂ (ψ (x : ZMod c'))) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) /
                      (c' : ℂ)) := (Finset.mul_sum _ _ _).symm
      _ = (1 / (Nat.totient c' : ℂ)) *
            ∑ x : (ZMod c')ˣ,
              (∑ ψ : DirichletCharacter ℂ c', ψ u₁ * starRingEnd ℂ (ψ (x : ZMod c'))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((x : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) /
                    (c' : ℂ)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
  rw [hswap, sum_units_char_eval hu₁]
  have hcast1 : ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) *
      (((ZMod.unitOfCoprime u₁ hu₁ : (ZMod c')ˣ) : ZMod c').val : ℤ) * (u₂ : ℤ) : ℤ) : ℂ) =
      ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) *
        (((ZMod.unitOfCoprime u₁ hu₁ : (ZMod c')ˣ) : ZMod c').val : ℤ) * (u₂ : ℤ)) : ℂ) := by
    push_cast; rfl
  have hcast2 : ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((u₁ * u₂ : ℕ) : ℤ) : ℤ) : ℂ) =
      ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((u₁ * u₂ : ℕ) : ℤ)) : ℂ) := by
    push_cast; rfl
  rw [← hcast1, ← hcast2]
  apply cexp_two_pi_I_div_eq_of_zmod_eq
  have hval : ((((ZMod.unitOfCoprime u₁ hu₁ : (ZMod c')ˣ) : ZMod c').val : ℕ) : ZMod c') =
      (u₁ : ZMod c') := by
    rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
  push_cast
  rw [hval]
  ring

private lemma zmod_mul_kernel_iff {c h U V : ℕ} [NeZero c] [NeZero h]
    (hVc : Nat.Coprime V c) (r : ZMod c) :
    (U : ZMod (c * h)) = (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) ↔
      ∃ (_ : (h : ℤ) ∣ (U : ℤ) - (V : ℤ)),
        r = ((((U : ℤ) - (V : ℤ)) / (h : ℤ) : ℤ) : ZMod c) * (V : ZMod c)⁻¹ := by
  have hVu : IsUnit (V : ZMod c) := (ZMod.isUnit_iff_coprime V c).mpr hVc
  have hh0 : (h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne h)
  have hcong_iff :
      (U : ZMod (c * h)) = (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) ↔
        (c : ℤ) * (h : ℤ) ∣ ((U : ℤ) - (V : ℤ)) - (h : ℤ) * ((r.val : ℤ) * (V : ℤ)) := by
    have h1 : (U : ZMod (c * h)) = ((U : ℤ) : ZMod (c * h)) := by simp
    have h2 : (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) =
        (((V : ℤ) + (h : ℤ) * ((r.val : ℤ) * (V : ℤ)) : ℤ) : ZMod (c * h)) := by
      push_cast
      ring
    rw [h1, h2, ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hsub : ((V : ℤ) + (h : ℤ) * ((r.val : ℤ) * (V : ℤ))) - (U : ℤ) =
        -(((U : ℤ) - (V : ℤ)) - (h : ℤ) * ((r.val : ℤ) * (V : ℤ))) := by ring
    rw [hsub, dvd_neg, Nat.cast_mul]
  rw [hcong_iff]
  constructor
  · intro hdvd
    have hhdvd_diff : (h : ℤ) ∣ ((U : ℤ) - (V : ℤ)) - (h : ℤ) * ((r.val : ℤ) * (V : ℤ)) :=
      dvd_trans (dvd_mul_left (h : ℤ) (c : ℤ)) hdvd
    have hhdvd : (h : ℤ) ∣ (U : ℤ) - (V : ℤ) := by
      have hterm : (h : ℤ) ∣ (h : ℤ) * ((r.val : ℤ) * (V : ℤ)) := dvd_mul_right _ _
      have := dvd_add hhdvd_diff hterm
      simpa using this
    refine ⟨hhdvd, ?_⟩
    set m : ℤ := ((U : ℤ) - (V : ℤ)) / (h : ℤ)
    have hm : (h : ℤ) * m = (U : ℤ) - (V : ℤ) := Int.mul_ediv_cancel' hhdvd
    have hcdvd : (c : ℤ) ∣ m - (r.val : ℤ) * (V : ℤ) := by
      have hdvd' : (h : ℤ) * (c : ℤ) ∣ (h : ℤ) * (m - (r.val : ℤ) * (V : ℤ)) := by
        have hrew : (h : ℤ) * (m - (r.val : ℤ) * (V : ℤ)) =
            ((U : ℤ) - (V : ℤ)) - (h : ℤ) * ((r.val : ℤ) * (V : ℤ)) := by
          rw [mul_sub, hm]
        rw [hrew, mul_comm (h : ℤ) (c : ℤ)]
        exact hdvd
      exact (mul_dvd_mul_iff_left hh0).mp hdvd'
    have hzm : (((r.val : ℤ) * (V : ℤ) : ℤ) : ZMod c) = (m : ZMod c) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub ((r.val : ℤ) * (V : ℤ)) m c).mpr hcdvd
    have hrV : r * (V : ZMod c) = (m : ZMod c) := by
      simpa [ZMod.natCast_zmod_val] using hzm
    have hVinv : (V : ZMod c) * (V : ZMod c)⁻¹ = 1 := by
      rw [mul_comm]
      exact (ZMod.inv_mul_eq_one_of_isUnit hVu (V : ZMod c)).mpr rfl
    calc r = r * ((V : ZMod c) * (V : ZMod c)⁻¹) := by rw [hVinv, mul_one]
      _ = (r * (V : ZMod c)) * (V : ZMod c)⁻¹ := by ring
      _ = (m : ZMod c) * (V : ZMod c)⁻¹ := by rw [hrV]
  · rintro ⟨hhdvd, hr⟩
    set m : ℤ := ((U : ℤ) - (V : ℤ)) / (h : ℤ)
    have hm : (h : ℤ) * m = (U : ℤ) - (V : ℤ) := Int.mul_ediv_cancel' hhdvd
    have hVinv : (V : ZMod c)⁻¹ * (V : ZMod c) = 1 :=
      (ZMod.inv_mul_eq_one_of_isUnit hVu (V : ZMod c)).mpr rfl
    have hrV : r * (V : ZMod c) = (m : ZMod c) := by
      rw [hr, mul_assoc, hVinv, mul_one]
    have hzm : (((r.val : ℤ) * (V : ℤ) : ℤ) : ZMod c) = (m : ZMod c) := by
      simpa [ZMod.natCast_zmod_val] using hrV
    have hcdvd : (c : ℤ) ∣ m - (r.val : ℤ) * (V : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub ((r.val : ℤ) * (V : ℤ)) m c).mp hzm
    have hrew : ((U : ℤ) - (V : ℤ)) - (h : ℤ) * ((r.val : ℤ) * (V : ℤ)) =
        (h : ℤ) * (m - (r.val : ℤ) * (V : ℤ)) := by
      rw [mul_sub, hm]
    rw [hrew, mul_comm (c : ℤ) (h : ℤ)]
    exact mul_dvd_mul_left (h : ℤ) hcdvd

/-- **Lemma 5.1 (Exact Character Expansion)** for `rad(c) ∣ h` and `Nat.Coprime c' h`. -/
theorem exact_char_expansion {h c c' : ℕ} [NeZero h] [NeZero c] [NeZero c']
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ h)
    (hc'h : Nat.Coprime c' h)
    (j₁ j₂ : ℤ)
    {u₁ u₂ v₁ v₂ U V : ℕ} (hU : U = u₁ * u₂) (hV : V = v₁ * v₂)
    (hUVh : Nat.Coprime (U * V) h)
    (huvc' : Nat.Coprime (u₁ * v₁) c') :
    (if (h : ℤ) ∣ (U : ℤ) - (V : ℤ) then
        Complex.exp (2 * Real.pi * Complex.I *
          ((((U : ℤ) - (V : ℤ)) / (h : ℤ) : ℤ) : ℂ) *
            ((j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ)))
      else 0) =
      (1 / (Nat.totient (c * h) : ℂ)) *
        ∑ χ : DirichletCharacter ℂ (c * h),
          ∑ η : DirichletCharacter ℂ c,
            ∑ ψ₁ : DirichletCharacter ℂ c',
              ∑ ψ₂ : DirichletCharacter ℂ c',
                C_coeff c h j₁ χ η * χ U * ψ₁ u₁ * OmegaChar c' h j₂ ψ₁ u₂ *
                  starRingEnd ℂ ((χ * DirichletCharacter.changeLevel (dvd_mul_right c h) η⁻¹) V *
                    ψ₂ v₁ * OmegaChar c' h j₂ ψ₂ v₂) := by
  have : NeZero (c * h) := ⟨Nat.mul_ne_zero (NeZero.ne c) (NeZero.ne h)⟩
  have hUh : Nat.Coprime U h := (Nat.coprime_mul_iff_left.mp hUVh).1
  have hVh : Nat.Coprime V h := (Nat.coprime_mul_iff_left.mp hUVh).2
  have hUc : Nat.Coprime U c := coprime_of_rad_dvd hrad hUh
  have hVc : Nat.Coprime V c := coprime_of_rad_dvd hrad hVh
  have hUch : Nat.Coprime U (c * h) := hUc.mul_right hUh
  have hVch : Nat.Coprime V (c * h) := hVc.mul_right hVh
  have hu₁c' : Nat.Coprime u₁ c' := (Nat.coprime_mul_iff_left.mp huvc').1
  have hv₁c' : Nat.Coprime v₁ c' := (Nat.coprime_mul_iff_left.mp huvc').2
  -- Step 1: Factor the RHS into the `(χ, η)` block times the `ψ₁` block times the `ψ₂` block.
  have hV_change : ∀ (χ : DirichletCharacter ℂ (c * h)) (η : DirichletCharacter ℂ c),
      starRingEnd ℂ ((χ * DirichletCharacter.changeLevel (dvd_mul_right c h) η⁻¹) V) =
        starRingEnd ℂ (χ V) * η V := by
    intro χ η
    rw [MulChar.mul_apply, map_mul]
    congr 1
    have hVcopZ : IsCoprime (V : ℤ) (c * h : ℕ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hVch
    have hcl : (DirichletCharacter.changeLevel (dvd_mul_right c h) η⁻¹) (V : ZMod (c * h)) =
        η⁻¹ (V : ZMod c) := by
      have := DirichletCharacter.changeLevel_eq_cast_of_dvd' η⁻¹ (dvd_mul_right c h) hVcopZ
      simpa using this
    rw [hcl, ← MulChar.star_apply', RCLike.star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  set S_ch : ℂ :=
    (1 / (Nat.totient (c * h) : ℂ)) *
      ∑ χ : DirichletCharacter ℂ (c * h),
        ∑ η : DirichletCharacter ℂ c,
          C_coeff c h j₁ χ η * χ U * starRingEnd ℂ (χ V) * η V
  set S_psi1 : ℂ := ∑ ψ₁ : DirichletCharacter ℂ c', ψ₁ u₁ * OmegaChar c' h j₂ ψ₁ u₂
  set S_psi2 : ℂ := ∑ ψ₂ : DirichletCharacter ℂ c', ψ₂ v₁ * OmegaChar c' h j₂ ψ₂ v₂
  have hrhs_factor :
      (1 / (Nat.totient (c * h) : ℂ)) *
        ∑ χ : DirichletCharacter ℂ (c * h),
          ∑ η : DirichletCharacter ℂ c,
            ∑ ψ₁ : DirichletCharacter ℂ c',
              ∑ ψ₂ : DirichletCharacter ℂ c',
                C_coeff c h j₁ χ η * χ U * ψ₁ u₁ * OmegaChar c' h j₂ ψ₁ u₂ *
                  starRingEnd ℂ ((χ * DirichletCharacter.changeLevel (dvd_mul_right c h) η⁻¹) V *
                    ψ₂ v₁ * OmegaChar c' h j₂ ψ₂ v₂) =
      S_ch * S_psi1 * starRingEnd ℂ S_psi2 := by
    dsimp only [S_ch, S_psi1, S_psi2]
    rw [map_sum, mul_assoc (1 / (Nat.totient (c * h) : ℂ)),
      mul_assoc (1 / (Nat.totient (c * h) : ℂ))]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.mul_sum (s := Finset.univ)
      (f := fun ψ₁ : DirichletCharacter ℂ c' => ψ₁ u₁ * OmegaChar c' h j₂ ψ₁ u₂), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₂ _ => ?_
    rw [map_mul, map_mul, map_mul, hV_change χ η]
    ring
  rw [hrhs_factor]
  -- Step 2: Evaluate `S_psi1` and `starRingEnd ℂ S_psi2`.
  have hS_psi1 : S_psi1 =
      Complex.exp (2 * Real.pi * Complex.I *
        ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * (U : ℤ)) : ℂ) / (c' : ℂ)) := by
    dsimp only [S_psi1]
    rw [sum_psi_mul_OmegaChar j₂ hu₁c', ← hU]
  have hS_psi2 : starRingEnd ℂ S_psi2 =
      Complex.exp (-(2 * Real.pi * Complex.I *
        ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * (V : ℤ)) : ℂ) / (c' : ℂ))) := by
    dsimp only [S_psi2]
    rw [sum_psi_mul_OmegaChar j₂ hv₁c', ← hV, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_intCast,
      map_ofNat]
    ring
  -- Step 3: Evaluate `S_ch` via character orthogonality on `(ZMod c)ˣ` and `(ZMod (c * h))ˣ`.
  have htot_ch0 : (Nat.totient (c * h) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (c * h)))).ne'
  have hS_ch : S_ch =
      ∑ r : ZMod c,
        if (U : ZMod (c * h)) =
            (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) then
          Complex.exp (2 * Real.pi * Complex.I * ((j₁ * (r.val : ℤ) * (V : ℤ)) : ℂ) / (c : ℂ))
        else 0 := by
    dsimp only [S_ch]
    unfold C_coeff
    have hstep1 :
        ∑ χ : DirichletCharacter ℂ (c * h),
          ∑ η : DirichletCharacter ℂ c,
            (∑ r : ZMod c,
              starRingEnd ℂ (χ (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h)))) *
                ((1 / (Nat.totient c : ℂ)) *
                  ∑ v : (ZMod c)ˣ,
                    starRingEnd ℂ (η (v : ZMod c)) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)))) *
              χ U * starRingEnd ℂ (χ V) * η V =
        ∑ r : ZMod c,
          (∑ χ : DirichletCharacter ℂ (c * h),
            χ U * starRingEnd ℂ (χ ((V * (1 + h * r.val) : ℕ) : ZMod (c * h)))) *
            ((1 / (Nat.totient c : ℂ)) *
              ∑ v : (ZMod c)ˣ,
                (∑ η : DirichletCharacter ℂ c, η V * starRingEnd ℂ (η (v : ZMod c))) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))) := by
      have hterm_r : ∀ (χ : DirichletCharacter ℂ (c * h)) (r : ZMod c),
          starRingEnd ℂ (χ (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h)))) *
              (χ U * starRingEnd ℂ (χ V)) =
            χ U * starRingEnd ℂ (χ ((V * (1 + h * r.val) : ℕ) : ZMod (c * h))) := by
        intro χ r
        have hcast : ((V * (1 + h * r.val) : ℕ) : ZMod (c * h)) =
            (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) := by
          push_cast; rfl
        rw [hcast, map_mul, map_mul]
        ring
      have hη_swap : ∀ (r : ZMod c),
          ∑ η : DirichletCharacter ℂ c,
            ((1 / (Nat.totient c : ℂ)) *
              ∑ v : (ZMod c)ˣ,
                starRingEnd ℂ (η (v : ZMod c)) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))) * η V =
          (1 / (Nat.totient c : ℂ)) *
            ∑ v : (ZMod c)ˣ,
              (∑ η : DirichletCharacter ℂ c, η V * starRingEnd ℂ (η (v : ZMod c))) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)) := by
        intro r
        calc ∑ η : DirichletCharacter ℂ c,
                ((1 / (Nat.totient c : ℂ)) *
                  ∑ v : (ZMod c)ˣ,
                    starRingEnd ℂ (η (v : ZMod c)) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))) * η V
            = ∑ η : DirichletCharacter ℂ c,
                (1 / (Nat.totient c : ℂ)) *
                  ∑ v : (ZMod c)ˣ,
                    (η V * starRingEnd ℂ (η (v : ZMod c))) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)) := by
                refine Finset.sum_congr rfl fun η _ => ?_
                rw [mul_comm _ (η V), ← mul_assoc, mul_comm (η V), mul_assoc, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun v _ => ?_
                ring
          _ = (1 / (Nat.totient c : ℂ)) *
                ∑ η : DirichletCharacter ℂ c,
                  ∑ v : (ZMod c)ˣ,
                    (η V * starRingEnd ℂ (η (v : ZMod c))) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)) :=
                (Finset.mul_sum _ _ _).symm
          _ = (1 / (Nat.totient c : ℂ)) *
                ∑ v : (ZMod c)ˣ,
                  (∑ η : DirichletCharacter ℂ c, η V * starRingEnd ℂ (η (v : ZMod c))) *
                    Complex.exp (2 * Real.pi * Complex.I *
                      ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)) := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_mul]
      calc ∑ χ : DirichletCharacter ℂ (c * h),
              ∑ η : DirichletCharacter ℂ c,
                (∑ r : ZMod c,
                  starRingEnd ℂ (χ (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h)))) *
                    ((1 / (Nat.totient c : ℂ)) *
                      ∑ v : (ZMod c)ˣ,
                        starRingEnd ℂ (η (v : ZMod c)) *
                          Complex.exp (2 * Real.pi * Complex.I *
                            ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ)))) *
                  χ U * starRingEnd ℂ (χ V) * η V
          = ∑ χ : DirichletCharacter ℂ (c * h),
              ∑ η : DirichletCharacter ℂ c,
                ∑ r : ZMod c,
                  (χ U * starRingEnd ℂ (χ ((V * (1 + h * r.val) : ℕ) : ZMod (c * h)))) *
                    (((1 / (Nat.totient c : ℂ)) *
                      ∑ v : (ZMod c)ˣ,
                        starRingEnd ℂ (η (v : ZMod c)) *
                          Complex.exp (2 * Real.pi * Complex.I *
                            ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))) * η V) := by
              refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun η _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← hterm_r χ r]
              ring
        _ = ∑ χ : DirichletCharacter ℂ (c * h),
              ∑ r : ZMod c,
                (χ U * starRingEnd ℂ (χ ((V * (1 + h * r.val) : ℕ) : ZMod (c * h)))) *
                  ((1 / (Nat.totient c : ℂ)) *
                    ∑ v : (ZMod c)ˣ,
                      (∑ η : DirichletCharacter ℂ c, η V * starRingEnd ℂ (η (v : ZMod c))) *
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.mul_sum, hη_swap r]
        _ = ∑ r : ZMod c,
              (∑ χ : DirichletCharacter ℂ (c * h),
                χ U * starRingEnd ℂ (χ ((V * (1 + h * r.val) : ℕ) : ZMod (c * h)))) *
                ((1 / (Nat.totient c : ℂ)) *
                  ∑ v : (ZMod c)ˣ,
                    (∑ η : DirichletCharacter ℂ c, η V * starRingEnd ℂ (η (v : ZMod c))) *
                      Complex.exp (2 * Real.pi * Complex.I *
                        ((j₁ * (r.val : ℤ) * ((v : ZMod c).val : ℤ)) : ℂ) / (c : ℂ))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]
    rw [hstep1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_units_char_eval hVc]
    rw [dirichletChar_orthogonality U (V * (1 + h * r.val))]
    have hcop_rhs : Nat.Coprime (V * (1 + h * r.val)) (c * h) :=
      hVch.mul_left (coprime_one_add_mul_of_rad_dvd hrad r.val)
    have hcast_rhs : ((V * (1 + h * r.val) : ℕ) : ZMod (c * h)) =
        (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) := by
      push_cast; rfl
    rw [hcast_rhs]
    have hcond : (Nat.Coprime U (c * h) ∧ Nat.Coprime (V * (1 + h * r.val)) (c * h) ∧
        (U : ZMod (c * h)) =
          (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h)))) ↔
        (U : ZMod (c * h)) =
          (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) :=
      ⟨fun h => h.2.2, fun h => ⟨hUch, hcop_rhs, h⟩⟩
    simp only [hcond]
    split_ifs with hcong
    · have hcancel : (1 / (Nat.totient (c * h) : ℂ)) * ((Nat.totient (c * h) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((j₁ * (r.val : ℤ) * (((ZMod.unitOfCoprime V hVc : (ZMod c)ˣ) : ZMod c).val : ℤ)) : ℂ) /
              (c : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((j₁ * (r.val : ℤ) * (((ZMod.unitOfCoprime V hVc : (ZMod c)ˣ) : ZMod c).val : ℤ)) : ℂ) /
              (c : ℂ)) := by
        field_simp [htot_ch0]
      rw [hcancel]
      have hc1 : ((j₁ * (r.val : ℤ) *
          (((ZMod.unitOfCoprime V hVc : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℂ) =
          ((j₁ * (r.val : ℤ) *
            (((ZMod.unitOfCoprime V hVc : (ZMod c)ˣ) : ZMod c).val : ℤ)) : ℂ) := by
        push_cast; rfl
      have hc2 : ((j₁ * (r.val : ℤ) * (V : ℤ) : ℤ) : ℂ) =
          ((j₁ * (r.val : ℤ) * (V : ℤ)) : ℂ) := by
        push_cast; rfl
      rw [← hc1, ← hc2]
      apply cexp_two_pi_I_div_eq_of_zmod_eq
      have hval : ((((ZMod.unitOfCoprime V hVc : (ZMod c)ˣ) : ZMod c).val : ℕ) : ZMod c) =
          (V : ZMod c) := by
        rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
      push_cast
      rw [hval]
    · simp
  -- Step 4: Split on whether `(h : ℤ) ∣ (U : ℤ) - (V : ℤ)`.
  rw [hS_ch, hS_psi1, hS_psi2]
  by_cases hdvd : (h : ℤ) ∣ (U : ℤ) - (V : ℤ)
  · simp only [hdvd, ↓reduceIte]
    set m : ℤ := ((U : ℤ) - (V : ℤ)) / (h : ℤ)
    have hm : (h : ℤ) * m = (U : ℤ) - (V : ℤ) := Int.mul_ediv_cancel' hdvd
    set r₀ : ZMod c := (m : ZMod c) * (V : ZMod c)⁻¹
    have hsum_r :
        (∑ r : ZMod c,
          if (U : ZMod (c * h)) =
              (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) then
            Complex.exp (2 * Real.pi * Complex.I * ((j₁ * (r.val : ℤ) * (V : ℤ)) : ℂ) / (c : ℂ))
          else 0) =
        Complex.exp (2 * Real.pi * Complex.I * ((j₁ * (r₀.val : ℤ) * (V : ℤ)) : ℂ) / (c : ℂ)) := by
      rw [Finset.sum_eq_single r₀]
      · have hcond : (U : ZMod (c * h)) =
            (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r₀.val : ZMod (c * h))) :=
          (zmod_mul_kernel_iff hVc r₀).mpr ⟨hdvd, rfl⟩
        simp only [hcond, ↓reduceIte]
      · intro r _ hne
        have hnot : ¬ ((U : ZMod (c * h)) =
            (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h)))) := by
          intro hcong
          obtain ⟨_, hr⟩ := (zmod_mul_kernel_iff hVc r).mp hcong
          exact hne hr
        simp only [hnot, ↓reduceIte]
      · intro hnot
        exact absurd (Finset.mem_univ r₀) hnot
    rw [hsum_r]
    -- Simplify the `c`-exponential: `j₁ * r₀.val * V ≡ j₁ * m [ZMOD c]`.
    have hexp_c :
        Complex.exp (2 * Real.pi * Complex.I * ((j₁ * (r₀.val : ℤ) * (V : ℤ)) : ℂ) / (c : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((j₁ * m : ℤ) : ℂ) / (c : ℂ)) := by
      have hc1 : ((j₁ * (r₀.val : ℤ) * (V : ℤ) : ℤ) : ℂ) =
          ((j₁ * (r₀.val : ℤ) * (V : ℤ)) : ℂ) := by push_cast; rfl
      rw [← hc1]
      apply cexp_two_pi_I_div_eq_of_zmod_eq
      have hVu : IsUnit (V : ZMod c) := (ZMod.isUnit_iff_coprime V c).mpr hVc
      have hVinv : (V : ZMod c)⁻¹ * (V : ZMod c) = 1 :=
        (ZMod.inv_mul_eq_one_of_isUnit hVu (V : ZMod c)).mpr rfl
      have hr₀V : (r₀.val : ZMod c) * (V : ZMod c) = (m : ZMod c) := by
        rw [ZMod.natCast_zmod_val]
        dsimp only [r₀]
        rw [mul_assoc, hVinv, mul_one]
      push_cast
      rw [mul_assoc, hr₀V]
    -- Simplify the `c'`-exponential product: `j₂ * h⁻¹ * (U - V) ≡ j₂ * m [ZMOD c']`.
    have hexp_c' :
        Complex.exp (2 * Real.pi * Complex.I *
            ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * (U : ℤ)) : ℂ) / (c' : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * (V : ℤ)) : ℂ) / (c' : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * ((j₂ * m : ℤ) : ℂ) / (c' : ℂ)) := by
      rw [← Complex.exp_add]
      have harg :
          2 * Real.pi * Complex.I *
              ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * (U : ℤ)) : ℂ) / (c' : ℂ) +
            -(2 * Real.pi * Complex.I *
              ((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * (V : ℤ)) : ℂ) / (c' : ℂ)) =
          2 * Real.pi * Complex.I *
            (((j₂ * ((h : ZMod c')⁻¹.val : ℤ) * ((U : ℤ) - (V : ℤ)) : ℤ) : ℂ)) / (c' : ℂ) := by
        push_cast
        ring
      rw [harg]
      apply cexp_two_pi_I_div_eq_of_zmod_eq
      have hhu : IsUnit (h : ZMod c') := (ZMod.isUnit_iff_coprime h c').mpr hc'h.symm
      have hhinv : (h : ZMod c')⁻¹ * (h : ZMod c') = 1 :=
        (ZMod.inv_mul_eq_one_of_isUnit hhu (h : ZMod c')).mpr rfl
      rw [← hm]
      push_cast
      rw [ZMod.natCast_zmod_val]
      calc (j₂ : ZMod c') * (h : ZMod c')⁻¹ * ((h : ZMod c') * (m : ZMod c'))
          = (j₂ : ZMod c') * (((h : ZMod c')⁻¹ * (h : ZMod c')) * (m : ZMod c')) := by ring
        _ = (j₂ : ZMod c') * (m : ZMod c') := by rw [hhinv, one_mul]
    rw [hexp_c,
      mul_assoc (Complex.exp (2 * Real.pi * Complex.I * ((j₁ * m : ℤ) : ℂ) / (c : ℂ))),
      hexp_c', ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [hdvd, ↓reduceIte]
    have hzero :
        (∑ r : ZMod c,
          if (U : ZMod (c * h)) =
              (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h))) then
            Complex.exp (2 * Real.pi * Complex.I * ((j₁ * (r.val : ℤ) * (V : ℤ)) : ℂ) / (c : ℂ))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ ((U : ZMod (c * h)) =
          (V : ZMod (c * h)) * (1 + (h : ZMod (c * h)) * (r.val : ZMod (c * h)))) := by
        intro hcong
        exact hdvd ((zmod_mul_kernel_iff hVc r).mp hcong).1
      simp only [hnot, ↓reduceIte]
    rw [hzero, zero_mul, zero_mul]

/-- Wrapper form of Lemma 5.1 directly written in terms of `j / q = j₁ / c + j₂ / c'`. -/
theorem major_arc_char_expansion {h q c c' : ℕ} [NeZero h] [NeZero c] [NeZero c']
    (hq : q = c * c')
    (hrad : ∀ p, p.Prime → p ∣ c → p ∣ h)
    (hc'h : Nat.Coprime c' h)
    (j j₁ j₂ : ℤ)
    (hj : (j : ℂ) / (q : ℂ) = (j₁ : ℂ) / (c : ℂ) + (j₂ : ℂ) / (c' : ℂ))
    {u₁ u₂ v₁ v₂ U V : ℕ} (hU : U = u₁ * u₂) (hV : V = v₁ * v₂)
    (hUVh : Nat.Coprime (U * V) h)
    (huvc' : Nat.Coprime (u₁ * v₁) c') :
    (if (h : ℤ) ∣ (U : ℤ) - (V : ℤ) then
        Complex.exp (2 * Real.pi * Complex.I *
          ((((U : ℤ) - (V : ℤ)) / (h : ℤ) : ℤ) : ℂ) * ((j : ℂ) / (q : ℂ)))
      else 0) =
      (1 / (Nat.totient (c * h) : ℂ)) *
        ∑ χ : DirichletCharacter ℂ (c * h),
          ∑ η : DirichletCharacter ℂ c,
            ∑ ψ₁ : DirichletCharacter ℂ c',
              ∑ ψ₂ : DirichletCharacter ℂ c',
                C_coeff c h j₁ χ η * χ U * ψ₁ u₁ * OmegaChar c' h j₂ ψ₁ u₂ *
                  starRingEnd ℂ ((χ * DirichletCharacter.changeLevel (dvd_mul_right c h) η⁻¹) V *
                    ψ₂ v₁ * OmegaChar c' h j₂ ψ₂ v₂) := by
  let _ := hq
  rw [hj]
  exact exact_char_expansion hrad hc'h j₁ j₂ hU hV hUVh huvc'

/-! ### Section 2: Lemma 5.2 — Small-Value Region -/

/-- The dyadic Dirichlet polynomial `MN(χ, τ) = X⁻¹ ∑_{v ∈ (X, 4X]} c(v) χ(v) v^{i τ}`. -/
noncomputable def MN {Q : ℕ} (X : ℕ) (c_seq : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (τ : ℝ) : ℂ :=
  (1 / (X : ℂ)) * ∑ v ∈ Finset.Ioc X (4 * X), c_seq v * χ v * (v : ℂ) ^ (Complex.I * (τ : ℂ))

private lemma norm_natCast_cpow_I_mul {v : ℕ} (hv : 1 ≤ v) (τ : ℝ) :
    ‖(v : ℂ) ^ (Complex.I * (τ : ℂ))‖ = 1 := by
  have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hv0]
  have hlog : Complex.log (v : ℂ) = ((Real.log (v : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg v)]
  rw [hlog]
  have harg : ((Real.log (v : ℝ) : ℝ) : ℂ) * (Complex.I * (τ : ℂ)) =
      (((Real.log (v : ℝ) * τ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma continuous_MN {Q : ℕ} (X : ℕ) (c_seq : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) :
    Continuous (MN X c_seq χ) := by
  have heq : MN X c_seq χ = fun τ : ℝ =>
      (1 / (X : ℂ)) *
        ∑ v ∈ Finset.Ioc X (4 * X),
          c_seq v * χ v * Complex.exp (Complex.I * ((Real.log (v : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    ext τ
    unfold MN
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
    have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hv0]
    have hlog : Complex.log (v : ℂ) = ((Real.log (v : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg v)]
    rw [hlog]
    congr 2
    ring
  rw [heq]
  refine continuous_const.mul (continuous_finsetSum _ fun v _ => ?_)
  fun_prop

/-- Exact fixed-`τ` character-orthogonality mean-value bound for `MN` when `X ≤ Q`. -/
theorem sum_char_MN_sq_le {Q X : ℕ} [NeZero Q] (hX : 1 ≤ X) (hXQ : X ≤ Q)
    (c_seq : ℕ → ℂ) (τ : ℝ) :
    ∑ χ : DirichletCharacter ℂ Q, ‖MN X c_seq χ τ‖ ^ 2 ≤
      (5 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) * ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2 := by
  set S : Finset ℕ := Finset.Ioc X (4 * X)
  set a : ℕ → ℂ := fun v => c_seq v * (v : ℂ) ^ (Complex.I * (τ : ℂ))
  have ha_norm : ∀ v ∈ S, ‖a v‖ = ‖c_seq v‖ := by
    intro v hv
    have hv1 : 1 ≤ v := by have := (Finset.mem_Ioc.mp hv).1; omega
    dsimp only [a]
    rw [norm_mul, norm_natCast_cpow_I_mul hv1 τ, mul_one]
  -- Pull `(1 / X)^2` out of each term.
  have hMN_norm : ∀ χ : DirichletCharacter ℂ Q,
      ‖MN X c_seq χ τ‖ ^ 2 = (1 / (X : ℝ) ^ 2) * ‖∑ v ∈ S, a v * χ v‖ ^ 2 := by
    intro χ
    unfold MN
    have hsum_eq : ∑ v ∈ S, c_seq v * χ v * (v : ℂ) ^ (Complex.I * (τ : ℂ)) =
        ∑ v ∈ S, a v * χ v :=
      Finset.sum_congr rfl fun v _ => by dsimp only [a]; ring
    rw [hsum_eq, norm_mul, one_div, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, one_div]
  simp_rw [hMN_norm, ← Finset.mul_sum]
  -- Bound `∑ χ, ‖∑ v ∈ S, a v * χ v‖ ^ 2 ≤ 5 * φ(Q) * ∑ v ∈ S, ‖c_seq v‖ ^ 2`.
  have hmain : ∑ χ : DirichletCharacter ℂ Q, ‖∑ v ∈ S, a v * χ v‖ ^ 2 ≤
      5 * (Nat.totient Q : ℝ) * ∑ v ∈ S, ‖c_seq v‖ ^ 2 := by
    have hexpand : ∑ χ : DirichletCharacter ℂ Q, ‖∑ v ∈ S, a v * χ v‖ ^ 2 =
        (∑ v ∈ S, ∑ v' ∈ S,
          (a v * starRingEnd ℂ (a v')) *
            (∑ χ : DirichletCharacter ℂ Q, χ v * starRingEnd ℂ (χ v'))).re := by
      have hre_each : ∀ χ : DirichletCharacter ℂ Q,
          ‖∑ v ∈ S, a v * χ v‖ ^ 2 =
            (∑ v ∈ S, ∑ v' ∈ S, (a v * starRingEnd ℂ (a v')) * (χ v * starRingEnd ℂ (χ v'))).re := by
        intro χ
        have hsq : ((‖∑ v ∈ S, a v * χ v‖ ^ 2 : ℝ) : ℂ) =
            (∑ v ∈ S, a v * χ v) * starRingEnd ℂ (∑ v ∈ S, a v * χ v) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        have hre : ‖∑ v ∈ S, a v * χ v‖ ^ 2 =
            ((∑ v ∈ S, a v * χ v) * starRingEnd ℂ (∑ v ∈ S, a v * χ v)).re := by
          rw [← hsq, Complex.ofReal_re]
        rw [hre]
        congr 1
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [map_mul]
        ring
      simp_rw [hre_each]
      rw [← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ => ?_
      rw [Finset.mul_sum]
    rw [hexpand]
    simp_rw [dirichletChar_orthogonality]
    rw [Complex.re_sum]
    have hre_bound : ∀ v ∈ S,
        (∑ v' ∈ S,
          (a v * starRingEnd ℂ (a v')) *
            (if Nat.Coprime v Q ∧ Nat.Coprime v' Q ∧ (v : ZMod Q) = (v' : ZMod Q) then
              (Nat.totient Q : ℂ) else 0)).re ≤
        ∑ v' ∈ S,
          ((‖a v‖ ^ 2 + ‖a v'‖ ^ 2) / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) := by
      intro v _
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun v' _ => ?_
      have htotnn : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := Nat.cast_nonneg _
      have ham : (a v * starRingEnd ℂ (a v')).re ≤ (‖a v‖ ^ 2 + ‖a v'‖ ^ 2) / 2 := by
        have h1 : (a v * starRingEnd ℂ (a v')).re ≤ ‖a v * starRingEnd ℂ (a v')‖ :=
          Complex.re_le_norm _
        rw [norm_mul, Complex.norm_conj] at h1
        nlinarith [sq_nonneg (‖a v‖ - ‖a v'‖)]
      split_ifs with h1 h2 h2
      · have hre_mul : ((a v * starRingEnd ℂ (a v')) * (Nat.totient Q : ℂ)).re =
            (a v * starRingEnd ℂ (a v')).re * (Nat.totient Q : ℝ) := by
          simp [Complex.mul_re]
        rw [hre_mul]
        exact mul_le_mul_of_nonneg_right ham htotnn
      · exact absurd h1.2.2 h2
      · simp only [mul_zero, Complex.zero_re]
        positivity
      · simp only [mul_zero, Complex.zero_re, le_refl]
    have hsymm :
        ∑ v ∈ S, ∑ v' ∈ S,
          ((‖a v‖ ^ 2 + ‖a v'‖ ^ 2) / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) =
        ∑ v ∈ S, ‖a v‖ ^ 2 *
          ((Nat.totient Q : ℝ) *
            ((S.filter (fun v' : ℕ => (v : ZMod Q) = (v' : ZMod Q))).card : ℝ)) := by
      have hsplit : ∀ v v' : ℕ,
          ((‖a v‖ ^ 2 + ‖a v'‖ ^ 2) / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) =
          (‖a v‖ ^ 2 / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) +
          (‖a v'‖ ^ 2 / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) := by
        intro v v'; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsecond :
          ∑ v ∈ S, ∑ v' ∈ S,
            (‖a v'‖ ^ 2 / 2) *
              (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) =
          ∑ v ∈ S, ∑ v' ∈ S,
            (‖a v‖ ^ 2 / 2) *
              (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
        by_cases h : (v : ZMod Q) = (v' : ZMod Q)
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_add_distrib]
      have hdouble : ∀ v' : ℕ,
          (‖a v‖ ^ 2 / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) +
          (‖a v‖ ^ 2 / 2) *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) =
          ‖a v‖ ^ 2 *
            (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) := by
        intro v'; ring
      simp_rw [hdouble]
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    -- Each residue class mod `Q` meets `(X, 4X]` in at most `5` elements when `X ≤ Q`.
    have hcard_le : ∀ v ∈ S,
        (S.filter (fun v' : ℕ => (v : ZMod Q) = (v' : ZMod Q))).card ≤ 5 := by
      intro v _
      set F := S.filter (fun v' : ℕ => (v : ZMod Q) = (v' : ZMod Q))
      have hinj : Set.InjOn (fun v' => v' / Q) (↑F : Set ℕ) := by
        intro v₁ hv₁ v₂ hv₂ hdiv
        simp only [Finset.mem_coe, F, Finset.mem_filter] at hv₁ hv₂
        have hmod : v₁ ≡ v₂ [MOD Q] :=
          (ZMod.natCast_eq_natCast_iff v₁ v₂ Q).mp (hv₁.2.symm.trans hv₂.2)
        have hrem : v₁ % Q = v₂ % Q := hmod
        dsimp only at hdiv
        rw [← Nat.div_add_mod v₁ Q, ← Nat.div_add_mod v₂ Q, hdiv, hrem]
      have hmaps : F.image (fun v' => v' / Q) ⊆ Finset.range 5 := by
        intro k hk
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hk
        simp only [F, S, Finset.mem_filter, Finset.mem_Ioc] at hv'
        rw [Finset.mem_range]
        have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
        have hv'le : v' < 5 * Q := by omega
        exact (Nat.div_lt_iff_lt_mul hQpos).mpr hv'le
      calc F.card = (F.image (fun v' => v' / Q)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 5).card := Finset.card_le_card hmaps
        _ = 5 := Finset.card_range 5
    calc ∑ v ∈ S,
            (∑ v' ∈ S,
              (a v * starRingEnd ℂ (a v')) *
                (if Nat.Coprime v Q ∧ Nat.Coprime v' Q ∧ (v : ZMod Q) = (v' : ZMod Q) then
                  (Nat.totient Q : ℂ) else 0)).re
        ≤ ∑ v ∈ S, ∑ v' ∈ S,
            ((‖a v‖ ^ 2 + ‖a v'‖ ^ 2) / 2) *
              (if (v : ZMod Q) = (v' : ZMod Q) then (Nat.totient Q : ℝ) else 0) :=
          Finset.sum_le_sum hre_bound
      _ = ∑ v ∈ S, ‖a v‖ ^ 2 *
            ((Nat.totient Q : ℝ) *
              ((S.filter (fun v' : ℕ => (v : ZMod Q) = (v' : ZMod Q))).card : ℝ)) := hsymm
      _ ≤ ∑ v ∈ S, ‖a v‖ ^ 2 * ((Nat.totient Q : ℝ) * 5) := by
            refine Finset.sum_le_sum fun v hv => ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard_le v hv)) (Nat.cast_nonneg _))
              (sq_nonneg _)
      _ = 5 * (Nat.totient Q : ℝ) * ∑ v ∈ S, ‖a v‖ ^ 2 := by
            rw [← Finset.sum_mul]; ring
      _ = 5 * (Nat.totient Q : ℝ) * ∑ v ∈ S, ‖c_seq v‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun v hv => by rw [ha_norm v hv]
  calc (1 / (X : ℝ) ^ 2) * ∑ χ : DirichletCharacter ℂ Q, ‖∑ v ∈ S, a v * χ v‖ ^ 2
      ≤ (1 / (X : ℝ) ^ 2) * (5 * (Nat.totient Q : ℝ) * ∑ v ∈ S, ‖c_seq v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (5 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) * ∑ v ∈ S, ‖c_seq v‖ ^ 2 := by ring

/-- Small-value integral bound in terms of `∑_{v ∈ (X, 4X]} ‖c_seq v‖²`. -/
theorem major_arc_small_values_raw {Q X : ℕ} [NeZero Q] (hX : 1 ≤ X) (hXQ : X ≤ Q)
    {T_int : ℝ} (hT : 0 ≤ T_int) (δ_s u : ℝ)
    (c_seq : ℕ → ℂ) (P_tilde_fn : DirichletCharacter ℂ Q → ℝ → ℂ)
    (hP_meas : ∀ χ, Measurable (P_tilde_fn χ)) :
    ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ in (-T_int)..T_int,
          (if ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s then
            ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2
          else 0) ≤
      (10 * T_int * δ_s ^ 2 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
        ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2 := by
  have hT_le : -T_int ≤ T_int := by linarith
  have hdom_cont : ∀ χ : DirichletCharacter ℂ Q,
      Continuous (fun τ : ℝ => δ_s ^ 2 * ‖MN X c_seq χ τ‖ ^ 2) := fun χ =>
    continuous_const.mul ((continuous_MN X c_seq χ).norm.pow 2)
  have hstep1 :
      ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int,
            (if ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s then
              ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2
            else 0) ≤
        ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int, δ_s ^ 2 * ‖MN X c_seq χ τ‖ ^ 2 := by
    refine Finset.sum_le_sum fun χ _ => ?_
    set f : ℝ → ℝ := fun τ =>
      if ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s then ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2 else 0
    have hf_le : ∀ τ : ℝ, f τ ≤ δ_s ^ 2 * ‖MN X c_seq χ τ‖ ^ 2 := by
      intro τ
      dsimp only [f]
      split_ifs with hle
      · rw [norm_mul, mul_pow]
        have hsq : ‖P_tilde_fn χ (τ + u)‖ ^ 2 ≤ δ_s ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · positivity
    have hf_nn : ∀ τ : ℝ, 0 ≤ f τ := by
      intro τ
      dsimp only [f]
      split_ifs <;> positivity
    have hf_meas : Measurable f := by
      have hP_shift : Measurable (fun τ : ℝ => P_tilde_fn χ (τ + u)) :=
        (hP_meas χ).comp (measurable_id.add measurable_const)
      have hset : MeasurableSet {τ : ℝ | ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s} :=
        measurableSet_le hP_shift.norm measurable_const
      have hbody : Measurable (fun τ : ℝ => ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2) :=
        ((hP_shift.mul (continuous_MN X c_seq χ).measurable).norm).pow_const 2
      exact Measurable.ite hset hbody measurable_const
    have hf_int : IntervalIntegrable f volume (-T_int) T_int := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_le]
      refine ((hdom_cont χ).integrableOn_Ioc).mono' hf_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun τ => ?_)
      rw [Real.norm_of_nonneg (hf_nn τ)]
      exact hf_le τ
    exact intervalIntegral.integral_mono_on hT_le hf_int ((hdom_cont χ).intervalIntegrable _ _)
      (fun τ _ => hf_le τ)
  have hstep2 :
      ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int, δ_s ^ 2 * ‖MN X c_seq χ τ‖ ^ 2 =
        ∫ τ in (-T_int)..T_int,
          δ_s ^ 2 * ∑ χ : DirichletCharacter ℂ Q, ‖MN X c_seq χ τ‖ ^ 2 := by
    rw [← intervalIntegral.integral_finsetSum (fun χ _ => (hdom_cont χ).intervalIntegrable _ _)]
    congr 1
    ext τ
    rw [Finset.mul_sum]
  have hstep3 :
      ∫ τ in (-T_int)..T_int,
          δ_s ^ 2 * ∑ χ : DirichletCharacter ℂ Q, ‖MN X c_seq χ τ‖ ^ 2 ≤
        ∫ _τ in (-T_int)..T_int,
          δ_s ^ 2 * ((5 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
            ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2) := by
    have hcont_sum : Continuous (fun τ : ℝ =>
        δ_s ^ 2 * ∑ χ : DirichletCharacter ℂ Q, ‖MN X c_seq χ τ‖ ^ 2) :=
      continuous_const.mul (continuous_finsetSum _ fun χ _ => (continuous_MN X c_seq χ).norm.pow 2)
    refine intervalIntegral.integral_mono_on hT_le (hcont_sum.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun τ _ => ?_
    exact mul_le_mul_of_nonneg_left (sum_char_MN_sq_le hX hXQ c_seq τ) (sq_nonneg δ_s)
  have hconst_int :
      ∫ _τ in (-T_int)..T_int,
          δ_s ^ 2 * ((5 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
            ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2) =
        (10 * T_int * δ_s ^ 2 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
          ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  calc ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int,
            (if ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s then
              ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2
            else 0)
      ≤ ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int, δ_s ^ 2 * ‖MN X c_seq χ τ‖ ^ 2 := hstep1
    _ = ∫ τ in (-T_int)..T_int,
          δ_s ^ 2 * ∑ χ : DirichletCharacter ℂ Q, ‖MN X c_seq χ τ‖ ^ 2 := hstep2
    _ ≤ ∫ _τ in (-T_int)..T_int,
          δ_s ^ 2 * ((5 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
            ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2) := hstep3
    _ = (10 * T_int * δ_s ^ 2 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
          ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2 := hconst_int

private lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
          (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]
        ring
      rw [hsub] at hlog
      linarith [ih hm1]

private lemma sum_divisors_sq_le_nat (M : ℕ) :
    ∑ v ∈ Finset.Icc 1 M, v.divisors.card ^ 2 ≤
      ∑ g ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, M / (g * a * b) := by
  let A : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 M).sigma fun v => v.divisors ×ˢ v.divisors
  let B : Finset (Σ _ : ℕ × ℕ × ℕ, ℕ) :=
    (Finset.Icc 1 M ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).sigma fun t =>
      Finset.Icc 1 (M / (t.1 * t.2.1 * t.2.2))
  have hA_card : A.card = ∑ v ∈ Finset.Icc 1 M, v.divisors.card ^ 2 := by
    simp only [A, Finset.card_sigma, Finset.card_product, sq]
  have hB_card : B.card =
      ∑ g ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M, M / (g * a * b) := by
    simp only [B, Finset.card_sigma, Nat.card_Icc, Nat.add_sub_cancel,
      Finset.sum_product]
  rw [← hA_card, ← hB_card]
  let f : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ × ℕ × ℕ, ℕ) := fun x =>
    ⟨(Nat.gcd x.2.1 x.2.2, x.2.1 / Nat.gcd x.2.1 x.2.2, x.2.2 / Nat.gcd x.2.1 x.2.2),
      x.1 / Nat.lcm x.2.1 x.2.2⟩
  have hmul_lcm : ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ →
      Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) = Nat.lcm d₁ d₂ := by
    intro d₁ d₂ hd₁ hd₂
    set g := Nat.gcd d₁ d₂
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁
    have hga : g * (d₁ / g) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have hgb : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (g * (d₁ / g) * (d₂ / g))
        = (g * (d₁ / g)) * (g * (d₂ / g)) := by ring
      _ = d₁ * d₂ := by rw [hga, hgb]
      _ = g * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, A, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      Nat.mem_divisors] at hx
    rcases x with ⟨v, d₁, d₂⟩
    simp only at hx
    rcases hx with ⟨⟨hv1, hvM⟩, ⟨hd₁v, _⟩, ⟨hd₂v, _⟩⟩
    have hv_pos : 0 < v := by omega
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁v hv_pos
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂v hv_pos
    have hd₁_le : d₁ ≤ M := (Nat.le_of_dvd hv_pos hd₁v).trans hvM
    have hd₂_le : d₂ ≤ M := (Nat.le_of_dvd hv_pos hd₂v).trans hvM
    set g := Nat.gcd d₁ d₂
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
    have hg_le : g ≤ M := (Nat.gcd_le_left d₂ hd₁_pos).trans hd₁_le
    have ha_pos : 0 < d₁ / g :=
      Nat.div_pos (Nat.le_of_dvd hd₁_pos (Nat.gcd_dvd_left d₁ d₂)) hg_pos
    have hb_pos : 0 < d₂ / g :=
      Nat.div_pos (Nat.le_of_dvd hd₂_pos (Nat.gcd_dvd_right d₁ d₂)) hg_pos
    have ha_le : d₁ / g ≤ M := (Nat.div_le_self d₁ g).trans hd₁_le
    have hb_le : d₂ / g ≤ M := (Nat.div_le_self d₂ g).trans hd₂_le
    have hlcm_dvd : Nat.lcm d₁ d₂ ∣ v := Nat.lcm_dvd hd₁v hd₂v
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁_pos hd₂_pos
    have hlcm_eq : g * (d₁ / g) * (d₂ / g) = Nat.lcm d₁ d₂ := hmul_lcm hd₁_pos hd₂_pos
    have hc_pos : 0 < v / Nat.lcm d₁ d₂ :=
      Nat.div_pos (Nat.le_of_dvd hv_pos hlcm_dvd) hlcm_pos
    have hc_le : v / Nat.lcm d₁ d₂ ≤ M / (g * (d₁ / g) * (d₂ / g)) := by
      rw [hlcm_eq]
      exact Nat.div_le_div_right hvM
    simp only [Finset.mem_coe, B, f, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hg_pos, hg_le⟩, ⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩, ⟨hc_pos, hc_le⟩⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, A, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_product,
      Nat.mem_divisors] at hx hy
    rcases x with ⟨v₁, d₁, d₂⟩
    rcases y with ⟨v₂, e₁, e₂⟩
    simp only [f, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hxy
    rcases hxy with ⟨⟨hg, ha, hb⟩, hc⟩
    simp only at hx hy
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hx.2.1.1 (by omega)
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hx.2.2.1 (by omega)
    have he₁_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos hy.2.1.1 (by omega)
    have he₂_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos hy.2.2.1 (by omega)
    have hd₁_eq : d₁ = e₁ := by
      calc d₁ = Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
        _ = Nat.gcd e₁ e₂ * (e₁ / Nat.gcd e₁ e₂) := by rw [ha, hg]
        _ = e₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ e₂)
    have hd₂_eq : d₂ = e₂ := by
      calc d₂ = Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
        _ = Nat.gcd e₁ e₂ * (e₂ / Nat.gcd e₁ e₂) := by rw [hb, hg]
        _ = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right e₁ e₂)
    have hlcm_eq : Nat.lcm d₁ d₂ = Nat.lcm e₁ e₂ := by rw [hd₁_eq, hd₂_eq]
    have hv_eq : v₁ = v₂ := by
      calc v₁ = Nat.lcm d₁ d₂ * (v₁ / Nat.lcm d₁ d₂) :=
            (Nat.mul_div_cancel' (Nat.lcm_dvd hx.2.1.1 hx.2.2.1)).symm
        _ = Nat.lcm e₁ e₂ * (v₂ / Nat.lcm e₁ e₂) := by rw [hc, hlcm_eq]
        _ = v₂ := Nat.mul_div_cancel' (Nat.lcm_dvd hy.2.1.1 hy.2.2.1)
    subst hv_eq hd₁_eq hd₂_eq
    rfl

/-- Elementary divisor-square mean bound `∑_{1 ≤ v ≤ M} d(v)² ≤ M * (1 + log M)³`. -/
theorem sum_divisors_sq_le (M : ℕ) :
    ∑ v ∈ Finset.Icc 1 M, (v.divisors.card : ℝ) ^ 2 ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 3 := by
  by_cases hM : M = 0
  · subst hM
    simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hnat : (∑ v ∈ Finset.Icc 1 M, (v.divisors.card : ℝ) ^ 2) ≤
        ∑ g ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
          ((M / (g * a * b) : ℕ) : ℝ) := by
      exact_mod_cast sum_divisors_sq_le_nat M
    have hdiv :
        (∑ g ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
          ((M / (g * a * b) : ℕ) : ℝ)) ≤
        (M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
      have hfactor :
          (M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 =
          ∑ g ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
            (M : ℝ) / ((g * a * b : ℕ) : ℝ) := by
        set H : ℝ := ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)
        have h3 : (M : ℝ) * H ^ 3 =
            ∑ g ∈ Finset.Icc 1 M, (M : ℝ) * ((1 : ℝ) / (g : ℝ)) * (H * H) := by
          rw [pow_three]
          change (M : ℝ) * ((∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ)) * (H * H)) = _
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
        rw [h3]
        refine Finset.sum_congr rfl fun g _ => ?_
        have h2 : (M : ℝ) * ((1 : ℝ) / (g : ℝ)) * (H * H) =
            ∑ a ∈ Finset.Icc 1 M, (M : ℝ) * ((1 : ℝ) / (g : ℝ)) * ((1 : ℝ) / (a : ℝ)) * H := by
          change (M : ℝ) * ((1 : ℝ) / (g : ℝ)) *
            ((∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) * H) = _
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [h2]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [H]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring
      rw [hfactor]
      refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => Nat.cast_div_le
    have hH_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hH_le : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) :=
      harmonic_le_one_add_log hM1
    calc ∑ v ∈ Finset.Icc 1 M, (v.divisors.card : ℝ) ^ 2
        ≤ ∑ g ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 M,
            ((M / (g * a * b) : ℕ) : ℝ) := hnat
      _ ≤ (M : ℝ) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := hdiv
      _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH_nn hH_le 3) (Nat.cast_nonneg M)

/-- **Lemma 5.2 (Small-Value Region)** with explicit divisor-bounded coefficients `c_seq`. -/
theorem major_arc_small_values {Q X : ℕ} [NeZero Q] (hX : 1 ≤ X) (hXQ : X ≤ Q)
    {T_int : ℝ} (hT : 0 ≤ T_int) (δ_s B_c u : ℝ)
    (c_seq : ℕ → ℂ) (hc : ∀ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ≤ B_c * (v.divisors.card : ℝ))
    (P_tilde_fn : DirichletCharacter ℂ Q → ℝ → ℂ)
    (hP_meas : ∀ χ, Measurable (P_tilde_fn χ)) :
    ∑ χ : DirichletCharacter ℂ Q,
        ∫ τ in (-T_int)..T_int,
          (if ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s then
            ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2
          else 0) ≤
      40 * ((Nat.totient Q : ℝ) / (X : ℝ)) * T_int * δ_s ^ 2 * B_c ^ 2 *
        (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hraw := major_arc_small_values_raw hX hXQ hT δ_s u c_seq P_tilde_fn hP_meas
  have hsum_c :
      ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2 ≤
        B_c ^ 2 * (((4 * X : ℕ) : ℝ) * (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3) := by
    calc ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2
        ≤ ∑ v ∈ Finset.Ioc X (4 * X), (B_c * (v.divisors.card : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun v hv =>
              pow_le_pow_left₀ (norm_nonneg _) (hc v hv) 2
      _ = B_c ^ 2 * ∑ v ∈ Finset.Ioc X (4 * X), (v.divisors.card : ℝ) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ B_c ^ 2 * ∑ v ∈ Finset.Icc 1 (4 * X), (v.divisors.card : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B_c)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro v hv
            simp only [Finset.mem_Ioc, Finset.mem_Icc] at hv ⊢
            omega
      _ ≤ B_c ^ 2 * (((4 * X : ℕ) : ℝ) * (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (sum_divisors_sq_le (4 * X)) (sq_nonneg B_c)
  have hpref_nn : 0 ≤ 10 * T_int * δ_s ^ 2 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2 := by
    positivity
  calc ∑ χ : DirichletCharacter ℂ Q,
          ∫ τ in (-T_int)..T_int,
            (if ‖P_tilde_fn χ (τ + u)‖ ≤ δ_s then
              ‖P_tilde_fn χ (τ + u) * MN X c_seq χ τ‖ ^ 2
            else 0)
      ≤ (10 * T_int * δ_s ^ 2 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
          ∑ v ∈ Finset.Ioc X (4 * X), ‖c_seq v‖ ^ 2 := hraw
    _ ≤ (10 * T_int * δ_s ^ 2 * (Nat.totient Q : ℝ) / (X : ℝ) ^ 2) *
          (B_c ^ 2 * (((4 * X : ℕ) : ℝ) * (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_left hsum_c hpref_nn
    _ = 40 * ((Nat.totient Q : ℝ) / (X : ℝ)) * T_int * δ_s ^ 2 * B_c ^ 2 *
          (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3 := by
        push_cast
        field_simp [hXpos.ne']
        ring

/-! ### Section 3: Lemma 5.3 — Large-Value Set Size `|E|` -/

/-- Prime-supported Dirichlet polynomial
`P_tilde(χ, t) = P_scale⁻¹ ∑_{p ∈ P_set} θ(p) χ(p) p^{i t}`. -/
noncomputable def P_tilde {Q : ℕ} (P_scale : ℕ) (P_set : Finset ℕ) (θ_char : ℕ → ℂ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) : ℂ :=
  (1 / (P_scale : ℂ)) *
    ∑ p ∈ P_set, θ_char p * χ p * (p : ℂ) ^ (Complex.I * (t : ℂ))

/-- Dirichlet coefficients of `(P_tilde χ τ) ^ ℓ`. -/
noncomputable def powerCoeff (P_scale : ℕ) (P_set : Finset ℕ) (θ_char : ℕ → ℂ)
    (ℓ : ℕ) (n : ℕ) : ℂ :=
  (1 / (P_scale : ℂ) ^ ℓ) *
    ∑ f ∈ (Fintype.piFinset (fun _ : Fin ℓ => P_set)).filter (fun f => (∏ i : Fin ℓ, f i) = n),
      ∏ i : Fin ℓ, θ_char (f i)

private lemma natCast_prod_cpow_I_mul {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) (τ : ℝ) :
    ∏ i ∈ s, (f i : ℂ) ^ (Complex.I * (τ : ℂ)) =
      ((∏ i ∈ s, f i : ℕ) : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  have hterm : ∀ {m : ℕ}, 1 ≤ m →
      (m : ℂ) ^ (Complex.I * (τ : ℂ)) =
        Complex.exp (Complex.I * ((Real.log (m : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Complex.cpow_def_of_ne_zero hm0]
    have hlog : Complex.log (m : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg m)]
    rw [hlog]
    congr 1; ring
  have hprod_pos : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hf
  rw [hterm hprod_pos]
  calc ∏ i ∈ s, (f i : ℂ) ^ (Complex.I * (τ : ℂ))
      = ∏ i ∈ s, Complex.exp (Complex.I * ((Real.log (f i : ℝ) : ℝ) : ℂ) * (τ : ℂ)) :=
          Finset.prod_congr rfl fun i hi => hterm (hf i hi)
    _ = Complex.exp (∑ i ∈ s, Complex.I * ((Real.log (f i : ℝ) : ℝ) : ℂ) * (τ : ℂ)) :=
          (Complex.exp_sum s _).symm
    _ = Complex.exp (Complex.I * ((Real.log ((∏ i ∈ s, f i : ℕ) : ℝ) : ℝ) : ℂ) * (τ : ℂ)) := by
          congr 1
          rw [Nat.cast_prod, Real.log_prod (fun i hi => Nat.cast_ne_zero.mpr (by have := hf i hi; omega))]
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Exact Dirichlet polynomial expansion `(P_tilde χ τ)^ℓ = dirichletPoly ((2 P_scale)^ℓ) a_ℓ χ τ`. -/
theorem P_tilde_pow_eq_dirichletPoly {Q : ℕ} {P_scale : ℕ} {P_set : Finset ℕ}
    (hP : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    (θ_char : ℕ → ℂ) (ℓ : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) :
    (P_tilde P_scale P_set θ_char χ τ) ^ ℓ =
      dirichletPoly ((2 * P_scale) ^ ℓ) (powerCoeff P_scale P_set θ_char ℓ) χ τ := by
  unfold P_tilde dirichletPoly powerCoeff
  rw [mul_pow, one_div, inv_pow, ← one_div]
  set g : ℕ → ℂ := fun p => θ_char p * χ p * (p : ℂ) ^ (Complex.I * (τ : ℂ))
  have hpow : (∑ p ∈ P_set, g p) ^ ℓ =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin ℓ => P_set), ∏ i : Fin ℓ, g (f i) := by
    have h1 : (∑ p ∈ P_set, g p) ^ ℓ = ∏ _i : Fin ℓ, ∑ p ∈ P_set, g p := by
      simp [Finset.prod_const]
    rw [h1, Finset.prod_univ_sum]
  rw [hpow]
  have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin ℓ => P_set),
      (∏ i : Fin ℓ, f i) ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ) := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_Icc]
    refine ⟨Finset.one_le_prod (fun i _ => (hP (f i) (hf i)).1.one_le), ?_⟩
    calc ∏ i : Fin ℓ, f i
        ≤ ∏ _i : Fin ℓ, (2 * P_scale) :=
          Finset.prod_le_prod fun i _ => le_of_lt (hP (f i) (hf i)).2.2
      _ = (2 * P_scale) ^ ℓ := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
  have hprod_g : ∏ i : Fin ℓ, g (f i) =
      (∏ i : Fin ℓ, θ_char (f i)) * χ n * (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
    dsimp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hχ : (∏ i : Fin ℓ, χ (f i)) = χ n := by
      rw [← map_prod, ← Nat.cast_prod, hf.2]
    have hcpow : (∏ i : Fin ℓ, (f i : ℂ) ^ (Complex.I * (τ : ℂ))) =
        (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [natCast_prod_cpow_I_mul Finset.univ f (fun i _ => (hP (f i) (hf.1 i)).1.one_le) τ,
        hf.2]
    rw [hχ, hcpow]
  rw [hprod_g]
  ring

/-- Unique prime factorization for ordered `ℓ`-tuples of primes: two `ℓ`-tuples of primes
with the same product differ by a permutation of `Fin ℓ`. -/
private lemma prime_tuple_perm_of_prod_eq :
    ∀ (ℓ : ℕ) (f g : Fin ℓ → ℕ),
      (∀ i, (f i).Prime) → (∀ i, (g i).Prime) → (∏ i, f i) = (∏ i, g i) →
        ∃ σ : Equiv.Perm (Fin ℓ), f = g ∘ σ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro f g _ _ _
    refine ⟨Equiv.refl _, ?_⟩
    funext i
    exact i.elim0
  | succ m ih =>
    intro f g hf hg hprod
    have h0_dvd : f 0 ∣ ∏ i : Fin (m + 1), g i := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem f (Finset.mem_univ 0)
    obtain ⟨j, _, hj_dvd⟩ := ((hf 0).prime.dvd_finsetProd_iff g).mp h0_dvd
    have hf0_eq_gj : f 0 = g j := (Nat.prime_dvd_prime_iff_eq (hf 0) (hg j)).mp hj_dvd
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    let g' : Fin (m + 1) → ℕ := g ∘ τ
    have hg'_prime : ∀ i, (g' i).Prime := fun i => hg (τ i)
    have hg'0 : g' 0 = f 0 := by
      dsimp only [g', τ]
      simp [hf0_eq_gj]
    have hprod_g' : ∏ i : Fin (m + 1), g' i = ∏ i : Fin (m + 1), g i :=
      Equiv.prod_comp τ g
    have htail_prod : ∏ i : Fin m, f i.succ = ∏ i : Fin m, g' i.succ := by
      have h1 : f 0 * ∏ i : Fin m, f i.succ = f 0 * ∏ i : Fin m, g' i.succ := by
        rw [← Fin.prod_univ_succ f, hprod, ← hprod_g', Fin.prod_univ_succ g', hg'0]
      exact Nat.eq_of_mul_eq_mul_left (hf 0).pos h1
    obtain ⟨σ', hσ'⟩ := ih (fun i => f i.succ) (fun i => g' i.succ)
      (fun i => hf i.succ) (fun i => hg'_prime i.succ) htail_prod
    let σ_lift : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun i => (σ' i).succ)
        invFun := Fin.cases 0 (fun i => (σ'.symm i).succ)
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro k; simp
        right_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro k; simp }
    refine ⟨σ_lift.trans τ, ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · change f 0 = g (τ (σ_lift 0))
      have : σ_lift 0 = 0 := by simp [σ_lift]
      rw [this]
      exact hg'0.symm
    · intro k
      change f k.succ = g (τ (σ_lift k.succ))
      have : σ_lift k.succ = (σ' k).succ := by simp [σ_lift]
      rw [this]
      exact congrFun hσ' k

private lemma card_prime_factorizations_le (P_set : Finset ℕ)
    (hP : ∀ p ∈ P_set, p.Prime) (ℓ n : ℕ) :
    ((Fintype.piFinset (fun _ : Fin ℓ => P_set)).filter
      (fun f => (∏ i : Fin ℓ, f i) = n)).card ≤ ℓ.factorial := by
  set F := (Fintype.piFinset (fun _ : Fin ℓ => P_set)).filter (fun f => (∏ i : Fin ℓ, f i) = n)
  by_cases hne : F.Nonempty
  · obtain ⟨g, hg⟩ := hne
    have hg_mem := Finset.mem_filter.mp hg
    have hg_prime : ∀ i, (g i).Prime := fun i => hP (g i) ((Fintype.mem_piFinset.mp hg_mem.1) i)
    have hsub : F ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin ℓ) => g ∘ σ) := by
      intro f hf
      have hf_mem := Finset.mem_filter.mp hf
      have hf_prime : ∀ i, (f i).Prime := fun i => hP (f i) ((Fintype.mem_piFinset.mp hf_mem.1) i)
      obtain ⟨σ, hσ⟩ := prime_tuple_perm_of_prod_eq ℓ f g hf_prime hg_prime
        (hf_mem.2.trans hg_mem.2.symm)
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ.symm⟩
    calc F.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin ℓ) => g ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin ℓ))).card := Finset.card_image_le
      _ = Fintype.card (Equiv.Perm (Fin ℓ)) := rfl
      _ = ℓ.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- `L²` bound for the `ℓ`-th power Dirichlet coefficients:
`∑_{n ≤ (2 P_scale)^ℓ} ‖a_ℓ(n)‖² ≤ ℓ! / P_scale^ℓ`. -/
theorem sum_powerCoeff_sq_le {P_scale : ℕ} (hP_scale : 1 ≤ P_scale) {P_set : Finset ℕ}
    (hP : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1) (ℓ : ℕ) :
    ∑ n ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ), ‖powerCoeff P_scale P_set θ_char ℓ n‖ ^ 2 ≤
      (ℓ.factorial : ℝ) / (P_scale : ℝ) ^ ℓ := by
  have hPpos : (0 : ℝ) < (P_scale : ℝ) := Nat.cast_pos.mpr hP_scale
  set Pi := Fintype.piFinset (fun _ : Fin ℓ => P_set)
  set F : ℕ → Finset (Fin ℓ → ℕ) := fun n => Pi.filter (fun f => (∏ i : Fin ℓ, f i) = n)
  have hnorm_le : ∀ n : ℕ,
      ‖powerCoeff P_scale P_set θ_char ℓ n‖ ≤ ((F n).card : ℝ) / (P_scale : ℝ) ^ ℓ := by
    intro n
    unfold powerCoeff
    rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ‖∑ f ∈ F n, ∏ i : Fin ℓ, θ_char (f i)‖
        ≤ ∑ f ∈ F n, ‖∏ i : Fin ℓ, θ_char (f i)‖ := norm_sum_le _ _
      _ ≤ ∑ _f ∈ F n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun f _ => ?_
            rw [norm_prod]
            have hprod_one : ∀ s : Finset (Fin ℓ), ∏ i ∈ s, ‖θ_char (f i)‖ ≤ 1 := fun s =>
              Finset.induction_on s (by simp) fun a t hat ih => by
                rw [Finset.prod_insert hat]
                exact (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans
                  (by linarith [hθ (f a)])
            exact hprod_one Finset.univ
      _ = ((F n).card : ℝ) := by simp
  have hcard_F : ∀ n : ℕ, ((F n).card : ℝ) ≤ (ℓ.factorial : ℝ) := fun n =>
    Nat.cast_le.mpr (card_prime_factorizations_le P_set (fun p hp => (hP p hp).1) ℓ n)
  have hmaps : ∀ f ∈ Pi, (∏ i : Fin ℓ, f i) ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ) := by
    intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_Icc]
    refine ⟨Finset.one_le_prod (fun i _ => (hP (f i) (hf i)).1.one_le), ?_⟩
    calc ∏ i : Fin ℓ, f i
        ≤ ∏ _i : Fin ℓ, (2 * P_scale) :=
          Finset.prod_le_prod fun i _ => le_of_lt (hP (f i) (hf i)).2.2
      _ = (2 * P_scale) ^ ℓ := by simp
  have hsum_F_card : ∑ n ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ), (F n).card = Pi.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (s := Pi) (t := Finset.Icc 1 ((2 * P_scale) ^ ℓ))
      (g := fun f : Fin ℓ → ℕ => ∏ i : Fin ℓ, f i) hmaps (fun _ => (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1
  have hP_card : P_set.card ≤ P_scale := by
    have hsub : P_set ⊆ Finset.Ico P_scale (2 * P_scale) := by
      intro p hp
      rw [Finset.mem_Ico]
      exact (hP p hp).2
    calc P_set.card ≤ (Finset.Ico P_scale (2 * P_scale)).card := Finset.card_le_card hsub
      _ = 2 * P_scale - P_scale := Nat.card_Ico _ _
      _ = P_scale := by omega
  have hPi_card : (Pi.card : ℝ) ≤ (P_scale : ℝ) ^ ℓ := by
    have hcard : Pi.card = P_set.card ^ ℓ := by
      simp [Pi, Fintype.card_piFinset]
    rw [hcard, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hP_card) ℓ
  calc ∑ n ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ), ‖powerCoeff P_scale P_set θ_char ℓ n‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ), (((F n).card : ℝ) / (P_scale : ℝ) ^ ℓ) ^ 2 :=
        Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm_le n) 2
    _ = (1 / ((P_scale : ℝ) ^ ℓ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ), ((F n).card : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [div_pow]; ring
    _ ≤ (1 / ((P_scale : ℝ) ^ ℓ) ^ 2) *
          ∑ n ∈ Finset.Icc 1 ((2 * P_scale) ^ ℓ), (ℓ.factorial : ℝ) * ((F n).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hcard_F n) (Nat.cast_nonneg _)
    _ = (1 / ((P_scale : ℝ) ^ ℓ) ^ 2) * ((ℓ.factorial : ℝ) * (Pi.card : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 2
        exact_mod_cast hsum_F_card
    _ ≤ (1 / ((P_scale : ℝ) ^ ℓ) ^ 2) * ((ℓ.factorial : ℝ) * (P_scale : ℝ) ^ ℓ) := by
        gcongr
    _ = (ℓ.factorial : ℝ) / (P_scale : ℝ) ^ ℓ := by
        have hpow0 : (P_scale : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hPpos.ne'
        field_simp [hpow0]

private lemma large_value_parity_bound {Q : ℕ} [NeZero Q]
    {T δ_s : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ_s)
    {P_scale ℓ : ℕ} (hP_scale : 2 ≤ P_scale) (hℓ : 1 ≤ ℓ)
    (hbal : (Nat.totient Q : ℝ) * (T + 1) ≤ (2 * (P_scale : ℝ)) ^ ℓ)
    {P_set : Finset ℕ} (hP : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1)
    (E₀ : Finset (DirichletCharacter ℂ Q × ℤ))
    (hE₀_par : ∀ p₁ ∈ E₀, ∀ p₂ ∈ E₀, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2|)
    (hE₀ : ∀ p ∈ E₀, ∃ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T,
      δ_s < ‖P_tilde P_scale P_set θ_char p.1 τ‖) :
    (E₀.card : ℝ) * δ_s ^ (2 * ℓ) ≤
      800 * (2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
  -- Choose a witness `τ(χ, j)` for each `(χ, j) ∈ E₀`.
  let τ : DirichletCharacter ℂ Q × ℤ → ℝ := fun p =>
    if hp : p ∈ E₀ then (hE₀ p hp).choose else 0
  have hτ_mem : ∀ p ∈ E₀, τ p ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T := by
    intro p hp
    dsimp only [τ]
    simp only [hp, ↓reduceDIte]
    exact (hE₀ p hp).choose_spec.1
  have hτ_gt : ∀ p ∈ E₀, δ_s < ‖P_tilde P_scale P_set θ_char p.1 (τ p)‖ := by
    intro p hp
    dsimp only [τ]
    simp only [hp, ↓reduceDIte]
    exact (hE₀ p hp).choose_spec.2
  -- For each `χ`, define the finite set `S χ` of witness points `τ(χ, j)`.
  let E_fiber : DirichletCharacter ℂ Q → Finset (DirichletCharacter ℂ Q × ℤ) := fun χ =>
    E₀.filter (fun p => p.1 = χ)
  let S : DirichletCharacter ℂ Q → Finset ℝ := fun χ => (E_fiber χ).image τ
  have hτ_sep : ∀ χ, ∀ p₁ ∈ E_fiber χ, ∀ p₂ ∈ E_fiber χ, p₁ ≠ p₂ → 1 ≤ |τ p₁ - τ p₂| := by
    intro χ p₁ hp₁ p₂ hp₂ hne
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hj_ne : p₁.2 ≠ p₂.2 := by
      intro hj
      exact hne (Prod.ext (h1.2.trans h2.2.symm) hj)
    have hgap_int : 2 ≤ |p₁.2 - p₂.2| := hE₀_par p₁ h1.1 p₂ h2.1 (h1.2.trans h2.2.symm) hj_ne
    have hgap : (2 : ℝ) ≤ |(p₁.2 : ℝ) - (p₂.2 : ℝ)| := by exact_mod_cast hgap_int
    have hm1 := (hτ_mem p₁ h1.1).1
    have hm2 := (hτ_mem p₂ h2.1).1
    rcases le_or_gt (p₁.2 : ℝ) (p₂.2 : ℝ) with hle | hlt
    · have hle2 : (p₁.2 : ℝ) + 2 ≤ (p₂.2 : ℝ) := by
        rw [abs_of_nonpos (by linarith)] at hgap
        linarith
      have hdiff : 1 ≤ τ p₂ - τ p₁ := by linarith [hm1.2, hm2.1]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdiff
    · have hle2 : (p₂.2 : ℝ) + 2 ≤ (p₁.2 : ℝ) := by
        rw [abs_of_pos (by linarith)] at hgap
        linarith
      have hdiff : 1 ≤ τ p₁ - τ p₂ := by linarith [hm2.2, hm1.1]
      rw [abs_of_nonneg (by linarith)]
      exact hdiff
  have hS_mem : ∀ χ, ∀ t ∈ S χ, t ∈ Set.Icc (-T) T := by
    intro χ t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact (hτ_mem p (Finset.mem_filter.mp hp).1).2
  have hS_sep : ∀ χ, ∀ x ∈ S χ, ∀ y ∈ S χ, x ≠ y → 1 ≤ |x - y| := by
    intro χ x hx y hy hxy
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hy
    have hpne : p₁ ≠ p₂ := fun h => hxy (congrArg τ h)
    exact hτ_sep χ p₁ hp₁ p₂ hp₂ hpne
  have hS_card : ∀ χ, (S χ).card = (E_fiber χ).card := by
    intro χ
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    by_contra hne
    have hsep := hτ_sep χ p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) hne
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  -- Apply `hybrid_large_sieve` to `dirichletPoly ((2 * P_scale) ^ ℓ) a_ℓ`.
  set N : ℕ := (2 * P_scale) ^ ℓ
  have hN : 1 ≤ N := one_le_pow₀ (by omega)
  set a_ℓ : ℕ → ℂ := powerCoeff P_scale P_set θ_char ℓ
  have hlower :
      (E₀.card : ℝ) * δ_s ^ (2 * ℓ) ≤
        ∑ χ : DirichletCharacter ℂ Q, ∑ t ∈ S χ, ‖dirichletPoly N a_ℓ χ t‖ ^ 2 := by
    have hcard_sum : E₀.card = ∑ χ : DirichletCharacter ℂ Q, (S χ).card := by
      simp_rw [hS_card]
      have h1 := Finset.sum_fiberwise_of_maps_to (s := E₀) (t := Finset.univ)
        (g := Prod.fst) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using h1.symm
    rw [hcard_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun χ _ => ?_
    have hterm_ge : ∀ t ∈ S χ, δ_s ^ (2 * ℓ) ≤ ‖dirichletPoly N a_ℓ χ t‖ ^ 2 := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      have hp_mem := Finset.mem_filter.mp hp
      have hgt : δ_s < ‖P_tilde P_scale P_set θ_char χ (τ p)‖ := by
        rw [← hp_mem.2]
        exact hτ_gt p hp_mem.1
      rw [← P_tilde_pow_eq_dirichletPoly hP θ_char ℓ χ (τ p), norm_pow, ← pow_mul, mul_comm ℓ 2]
      exact pow_le_pow_left₀ hδ.le hgt.le (2 * ℓ)
    calc ((S χ).card : ℝ) * δ_s ^ (2 * ℓ)
        = ∑ _t ∈ S χ, δ_s ^ (2 * ℓ) := by simp
      _ ≤ ∑ t ∈ S χ, ‖dirichletPoly N a_ℓ χ t‖ ^ 2 := Finset.sum_le_sum hterm_ge
  have hHLS := hybrid_large_sieve (Q := Q) hT hN a_ℓ S hS_mem hS_sep
  have hN_cast : (N : ℝ) = (2 * (P_scale : ℝ)) ^ ℓ := by
    dsimp only [N]
    push_cast
    rfl
  have htotT : (Nat.totient Q : ℝ) * T + (N : ℝ) ≤ 2 * (2 * (P_scale : ℝ)) ^ ℓ := by
    have htot_nn : (0 : ℝ) ≤ (Nat.totient Q : ℝ) := Nat.cast_nonneg _
    have h1 : (Nat.totient Q : ℝ) * T ≤ (Nat.totient Q : ℝ) * (T + 1) := by nlinarith
    linarith [hbal, hN_cast]
  have hlogN : Real.log (N : ℝ) = (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ)) := by
    rw [hN_cast, Real.log_pow]
  have hL2 := sum_powerCoeff_sq_le (by omega : 1 ≤ P_scale) hP hθ ℓ
  have hL2_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a_ℓ n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlog_nn : 0 ≤ 1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ)) := by
    have h2P : (1 : ℝ) ≤ 2 * (P_scale : ℝ) := by
      have : (2 : ℝ) ≤ (P_scale : ℝ) := Nat.cast_le.mpr hP_scale
      linarith
    have := Real.log_nonneg h2P
    positivity
  have hPpos : (0 : ℝ) < (P_scale : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (E₀.card : ℝ) * δ_s ^ (2 * ℓ)
      ≤ ∑ χ : DirichletCharacter ℂ Q, ∑ t ∈ S χ, ‖dirichletPoly N a_ℓ χ t‖ ^ 2 := hlower
    _ ≤ 400 * ((Nat.totient Q : ℝ) * T + (N : ℝ)) * (1 + Real.log (N : ℝ)) *
          ∑ n ∈ Finset.Icc 1 N, ‖a_ℓ n‖ ^ 2 := hHLS
    _ ≤ 400 * (2 * (2 * (P_scale : ℝ)) ^ ℓ) * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) *
          ((ℓ.factorial : ℝ) / (P_scale : ℝ) ^ ℓ) := by
        rw [hlogN]
        gcongr
    _ = 800 * (2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
        rw [mul_pow]
        have hpow0 : (P_scale : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hPpos.ne'
        field_simp [hpow0]
        ring

/-- **Lemma 5.3 (Large-Value Set Size `|E|` — factorial form)**. -/
theorem major_arc_large_value_set_card_raw {Q : ℕ} [NeZero Q]
    {T δ_s : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ_s)
    {P_scale ℓ : ℕ} (hP_scale : 2 ≤ P_scale) (hℓ : 1 ≤ ℓ)
    (hbal : (Nat.totient Q : ℝ) * (T + 1) ≤ (2 * (P_scale : ℝ)) ^ ℓ)
    {P_set : Finset ℕ} (hP : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1)
    (E : Finset (DirichletCharacter ℂ Q × ℤ))
    (hE : ∀ p ∈ E, ∃ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T,
      δ_s < ‖P_tilde P_scale P_set θ_char p.1 τ‖) :
    (E.card : ℝ) * δ_s ^ (2 * ℓ) ≤
      1600 * (2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
  set E_even := E.filter (fun p => Even p.2)
  set E_odd := E.filter (fun p => ¬ Even p.2)
  have hcard : E.card = E_even.card + E_odd.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_filter_add_sum_filter_not E (fun p => Even p.2) (fun _ => (1 : ℕ))).symm
  have hpar_even : ∀ p₁ ∈ E_even, ∀ p₂ ∈ E_even, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2| := by
    intro p₁ hp₁ p₂ hp₂ _ hne
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hp₁).2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hp₂).2
    rw [le_abs]
    omega
  have hpar_odd : ∀ p₁ ∈ E_odd, ∀ p₂ ∈ E_odd, p₁.1 = p₂.1 → p₁.2 ≠ p₂.2 → 2 ≤ |p₁.2 - p₂.2| := by
    intro p₁ hp₁ p₂ hp₂ _ hne
    have h1 : Odd p₁.2 := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hp₁).2
    have h2 : Odd p₂.2 := Int.not_even_iff_odd.mp (Finset.mem_filter.mp hp₂).2
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    rw [le_abs]
    omega
  have heven := large_value_parity_bound hT hδ hP_scale hℓ hbal hP hθ E_even hpar_even
    (fun p hp => hE p (Finset.mem_filter.mp hp).1)
  have hodd := large_value_parity_bound hT hδ hP_scale hℓ hbal hP hθ E_odd hpar_odd
    (fun p hp => hE p (Finset.mem_filter.mp hp).1)
  rw [hcard, Nat.cast_add, add_mul]
  linarith

/-- **Lemma 5.3 (Large-Value Set Size `|E|` — explicit bound)**. -/
theorem major_arc_large_value_set_card {Q : ℕ} [NeZero Q]
    {T δ_s : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ_s)
    {P_scale ℓ : ℕ} (hP_scale : 2 ≤ P_scale) (hℓ : 1 ≤ ℓ)
    (hbal : (Nat.totient Q : ℝ) * (T + 1) ≤ (2 * (P_scale : ℝ)) ^ ℓ)
    {P_set : Finset ℕ} (hP : ∀ p ∈ P_set, p.Prime ∧ P_scale ≤ p ∧ p < 2 * P_scale)
    {θ_char : ℕ → ℂ} (hθ : ∀ p, ‖θ_char p‖ ≤ 1)
    (E : Finset (DirichletCharacter ℂ Q × ℤ))
    (hE : ∀ p ∈ E, ∃ τ ∈ Set.Icc (p.2 : ℝ) ((p.2 : ℝ) + 1) ∩ Set.Icc (-T) T,
      δ_s < ‖P_tilde P_scale P_set θ_char p.1 τ‖) :
    (E.card : ℝ) ≤
      1600 * (2 * (ℓ : ℝ) / δ_s ^ 2) ^ ℓ * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
  have hraw := major_arc_large_value_set_card_raw hT hδ hP_scale hℓ hbal hP hθ E hE
  have hfac_le : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by
    exact_mod_cast Nat.factorial_le_pow ℓ
  have hδpow : 0 < δ_s ^ (2 * ℓ) := pow_pos hδ (2 * ℓ)
  have hlog_nn : 0 ≤ 1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ)) := by
    have h2P : (1 : ℝ) ≤ 2 * (P_scale : ℝ) := by
      have : (2 : ℝ) ≤ (P_scale : ℝ) := Nat.cast_le.mpr hP_scale
      linarith
    have := Real.log_nonneg h2P
    positivity
  have hbound :
      (E.card : ℝ) * δ_s ^ (2 * ℓ) ≤
        1600 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) ^ ℓ * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
    calc (E.card : ℝ) * δ_s ^ (2 * ℓ)
        ≤ 1600 * (2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ) *
            (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := hraw
      _ ≤ 1600 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) ^ ℓ *
            (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
          gcongr
  rw [← le_div_iff₀ hδpow] at hbound
  have hrhs_eq :
      1600 * (2 : ℝ) ^ ℓ * (ℓ : ℝ) ^ ℓ * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) /
        δ_s ^ (2 * ℓ) =
      1600 * (2 * (ℓ : ℝ) / δ_s ^ 2) ^ ℓ * (1 + (ℓ : ℝ) * Real.log (2 * (P_scale : ℝ))) := by
    rw [div_pow, mul_pow, ← pow_mul]
    ring
  rwa [hrhs_eq] at hbound

end GoldbachE9
