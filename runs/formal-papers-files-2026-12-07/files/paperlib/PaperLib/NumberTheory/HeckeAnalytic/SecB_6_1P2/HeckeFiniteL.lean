/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_6_1P2.AnalyticTools
public import TauCeti.Analysis.Meromorphic.Continuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Deriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Finite Hecke L-Functions of Continuous Idele-Class Characters and Prime-Power Bounds

This module defines the finite Hecke `L`-function `finiteHeckeLFunction χ` for any continuous
idele-class character `χ : TauCeti.GlobalNumberFields.HeckeCharacter K` (reusing
`TauCeti.LFunctions.unitaryHeckeWeight` and `TauCeti.meromorphicContinuation`), establishes its
basic reduction to the unitary part `χ.unitaryPart` via real shift by `χ.shift`, proves the
prime-power logarithmic-series bound on `Re s > 1` (the `|Z_{F,χ}(s₀)|` estimate preceding
(B.6.1.20)), and proves the general concentric-disc logarithmic-derivative transfer from a
zero-free region `σ ≥ 1 - η(|t|)` satisfying Ingham's assumptions (1)–(3) to
`‖logDeriv L_f(σ + it, χ)‖ = O((log |t|) ^ 2)`.

## Main definitions

* `TauCeti.LFunctions.heckeUnitaryWeight`: unitary ideal weight of `χ.unitaryPart`.
* `TauCeti.LFunctions.finiteHeckeLFunction`: canonical meromorphic continuation of the finite
  Hecke `L`-series attached to `χ : HeckeCharacter K`.
* `TauCeti.LFunctions.IsZeroFreeProfile`: Ingham's regularity and decay assumptions (1)–(3) on a
  zero-free profile function `η : ℝ → ℝ`.

## Main results

* `TauCeti.LFunctions.finiteHeckeLFunction_eq_unitaryPart`:
  `finiteHeckeLFunction χ s = finiteHeckeLFunction χ.unitaryPart (s + χ.shift)`.
* `TauCeti.LFunctions.finiteHeckeLFunction_one`: `finiteHeckeLFunction 1 = dedekindZetaC K`.
* `TauCeti.LFunctions.finiteHeckeLFunction_ofRayClassCharacter`: identification with
  `heckeLFunctionC` for finite-order (ray class) characters.
* `TauCeti.LFunctions.norm_primePowSum_unitary_le`: prime-power logarithm bound on `Re s > 1`.
* `TauCeti.LFunctions.norm_logDeriv_LSeries_unitary_le_of_one_lt_re`: `O(1 / (σ - 1) ^ 2)` bound
  on `logDeriv L(s, w)` for `1 < Re s`.
* `TauCeti.LFunctions.norm_logDeriv_le_log_sq_of_zeroFreeProfile`: concentric-disc
  Borel–Carathéodory transfer (B.6.1.17)–(B.6.1.20) giving `‖logDeriv f s‖ ≤ C * (log |s.im|) ^ 2`.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain Metric NumberField Set Topology
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Finite Hecke L-function of a general continuous Hecke character -/

/-- The unitary ideal weight associated to the unitary part of any continuous Hecke character
`χ`. -/
def heckeUnitaryWeight (χ : HeckeCharacter K) : TauCeti.UnitaryIdealWeight K :=
  unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ)

theorem heckeUnitaryWeight_def (χ : HeckeCharacter K) :
    heckeUnitaryWeight χ =
      unitaryHeckeWeight χ.unitaryPart (HeckeCharacter.shift_unitaryPart χ) := by rfl

/-- For a unitary Hecke character (`χ.shift = 0`), `heckeUnitaryWeight χ` equals
`unitaryHeckeWeight χ hχ`. -/
theorem heckeUnitaryWeight_eq_unitaryHeckeWeight {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    heckeUnitaryWeight χ = unitaryHeckeWeight χ hχ := by
  rw [heckeUnitaryWeight_def]
  have hu : χ.unitaryPart = χ := (HeckeCharacter.unitaryPart_eq_self_iff χ).mpr hχ
  congr 1

/-- The unitary ideal weight of `χ.unitaryPart` equals that of `χ`. -/
@[simp, grind =]
theorem heckeUnitaryWeight_unitaryPart (χ : HeckeCharacter K) :
    heckeUnitaryWeight χ.unitaryPart = heckeUnitaryWeight χ := by
  rw [heckeUnitaryWeight_def, heckeUnitaryWeight_def]
  have hu : χ.unitaryPart.unitaryPart = χ.unitaryPart :=
    (HeckeCharacter.unitaryPart_eq_self_iff χ.unitaryPart).mpr
      (HeckeCharacter.shift_unitaryPart χ)
  congr 1

/-- The unitary ideal weight of the trivial Hecke character is `1`. -/
@[simp, grind =]
theorem heckeUnitaryWeight_one :
    heckeUnitaryWeight (1 : HeckeCharacter K) = 1 := by
  rw [heckeUnitaryWeight_eq_unitaryHeckeWeight HeckeCharacter.shift_one, unitaryHeckeWeight_one]

/-- The finite Hecke `L`-function `L_f(s, χ)` of a continuous idele-class character
`χ : HeckeCharacter K`, defined as the canonical meromorphic continuation of the Dirichlet series
of `χ.unitaryPart` evaluated at `s + χ.shift` (matching `χ = χ_u ‖·‖ ^ χ.shift`, where a
uniformizer `π_𝔭` has idele norm `N(𝔭)⁻¹`, so `χ(π_𝔭) N(𝔭)^{-s} = χ_u(𝔭) N(𝔭)^{-(s + χ.shift)}`).
-/
def finiteHeckeLFunction (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  TauCeti.meromorphicContinuation 1
    (LSeries (TauCeti.normCoeff K (heckeUnitaryWeight χ).toIdealArithmeticFunction))
    (s + (χ.shift : ℂ))

theorem finiteHeckeLFunction_def (χ : HeckeCharacter K) (s : ℂ) :
    finiteHeckeLFunction χ s =
      TauCeti.meromorphicContinuation 1
        (LSeries (TauCeti.normCoeff K (heckeUnitaryWeight χ).toIdealArithmeticFunction))
        (s + (χ.shift : ℂ)) := by rfl

/-- Reduction of `finiteHeckeLFunction χ` to its unitary part `χ.unitaryPart` by real shift. -/
theorem finiteHeckeLFunction_eq_unitaryPart (χ : HeckeCharacter K) (s : ℂ) :
    finiteHeckeLFunction χ s = finiteHeckeLFunction χ.unitaryPart (s + (χ.shift : ℂ)) := by
  rw [finiteHeckeLFunction_def, finiteHeckeLFunction_def, HeckeCharacter.shift_unitaryPart,
    Complex.ofReal_zero, add_zero, heckeUnitaryWeight_unitaryPart]

/-- For the trivial Hecke character `1 : HeckeCharacter K`, `finiteHeckeLFunction 1` is the
continued Dedekind zeta function `dedekindZetaC K`. -/
@[simp]
theorem finiteHeckeLFunction_one :
    finiteHeckeLFunction (1 : HeckeCharacter K) = dedekindZetaC K := by
  funext s
  rw [finiteHeckeLFunction_def, dedekindZetaC_def, heckeUnitaryWeight_one,
    HeckeCharacter.shift_one, Complex.ofReal_zero, add_zero]
  congr 1
  funext z
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    TauCeti.UnitaryIdealWeight.val_one,
    TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_one]

/-- For a ray class character `η : RayClassCharacter 𝔪`, the finite Hecke `L`-function of
`HeckeCharacter.ofRayClassCharacter 𝔪 η` equals the primitive presented Hecke `L`-function
`heckeLFunctionC (PrimitiveRayClassCharacter.of η).character`. -/
theorem finiteHeckeLFunction_ofRayClassCharacter {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    finiteHeckeLFunction (HeckeCharacter.ofRayClassCharacter 𝔪 η) =
      heckeLFunctionC (PrimitiveRayClassCharacter.of η).character := by
  funext s
  have hshift : (HeckeCharacter.ofRayClassCharacter 𝔪 η).shift = 0 :=
    HeckeCharacter.shift_ofRayClassCharacter η
  rw [finiteHeckeLFunction_def, hshift, Complex.ofReal_zero, add_zero, heckeLFunctionC_def,
    heckeUnitaryWeight_eq_unitaryHeckeWeight hshift]
  suffices hw : unitaryHeckeWeight (HeckeCharacter.ofRayClassCharacter 𝔪 η) hshift =
      (PrimitiveRayClassCharacter.of η).character.toUnitaryIdealWeight by
    rw [hw]
  refine Subtype.ext (TauCeti.MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  set ψ := PrimitiveRayClassCharacter.of η
  have hχ_eq : HeckeCharacter.ofRayClassCharacter 𝔪 η =
      HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character := by
    conv_lhs => rw [← PrimitiveRayClassCharacter.induced_character_of η]
    exact HeckeCharacter.ofRayClassCharacter_induced _ _
  have hfin : (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).IsFiniteOrder :=
    HeckeCharacter.isFiniteOrder_ofRayClassCharacter ψ.character
  have hcond_mod :
      (HeckeCharacter.ofRayClassCharacter ψ.conductor ψ.character).conductor hfin =
        ψ.conductor := by
    rw [HeckeCharacter.conductor_eq_iff]
    refine ⟨⟨ψ.character, rfl⟩, fun 𝔫 h𝔫 ↦ ?_⟩
    obtain ⟨θ, hθ⟩ := (RayClassCharacter.exists_induced_eq_iff_mem_range
      (Modulus.gcd_dvd_right 𝔫 ψ.conductor) ψ.character).mpr
      (HeckeCharacter.mem_range_ofRayClassCharacter_gcd h𝔫 ⟨ψ.character, rfl⟩)
    have heq : 𝔫.gcd ψ.conductor = ψ.conductor :=
      (RayClassCharacter.isPrimitive_iff _).mp ψ.isPrimitive
        (𝔫.gcd ψ.conductor) (Modulus.gcd_dvd_right 𝔫 ψ.conductor) θ hθ
    exact heq ▸ Modulus.gcd_dvd_left 𝔫 ψ.conductor
  have hcond : (HeckeCharacter.ofRayClassCharacter 𝔪 η).finiteConductor =
      ψ.conductor.finitePart := by
    rw [hχ_eq, ← HeckeCharacter.finitePart_conductor hfin, hcond_mod]
  rw [val_unitaryHeckeWeight, RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases hv : v.asIdeal ∣ ψ.conductor.finitePart
  · have hv' : v.asIdeal ∣ (HeckeCharacter.ofRayClassCharacter 𝔪 η).finiteConductor :=
      hcond.symm ▸ hv
    have hnot1 : ¬ (finiteConductorModulus (HeckeCharacter.ofRayClassCharacter 𝔪 η)).IsCoprimeTo
        v.asIdeal := fun hcop ↦
      (Modulus.isCoprimeTo_iff.mp hcop).2 v ((Modulus.mem_support_iff _ v).mpr hv') dvd_rfl
    have hnot2 : ¬ Ideal.IsPrimeTo v.asIdeal ψ.conductor.support := fun hp ↦
      (Ideal.isPrimeTo_asIdeal_iff.mp hp) ((ψ.conductor.mem_support_iff v).mpr hv)
    rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ hnot1,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hnot2]
  · have hv' : ¬ v.asIdeal ∣ (HeckeCharacter.ofRayClassCharacter 𝔪 η).finiteConductor :=
      hcond.symm ▸ hv
    have hv_supp : v ∉ ψ.conductor.support := (ψ.conductor.mem_support_iff v).not.mpr hv
    have hprimeTo : Ideal.IsPrimeTo v.asIdeal ψ.conductor.support :=
      Ideal.isPrimeTo_asIdeal_iff.mpr hv_supp
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime _ hv' u hu', hχ_eq,
      HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer ψ.character hv_supp hu,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hprimeTo]

/-! ### 2. Real-Part and Norm Bounds on `primePowSum` and `logDeriv` for `Re s > 1` -/

/-- Elementary p-series comparison: for `1 < σ`, `∑'_{m : ℕ} (m : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1)`. -/
private theorem tsum_nat_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) :
    (∑' m : ℕ, (m : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hpos : 0 < σ - 1 := sub_pos.mpr hσ
  refine Real.tsum_le_of_sum_le (fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _) fun F ↦ ?_
  set N : ℕ := F.sup id
  have hF_sub : F ⊆ Finset.range (N + 1) := fun m hm ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hF_sub
    (fun m _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)).trans ?_
  suffices hind : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1), (m : ℝ) ^ (-σ)) ≤
      1 + (1 - ((max n 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) by
    have hnn : 0 ≤ ((max N 1 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hdiv : (1 - ((max N 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    exact (hind N).trans (by linarith)
  intro n
  induction n with
  | zero =>
    simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Finset.sum_range_succ, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hmax_k : max k 1 = k := max_eq_left hk1
      have hmax_s : max (k + 1) 1 = k + 1 := max_eq_left (by omega)
      rw [hmax_k] at ih
      rw [hmax_s, Finset.sum_range_succ]
      suffices hstep : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) by
        have hcomb : 1 + (1 - (k : ℝ) ^ (1 - σ)) / (σ - 1) +
            ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
            1 + (1 - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
          field_simp [hpos.ne']; ring
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      let g : ℝ → ℝ := fun x ↦ -x ^ (1 - σ) / (σ - 1)
      have hderiv : ∀ x ∈ Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt g (x ^ (-σ)) x := by
        intro x hx
        have hx_pos : 0 < x := hk_pos.trans hx.1
        have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (1 - σ)) ((1 - σ) * x ^ (1 - σ - 1)) x :=
          Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
        have h2 : HasDerivAt g (-((1 - σ) * x ^ (1 - σ - 1)) / (σ - 1)) x :=
          h1.neg.div_const (σ - 1)
        convert h2 using 1
        have hexp : 1 - σ - 1 = -σ := by ring
        rw [hexp]
        field_simp [hpos.ne']; ring
      have hcont : ContinuousOn g (Icc (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦ by
        have hx_pos : 0 < x := hk_pos.trans_le hx.1
        exact ((Real.continuousAt_rpow_const x (1 - σ) (Or.inl hx_pos.ne')).neg.div_const
          (σ - 1)).continuousWithinAt
      obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope g (by linarith : (k : ℝ) < (k : ℝ) + 1)
        hcont (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
      have hc_deriv : deriv g c = c ^ (-σ) := (hderiv c hc).deriv
      rw [hc_deriv, show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, div_one] at hcmvt
      have hgle : ((k : ℝ) + 1) ^ (-σ) ≤ c ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
      have hsub_eq : g ((k : ℝ) + 1) - g (k : ℝ) =
          ((k : ℝ) ^ (1 - σ) - ((k : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := by
        dsimp only [g]; ring
      linarith [hgle, hcmvt, hsub_eq]

/-- Bound on `∑'_{P} N(P) ^ (-σ)` for `1 < σ`: at most `[K : ℚ] * (1 + 1 / (σ - 1))`. -/
theorem tsum_absNorm_rpow_neg_le_finrank_mul {σ : ℝ} (hσ : 1 < σ) :
    (∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)) ≤
      (Module.finrank ℚ K : ℝ) * (1 + 1 / (σ - 1)) :=
  (TauCeti.tsum_absNorm_rpow_le_finrank_mul_tsum (K := K) hσ).trans
    (mul_le_mul_of_nonneg_left (tsum_nat_rpow_neg_le_one_add_inv hσ) (Nat.cast_nonneg _))

/-- **Norm bound on the prime-power logarithm series `w.1.primePowSum s` for `Re s > 1`**
(corresponding to the `|Z_{F,χ}(s₀)|` estimate before (B.6.1.20)).
For any unitary ideal weight `w` and any `s : ℂ` with `1 < s.re`,
`‖w.1.primePowSum s‖ ≤ [K : ℚ] * (3 + 1 / (s.re - 1))`. -/
theorem norm_primePowSum_unitary_le (w : TauCeti.UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    ‖w.1.primePowSum s‖ ≤ (Module.finrank ℚ K : ℝ) * (3 + 1 / (s.re - 1)) := by
  have hsum_id := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w hs
  rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum_id
  rw [TauCeti.MultiplicativeIdealWeight.primePowSum_def,
    w.1.tsum_prime_pow_eq_tsum_neg_log_one_sub hsum_id]
  have hsum_p := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) hs
  have hsum_p2 := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) one_lt_two
  have hterm : ∀ P : HeightOneSpectrum (𝓞 K),
      ‖-Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)‖ ≤
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) + (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
    intro P
    set x : ℂ := w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real P
    have hNpos : 0 < Ideal.absNorm P.asIdeal := by
      have : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by linarith
      exact_mod_cast this
    have hx_le : ‖x‖ ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
      rw [norm_div, Complex.norm_natCast_cpow_of_pos hNpos, Real.rpow_neg (by linarith),
        ← one_div]
      exact div_le_div_of_nonneg_right (w.norm_le_one P.asIdeal)
        (Real.rpow_nonneg (by linarith) s.re)
    have hx_half : ‖x‖ ≤ 1 / 2 := hx_le.trans (P.absNorm_rpow_neg_le_half hs.le)
    have hsub := Complex.norm_neg_log_one_sub_sub_le hx_half
    have htri : ‖-Complex.log (1 - x)‖ ≤ ‖x‖ + ‖-Complex.log (1 - x) - x‖ := by
      simpa only [add_sub_cancel] using norm_add_le x (-Complex.log (1 - x) - x)
    have hsq : ‖x‖ ^ 2 ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
      have hx1 : ‖x‖ ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 : ℝ)) :=
        hx_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      calc ‖x‖ ^ 2 ≤ ((Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx1 2
        _ = (Ideal.absNorm P.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    linarith
  have hle := tsum_of_norm_bounded (hsum_p.add hsum_p2).hasSum hterm
  rw [hsum_p.tsum_add hsum_p2] at hle
  have h1 := tsum_absNorm_rpow_neg_le_finrank_mul (K := K) hs
  have h2 := TauCeti.tsum_absNorm_rpow_neg_two_le (K := K)
  linarith

/-- For `1 < s.re ≤ 2`, `‖w.1.primePowSum s‖ ≤ 4 * [K : ℚ] / (s.re - 1)`. -/
theorem norm_primePowSum_unitary_le_div (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}
    (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    ‖w.1.primePowSum s‖ ≤ 4 * (Module.finrank ℚ K : ℝ) / (s.re - 1) := by
  have h := norm_primePowSum_unitary_le w hs1
  have hpos : 0 < s.re - 1 := sub_pos.mpr hs1
  have h1 : 3 ≤ 3 / (s.re - 1) := by
    rw [le_div_iff₀ hpos]; linarith
  have h2 : 3 + 1 / (s.re - 1) ≤ 4 / (s.re - 1) := by
    have : 3 / (s.re - 1) + 1 / (s.re - 1) = 4 / (s.re - 1) := by ring
    linarith
  calc ‖w.1.primePowSum s‖
      ≤ (Module.finrank ℚ K : ℝ) * (3 + 1 / (s.re - 1)) := h
    _ ≤ (Module.finrank ℚ K : ℝ) * (4 / (s.re - 1)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = 4 * (Module.finrank ℚ K : ℝ) / (s.re - 1) := by ring

/-- **Explicit bound on the logarithmic derivative of a unitary `L`-series on `Re s > 1`**:
via Cauchy's derivative bound on `ball s ((s.re - 1) / 2)` applied to `w.1.primePowSum`,
`‖logDeriv (LSeries (normCoeff K w.toIdealArithmeticFunction)) s‖ ≤
  2 * [K : ℚ] * (3 + 2 / (s.re - 1)) / (s.re - 1)`. -/
theorem norm_logDeriv_LSeries_unitary_le_of_one_lt_re (w : TauCeti.UnitaryIdealWeight K)
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s‖ ≤
      2 * (Module.finrank ℚ K : ℝ) * (3 + 2 / (s.re - 1)) / (s.re - 1) := by
  set ρ : ℝ := (s.re - 1) / 2
  have hρ : 0 < ρ := half_pos (sub_pos.mpr hs)
  have hsub_gt1 : ∀ z ∈ closedBall s ρ, 1 < z.re := by
    intro z hz
    have h1 : ‖z - s‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hre : |z.re - s.re| ≤ ρ := (Complex.abs_re_le_norm (z - s)).trans h1
    dsimp only [ρ] at hre
    linarith [(abs_le.mp hre).1]
  have hsub_ge : ∀ z ∈ closedBall s ρ, 1 + ρ ≤ z.re := by
    intro z hz
    have h1 : ‖z - s‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hre : |z.re - s.re| ≤ ρ := (Complex.abs_re_le_norm (z - s)).trans h1
    dsimp only [ρ] at hre ⊢
    linarith [(abs_le.mp hre).1]
  have hdiff_on : DifferentiableOn ℂ w.1.primePowSum (closedBall s ρ) := by
    intro z hz
    have hz1 := hsub_gt1 z hz
    have hd := TauCeti.MultiplicativeIdealWeight.hasDerivAt_primePowSum
      (w := w.1) (fun I ↦ w.norm_le_one I)
      (C := LSeries (TauCeti.normCoeff K w.1.toIdealArithmeticFunction))
      (fun _ _ ↦ rfl) hz1
    exact hd.differentiableAt.differentiableWithinAt
  have hdiffcl : DiffContOnCl ℂ w.1.primePowSum (ball s ρ) :=
    ⟨hdiff_on.mono ball_subset_closedBall,
      hdiff_on.continuousOn.mono (by rw [closure_ball s hρ.ne'])⟩
  have hderiv_s : deriv w.1.primePowSum s =
      logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s := by
    have hd := TauCeti.MultiplicativeIdealWeight.hasDerivAt_primePowSum
      (w := w.1) (fun I ↦ w.norm_le_one I)
      (C := LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction))
      (fun z _ ↦ by rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]) hs
    exact hd.deriv
  rw [← hderiv_s]
  have hbd : ∀ z ∈ sphere s ρ,
      ‖w.1.primePowSum z‖ ≤ (Module.finrank ℚ K : ℝ) * (3 + 2 / (s.re - 1)) := by
    intro z hz
    have hz_cl : z ∈ closedBall s ρ := sphere_subset_closedBall hz
    have hz1 := hsub_gt1 z hz_cl
    have hzρ := hsub_ge z hz_cl
    have h1 := norm_primePowSum_unitary_le w hz1
    have hinv : 1 / (z.re - 1) ≤ 2 / (s.re - 1) := by
      have hpos1 : 0 < z.re - 1 := sub_pos.mpr hz1
      have hpos2 : 0 < s.re - 1 := sub_pos.mpr hs
      rw [div_le_div_iff₀ hpos1 hpos2]
      dsimp only [ρ] at hzρ
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiffcl hbd
  refine hcauchy.trans_eq ?_
  dsimp only [ρ]
  have hpos : s.re - 1 ≠ 0 := (sub_pos.mpr hs).ne'
  field_simp [hpos]

/-! ### 3. Zero-Free Profile and Concentric-Disc Logarithmic Derivative Bound -/

/-- **Ingham-type zero-free profile** (assumptions (1)–(3) of Section B.6.1.2):
a decreasing function `η : ℝ → ℝ` on `[0, ∞)` with values in `(0, 1/2]` such that:
1. `0 < η t ≤ 1 / 2` and `η` is antitone on `[0, ∞)`;
2. `η(t + 1) / η(t) → 1` as `t → +∞` (so shifting height by `≤ 1` preserves the zero-free width);
3. `(η t)⁻¹ = O(log t)` as `t → +∞`. -/
def IsZeroFreeProfile (η : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 < η t) ∧
  (∀ t : ℝ, 0 ≤ t → η t ≤ 1 / 2) ∧
  AntitoneOn η (Ici 0) ∧
  Tendsto (fun t : ℝ ↦ η (t + 1) / η t) atTop (𝓝 1) ∧
  (fun t : ℝ ↦ (η t)⁻¹) =O[atTop] Real.log

/-- Definitional characterization of `IsZeroFreeProfile`. -/
@[simp, grind =]
theorem isZeroFreeProfile_iff (η : ℝ → ℝ) :
    IsZeroFreeProfile η ↔
      (∀ t : ℝ, 0 ≤ t → 0 < η t) ∧
      (∀ t : ℝ, 0 ≤ t → η t ≤ 1 / 2) ∧
      AntitoneOn η (Ici 0) ∧
      Tendsto (fun t : ℝ ↦ η (t + 1) / η t) atTop (𝓝 1) ∧
      (fun t : ℝ ↦ (η t)⁻¹) =O[atTop] Real.log := Iff.rfl

theorem IsZeroFreeProfile.pos {η : ℝ → ℝ} (h : IsZeroFreeProfile η) :
    ∀ t : ℝ, 0 ≤ t → 0 < η t := h.1

theorem IsZeroFreeProfile.le_half {η : ℝ → ℝ} (h : IsZeroFreeProfile η) :
    ∀ t : ℝ, 0 ≤ t → η t ≤ 1 / 2 := h.2.1

theorem IsZeroFreeProfile.antitone {η : ℝ → ℝ} (h : IsZeroFreeProfile η) :
    AntitoneOn η (Ici 0) := h.2.2.1

theorem IsZeroFreeProfile.ratio_tendsto {η : ℝ → ℝ} (h : IsZeroFreeProfile η) :
    Tendsto (fun t : ℝ ↦ η (t + 1) / η t) atTop (𝓝 1) := h.2.2.2.1

theorem IsZeroFreeProfile.inv_isBigO_log {η : ℝ → ℝ} (h : IsZeroFreeProfile η) :
    (fun t : ℝ ↦ (η t)⁻¹) =O[atTop] Real.log := h.2.2.2.2

/-- **Canonical classical zero-free profile** `η(t) = A / log (B * (|t| + 3))` satisfies
`IsZeroFreeProfile` whenever `0 < A`, `1 ≤ B`, and `A / log (3 * B) ≤ 1 / 2`. -/
theorem isZeroFreeProfile_classical {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B)
    (hsmall : A / Real.log (3 * B) ≤ 1 / 2) :
    IsZeroFreeProfile (fun t : ℝ ↦ A / Real.log (B * (|t| + 3))) := by
  have hlog3B : 1 ≤ Real.log (3 * B) := by
    have h1 : Real.exp 1 ≤ 3 * B := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlog_ge : ∀ t : ℝ, 0 ≤ t → Real.log (3 * B) ≤ Real.log (B * (|t| + 3)) := by
    intro t ht
    refine Real.log_le_log (by positivity) ?_
    rw [abs_of_nonneg ht]; nlinarith
  have hlog_pos : ∀ t : ℝ, 0 ≤ t → 0 < Real.log (B * (|t| + 3)) := fun t ht ↦
    lt_of_lt_of_le zero_lt_one (hlog3B.trans (hlog_ge t ht))
  refine ⟨fun t ht ↦ div_pos hA (hlog_pos t ht), fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left hA.le (lt_of_lt_of_le zero_lt_one hlog3B) (hlog_ge t ht)).trans
      hsmall
  · refine div_le_div_of_nonneg_left hA.le (hlog_pos t₁ ht₁) ?_
    refine Real.log_le_log (by positivity) ?_
    rw [abs_of_nonneg ht₁, abs_of_nonneg ht₂]; nlinarith
  · have hratio : (fun t : ℝ ↦ (A / Real.log (B * (|t + 1| + 3))) /
        (A / Real.log (B * (|t| + 3)))) =ᶠ[atTop]
        fun t : ℝ ↦ 1 - Real.log ((t + 4) / (t + 3)) / Real.log (B * (t + 4)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 ≤ t := by linarith
      have ht1 : 0 ≤ t + 1 := by linarith
      have hL1 : Real.log (B * (t + 3)) ≠ 0 := by
        simpa [abs_of_nonneg ht0] using (hlog_pos t ht0).ne'
      have hL2 : Real.log (B * (t + 4)) ≠ 0 := by
        have h := hlog_pos (t + 1) ht1
        rw [abs_of_nonneg ht1, show t + 1 + 3 = t + 4 by ring] at h
        exact h.ne'
      have hdiv : Real.log (B * (t + 4)) - Real.log (B * (t + 3)) =
          Real.log ((t + 4) / (t + 3)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp [show B ≠ 0 by linarith]
      rw [abs_of_nonneg ht0, abs_of_nonneg ht1, show t + 1 + 3 = t + 4 by ring]
      field_simp [hA.ne', hL1, hL2]
      linarith
    rw [tendsto_congr' hratio]
    have hsub_zero : Tendsto (fun t : ℝ ↦ Real.log ((t + 4) / (t + 3)) / Real.log (B * (t + 4)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ (1 : ℝ) / (t + 3)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have hpos1 : 0 < (t + 4) / (t + 3) := by positivity
        have hge1 : 1 ≤ (t + 4) / (t + 3) := (one_le_div (by positivity)).mpr (by linarith)
        have hlog_nn : 0 ≤ Real.log ((t + 4) / (t + 3)) := Real.log_nonneg hge1
        have hlog_le : Real.log ((t + 4) / (t + 3)) ≤ 1 / (t + 3) := by
          have := Real.log_le_sub_one_of_pos hpos1
          have heq : (t + 4) / (t + 3) - 1 = 1 / (t + 3) := by
            field_simp [show t + 3 ≠ 0 by linarith]; ring
          linarith
        have hden_ge : 1 ≤ Real.log (B * (t + 4)) := by
          have h := hlog_ge (t + 1) (by linarith)
          rw [abs_of_nonneg (by linarith : 0 ≤ t + 1), show t + 1 + 3 = t + 4 by ring] at h
          linarith
        rw [Real.norm_of_nonneg (div_nonneg hlog_nn (by linarith))]
        exact (div_le_self hlog_nn hden_ge).trans hlog_le
      · exact tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hsub_zero
  · refine IsBigO.of_bound ((Real.log B + Real.log 4 + 1) / A) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
    have ht1 : 1 ≤ t := (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1).trans ht
    have hlogt : 1 ≤ Real.log t := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht
    have hpos : 0 < Real.log (B * (t + 3)) := by
      simpa [abs_of_nonneg (by linarith : 0 ≤ t)] using hlog_pos t (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ t), inv_div,
      Real.norm_of_nonneg (div_nonneg hpos.le hA.le),
      Real.norm_of_nonneg (by linarith)]
    have hle : Real.log (B * (t + 3)) ≤ Real.log B + Real.log 4 + Real.log t := by
      have h1 : B * (t + 3) ≤ B * (4 * t) := by nlinarith
      calc Real.log (B * (t + 3))
          ≤ Real.log (B * (4 * t)) := Real.log_le_log (by positivity) h1
        _ = Real.log B + Real.log (4 * t) := Real.log_mul (by linarith) (by positivity)
        _ = Real.log B + Real.log 4 + Real.log t := by
            rw [Real.log_mul (by norm_num) (by linarith)]; ring
    have hB_nn : 0 ≤ Real.log B := Real.log_nonneg hB
    have h4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    calc Real.log (B * (t + 3)) / A
        ≤ (Real.log B + Real.log 4 + Real.log t) / A := div_le_div_of_nonneg_right hle hA.le
      _ ≤ ((Real.log B + Real.log 4 + 1) * Real.log t) / A := by
          refine div_le_div_of_nonneg_right ?_ hA.le
          nlinarith
      _ = (Real.log B + Real.log 4 + 1) / A * Real.log t := by ring

/-- **Concentric-disc logarithmic-derivative estimate (equations (B.6.1.17)–(B.6.1.20)).**
Let `w` be a unitary ideal weight of a number field `K`, `f : ℂ → ℂ` a function agreeing with
`LSeries (normCoeff K w.toIdealArithmeticFunction)` on `Re s > 1`, `η : ℝ → ℝ` a zero-free
profile (`IsZeroFreeProfile η`), and `α ∈ (0, 1)`. Suppose there exist `T₀ ≥ 2`, `C_grow > 0`,
`k_grow ≥ 0` such that on the zero-free domain
`Ω := {s : ℂ | 1 - η |s.im| < s.re ∧ T₀ < |s.im|}`:
- `f` is holomorphic and nowhere vanishing on `Ω`, and
- `‖f s‖ ≤ C_grow * |s.im| ^ k_grow` on `Ω`.

Then there exist `C > 0` and `T₁ ≥ max T₀ 2` such that for all `s : ℂ` with `T₁ ≤ |s.im|` and
`1 - α * η |s.im| ≤ s.re`,
`‖logDeriv f s‖ ≤ C * (Real.log |s.im|) ^ 2`. -/
theorem norm_logDeriv_le_log_sq_of_zeroFreeProfile
    (w : TauCeti.UnitaryIdealWeight K) {f : ℂ → ℂ}
    (hf_eq : Set.EqOn f (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction))
      {s : ℂ | 1 < s.re})
    {η : ℝ → ℝ} (hη : IsZeroFreeProfile η) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {T₀ C_grow k_grow : ℝ} (hT₀ : 2 ≤ T₀) (hCg : 0 < C_grow) (hkg : 0 ≤ k_grow)
    (hf_diff : DifferentiableOn ℂ f {s : ℂ | 1 - η |s.im| < s.re ∧ T₀ < |s.im|})
    (hf_ne : ∀ s : ℂ, 1 - η |s.im| < s.re → T₀ < |s.im| → f s ≠ 0)
    (hf_grow : ∀ s : ℂ, 1 - η |s.im| < s.re → T₀ < |s.im| →
      ‖f s‖ ≤ C_grow * |s.im| ^ k_grow) :
    ∃ C > (0 : ℝ), ∃ T₁ ≥ max T₀ 2, ∀ s : ℂ, T₁ ≤ |s.im| → 1 - α * η |s.im| ≤ s.re →
      ‖logDeriv f s‖ ≤ C * (Real.log |s.im|) ^ 2 := by
  set θ : ℝ := (1 + α) / 2
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  have hratio_ev : ∀ᶠ t : ℝ in atTop, θ < η (t + 1) / η t :=
    hη.ratio_tendsto.eventually (Ioi_mem_nhds hθ_lt)
  obtain ⟨Mη, hMη_pos, hMη_ev⟩ := hη.inv_isBigO_log.exists_pos
  obtain ⟨T_rat, hT_rat⟩ := eventually_atTop.mp hratio_ev
  obtain ⟨T_inv, hT_inv⟩ := eventually_atTop.mp hMη_ev.bound
  set T₁ : ℝ := max (max (T₀ + 2) (max T_rat T_inv)) (Real.exp 1 + 2)
  have hT₁_ge_T0 : max T₀ 2 ≤ T₁ := by
    have h1 : max T₀ 2 ≤ T₀ + 2 := max_le (by linarith) (by linarith)
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT₁_ge_T0_add : T₀ + 2 ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₁_ge_rat : T_rat ≤ T₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hT₁_ge_inv : T_inv ≤ T₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hT₁_ge_exp : Real.exp 1 + 2 ≤ T₁ := le_max_right _ _
  set C_U : ℝ := max (Real.log C_grow) 0 + k_grow * 2 + 1
  set C_V : ℝ := 4 * (Module.finrank ℚ K : ℝ) * Mη / α + 1
  have hC_U : 0 < C_U := by positivity
  have hC_V : 0 < C_V := by positivity
  set C_disc : ℝ := 8 * ((1 + 3 * α) / 2) / ((1 - α) / 2) ^ 2 * (C_U + C_V) * Mη
  set C_right : ℝ := 2 * (Module.finrank ℚ K : ℝ) * (3 + 2 * Mη / α) * (Mη / α) + 1
  set C : ℝ := max C_disc C_right + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C_disc := by
      dsimp only [C_disc]
      have h1a : 0 < 1 - α := sub_pos.mpr hα1
      positivity
    have h2 : 0 ≤ C_right := by positivity
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, T₁, hT₁_ge_T0, fun s hs_im hs_re ↦ ?_⟩
  set T : ℝ := |s.im|
  have hT_ge : T₁ ≤ T := hs_im
  have hT_ge_exp : Real.exp 1 + 2 ≤ T := hT₁_ge_exp.trans hT_ge
  have hT_gt_1 : 1 < T := by linarith [Real.exp_one_gt_d9]
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt_1
  have hT_nonneg : 0 ≤ T := hT_pos.le
  have hlogT_ge1 : 1 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ T)
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hlogT_ge1
  have hη_pos : 0 < η T := hη.pos T hT_nonneg
  have hη_half : η T ≤ 1 / 2 := hη.le_half T hT_nonneg
  have hinv_η : (η T)⁻¹ ≤ Mη * Real.log T := by
    have h := hT_inv T (hT₁_ge_inv.trans hT_ge)
    rwa [Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le),
      Real.norm_of_nonneg hlogT_pos.le] at h
  by_cases hgt : 1 + α * η T < s.re
  · have hs1 : 1 < s.re := by linarith [mul_pos hα0 hη_pos]
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs1
    have hev : f =ᶠ[𝓝 s] LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) :=
      Filter.eventually_of_mem hopen hf_eq
    have hld_eq : logDeriv f s =
        logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hld_eq]
    have hbd := norm_logDeriv_LSeries_unitary_le_of_one_lt_re w hs1
    have hinv_s : (s.re - 1)⁻¹ ≤ Mη / α * Real.log T := by
      have h1 : α * η T < s.re - 1 := by linarith
      calc (s.re - 1)⁻¹ ≤ (α * η T)⁻¹ := inv_anti₀ (mul_pos hα0 hη_pos) h1.le
        _ = (η T)⁻¹ / α := by rw [mul_inv, div_eq_mul_inv, mul_comm]
        _ ≤ (Mη * Real.log T) / α := div_le_div_of_nonneg_right hinv_η hα0.le
        _ = Mη / α * Real.log T := by ring
    have hdiv_s : 1 / (s.re - 1) ≤ Mη / α * Real.log T := by simpa [one_div] using hinv_s
    have h2div : 2 / (s.re - 1) ≤ (2 * Mη / α) * Real.log T := by
      have heq : 2 / (s.re - 1) = 2 * (1 / (s.re - 1)) := by ring
      have heq2 : 2 * (Mη / α * Real.log T) = (2 * Mη / α) * Real.log T := by ring
      linarith
    have h3_le : 3 + 2 / (s.re - 1) ≤ (3 + 2 * Mη / α) * Real.log T := by
      have h3 : (3 : ℝ) ≤ 3 * Real.log T := by linarith
      have hexp : (3 + 2 * Mη / α) * Real.log T = 3 * Real.log T + (2 * Mη / α) * Real.log T := by
        ring
      linarith
    have hprod_le : 2 * (Module.finrank ℚ K : ℝ) * (3 + 2 / (s.re - 1)) / (s.re - 1) ≤
        2 * (Module.finrank ℚ K : ℝ) * (3 + 2 * Mη / α) * (Mη / α) * (Real.log T) ^ 2 := by
      rw [div_eq_mul_inv]
      have hnn1 : 0 ≤ 2 * (Module.finrank ℚ K : ℝ) * (3 + 2 / (s.re - 1)) := by
        have hpos : 0 < s.re - 1 := sub_pos.mpr hs1
        positivity
      have hnn2 : 0 ≤ (3 + 2 * Mη / α) * Real.log T := by positivity
      calc 2 * (Module.finrank ℚ K : ℝ) * (3 + 2 / (s.re - 1)) * (s.re - 1)⁻¹
          ≤ (2 * (Module.finrank ℚ K : ℝ) * ((3 + 2 * Mη / α) * Real.log T)) *
              (Mη / α * Real.log T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3_le (by positivity)) hinv_s
              (inv_nonneg.mpr (sub_pos.mpr hs1).le) (by positivity)
        _ = 2 * (Module.finrank ℚ K : ℝ) * (3 + 2 * Mη / α) * (Mη / α) * (Real.log T) ^ 2 := by
            ring
    have hC_ge : 2 * (Module.finrank ℚ K : ℝ) * (3 + 2 * Mη / α) * (Mη / α) ≤ C := by
      dsimp only [C, C_right]; linarith [le_max_right C_disc C_right]
    exact hbd.trans (hprod_le.trans (mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)))
  · push Not at hgt
    set s₀ : ℂ := ((1 + α * η T : ℝ) : ℂ) + (s.im : ℂ) * I
    have hs₀_re : s₀.re = 1 + α * η T := by simp [s₀]
    have hs₀_im : s₀.im = s.im := by simp [s₀]
    set r₁ : ℝ := 2 * α * η T
    set r₂ : ℝ := (1 + 3 * α) / 2 * η T
    have hr₁_nn : 0 ≤ r₁ := by positivity
    have hr₁_lt_r₂ : r₁ < r₂ := by
      dsimp only [r₁, r₂]
      nlinarith
    have hr₂_lt_one : r₂ < 1 := by
      dsimp only [r₂]
      have h1 : (1 + 3 * α) / 2 < 2 := by linarith
      nlinarith
    have hs_in_D1 : s ∈ closedBall s₀ r₁ := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : s - s₀ = ((s.re - (1 + α * η T) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hs₀_re, hs₀_im]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      dsimp only [r₁]
      constructor <;> linarith
    have hD₂_sub : ∀ z ∈ ball s₀ r₂, 1 - η |z.im| < z.re ∧ T₀ < |z.im| := by
      intro z hz
      have hdist : ‖z - s₀‖ < r₂ := by simpa only [mem_ball, dist_eq_norm] using hz
      have hre_dist : |z.re - (1 + α * η T)| < r₂ := by
        have h := (Complex.abs_re_le_norm (z - s₀)).trans_lt hdist
        rwa [Complex.sub_re, hs₀_re] at h
      have him_dist : |z.im - s.im| < r₂ := by
        have h := (Complex.abs_im_le_norm (z - s₀)).trans_lt hdist
        rwa [Complex.sub_im, hs₀_im] at h
      have him_abs : |(|z.im| - T)| < 1 := by
        have h1 : |(|z.im| - |s.im|)| ≤ |z.im - s.im| := abs_abs_sub_abs_le_abs_sub z.im s.im
        exact (h1.trans_lt him_dist).trans hr₂_lt_one
      have hzim_lo : T - 1 < |z.im| := by linarith [(abs_lt.mp him_abs).1]
      have hzim_hi : |z.im| < T + 1 := by linarith [(abs_lt.mp him_abs).2]
      refine ⟨?_, by linarith [hT₁_ge_T0_add, hT_ge, hzim_lo]⟩
      have hη_mono : η (T + 1) ≤ η |z.im| :=
        hη.antitone (Set.mem_Ici.mpr (abs_nonneg z.im)) (Set.mem_Ici.mpr (by linarith)) hzim_hi.le
      have hrat : θ * η T < η (T + 1) := by
        have h := hT_rat T (hT₁_ge_rat.trans hT_ge)
        rwa [lt_div_iff₀ hη_pos] at h
      have hre_lo : 1 + α * η T - r₂ < z.re := by linarith [(abs_lt.mp hre_dist).1]
      have hcalc : 1 - θ * η T = 1 + α * η T - r₂ := by dsimp only [θ, r₂]; ring
      linarith
    have hg_diff : DifferentiableOn ℂ f (ball s₀ r₂) :=
      hf_diff.mono fun z hz ↦ hD₂_sub z hz
    have hg_ne : ∀ z ∈ ball s₀ r₂, f z ≠ 0 := fun z hz ↦
      hf_ne z (hD₂_sub z hz).1 (hD₂_sub z hz).2
    have hU : ∀ z ∈ ball s₀ r₂, Real.log ‖f z‖ ≤ C_U * Real.log T := by
      intro z hz
      have hzΩ := hD₂_sub z hz
      have hgrow := hf_grow z hzΩ.1 hzΩ.2
      have hdist : ‖z - s₀‖ < r₂ := by simpa only [mem_ball, dist_eq_norm] using hz
      have him_dist : |z.im - s.im| < 1 := by
        have h := (Complex.abs_im_le_norm (z - s₀)).trans_lt hdist
        rw [Complex.sub_im, hs₀_im] at h
        exact h.trans hr₂_lt_one
      have hzim_hi : |z.im| ≤ T + 1 := by
        have h1 : |(|z.im| - |s.im|)| ≤ |z.im - s.im| := abs_abs_sub_abs_le_abs_sub z.im s.im
        linarith [(abs_lt.mp (h1.trans_lt him_dist)).2]
      have hzim_pos : 0 < |z.im| := by linarith [hzΩ.2, hT₀]
      have hT1_le : T + 1 ≤ T ^ (2 : ℕ) := by
        have hT2 : 2 ≤ T := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have hlog_zim : Real.log |z.im| ≤ 2 * Real.log T := by
        calc Real.log |z.im| ≤ Real.log (T + 1) := Real.log_le_log hzim_pos hzim_hi
          _ ≤ Real.log (T ^ (2 : ℕ)) := Real.log_le_log (by linarith) hT1_le
          _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
      have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr (hg_ne z hz)
      have hstep_log : Real.log C_grow + k_grow * Real.log |z.im| ≤
          max (Real.log C_grow) 0 + k_grow * (2 * Real.log T) :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left hlog_zim hkg)
      have hCU_step : max (Real.log C_grow) 0 + k_grow * (2 * Real.log T) ≤ C_U * Real.log T := by
        have hnn : 0 ≤ max (Real.log C_grow) 0 := le_max_right _ _
        have h1 : max (Real.log C_grow) 0 ≤ max (Real.log C_grow) 0 * Real.log T :=
          le_mul_of_one_le_right hnn hlogT_ge1
        have h2 : C_U * Real.log T =
            max (Real.log C_grow) 0 * Real.log T + k_grow * (2 * Real.log T) + Real.log T := by
          dsimp only [C_U]; ring
        linarith
      calc Real.log ‖f z‖
          ≤ Real.log (C_grow * |z.im| ^ k_grow) := Real.log_le_log hfz_pos hgrow
        _ = Real.log C_grow + k_grow * Real.log |z.im| := by
            rw [Real.log_mul hCg.ne' (Real.rpow_pos_of_pos hzim_pos k_grow).ne',
              Real.log_rpow hzim_pos]
        _ ≤ max (Real.log C_grow) 0 + k_grow * (2 * Real.log T) := hstep_log
        _ ≤ C_U * Real.log T := hCU_step
    have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith [mul_pos hα0 hη_pos]
    have hs₀_le2 : s₀.re ≤ 2 := by rw [hs₀_re]; nlinarith
    have hV : -(C_V * Real.log T) ≤ Real.log ‖f s₀‖ := by
      have hsum_id := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re w hs₀_gt1
      rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum_id
      have hexp : Complex.exp (w.1.primePowSum s₀) = f s₀ := by
        rw [hf_eq hs₀_gt1, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
          TauCeti.MultiplicativeIdealWeight.primePowSum_def]
        exact w.1.exp_tsum_prime_pow_eq_LSeries hsum_id
      have hlog_eq : Real.log ‖f s₀‖ = (w.1.primePowSum s₀).re := by
        rw [← hexp, Complex.norm_exp, Real.log_exp]
      rw [hlog_eq]
      have hnorm_p := norm_primePowSum_unitary_le_div w hs₀_gt1 hs₀_le2
      have hs₀_sub : s₀.re - 1 = α * η T := by rw [hs₀_re]; ring
      rw [hs₀_sub] at hnorm_p
      have hle_CV : 4 * (Module.finrank ℚ K : ℝ) / (α * η T) ≤ C_V * Real.log T := by
        calc 4 * (Module.finrank ℚ K : ℝ) / (α * η T)
            = (4 * (Module.finrank ℚ K : ℝ) / α) * (η T)⁻¹ := by
                rw [div_mul_eq_div_div, div_eq_mul_inv]
          _ ≤ (4 * (Module.finrank ℚ K : ℝ) / α) * (Mη * Real.log T) :=
                mul_le_mul_of_nonneg_left hinv_η (by positivity)
          _ = (4 * (Module.finrank ℚ K : ℝ) * Mη / α) * Real.log T := by ring
          _ ≤ C_V * Real.log T := by
                have h1 : 4 * (Module.finrank ℚ K : ℝ) * Mη / α ≤ C_V := by
                  dsimp only [C_V]; linarith
                exact mul_le_mul_of_nonneg_right h1 hlogT_pos.le
      have hre_ge : -‖w.1.primePowSum s₀‖ ≤ (w.1.primePowSum s₀).re :=
        neg_le_of_abs_le (Complex.abs_re_le_norm _)
      linarith
    have hbc := norm_logDeriv_le_of_zeroFree_ball hr₁_nn hr₁_lt_r₂ hg_diff hg_ne hU hV hs_in_D1
    have hr_sub : r₂ - r₁ = (1 - α) / 2 * η T := by dsimp only [r₁, r₂]; ring
    have hbc_simp : 8 * r₂ / (r₂ - r₁) ^ 2 * (C_U * Real.log T - -(C_V * Real.log T)) =
        8 * ((1 + 3 * α) / 2) / ((1 - α) / 2) ^ 2 * (C_U + C_V) * (η T)⁻¹ * Real.log T := by
      rw [hr_sub]
      dsimp only [r₂]
      have hηne : η T ≠ 0 := hη_pos.ne'
      have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
      field_simp [hηne, h1a]
      ring
    rw [hbc_simp] at hbc
    have hcoeff_nn : 0 ≤ 8 * ((1 + 3 * α) / 2) / ((1 - α) / 2) ^ 2 * (C_U + C_V) := by
      have h1a : 0 < 1 - α := sub_pos.mpr hα1
      positivity
    have hstep1 : 8 * ((1 + 3 * α) / 2) / ((1 - α) / 2) ^ 2 * (C_U + C_V) *
        (η T)⁻¹ * Real.log T ≤ C_disc * (Real.log T) ^ 2 := by
      calc 8 * ((1 + 3 * α) / 2) / ((1 - α) / 2) ^ 2 * (C_U + C_V) * (η T)⁻¹ * Real.log T
          ≤ 8 * ((1 + 3 * α) / 2) / ((1 - α) / 2) ^ 2 * (C_U + C_V) *
              (Mη * Real.log T) * Real.log T :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_η hcoeff_nn) hlogT_pos.le
        _ = C_disc * (Real.log T) ^ 2 := by dsimp only [C_disc]; ring
    have hC_ge : C_disc ≤ C := by dsimp only [C]; linarith [le_max_left C_disc C_right]
    exact hbc.trans (hstep1.trans (mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)))

end TauCeti.LFunctions
