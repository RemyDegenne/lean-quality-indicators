/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.EakinSathaye
public import Mathlib.RingTheory.Flat.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.Module.SpanRank

/-!
# One-Dimensional Hilbert–Samuel Multiplicity and Nagata's Rational Extension

This module develops degree-`1` Hilbert–Samuel polynomials and multiplicities, Nagata's faithfully
flat rational extension `IsLocalRing.NagataExtension`, unconditional existence and exact additivity
of degree-`1` Hilbert–Samuel multiplicities over Noetherian local rings of Krull dimension at most
`1`, and the rank-multiplicity formula over one-dimensional local domains.

## Main declarations

* `Ideal.Filtration.hilbertBinomEval_one`, `Module.length_quotient_smul_of_isSMulRegular`,
  `Ideal.IsReductionOn.hasHilbertCoeffs_adicFiltration_one`,
  `Ideal.IsReductionOn.hilbertCoeff_adicFiltration_one_zero`,
  `Ideal.IsReductionOn.hilbertCoeff_adicFiltration_one_one`,
  `Ideal.hilbertCoeff_adicFiltration_span_singleton_one_zero`,
  `Ideal.hilbertCoeff_adicFiltration_one_zero_anti`: degree-`1` binomial Hilbert evaluations,
  regular principal reduction formulas for `e_0` and `e_1`, and antitonicity in the ideal.
* `IsLocalRing.baseChangeQuotientSMulEquiv`, `IsLocalRing.NagataExtension`,
  `IsLocalRing.maximalIdeal_nagataExtension`, `IsLocalRing.instIsLocalHomAlgebraMapNagataExtension`,
  `IsLocalRing.instInfiniteResidueFieldNagataExtension`,
  `IsLocalRing.length_baseChange_eq_of_map_maximalIdeal_eq`: Nagata's faithfully flat local
  extension `R(X)` with infinite residue field and unramified flat base-change length invariance.
* `IsLocalRing.exists_hasHilbertCoeffs_adicFiltration_one`,
  `IsLocalRing.hilbertCoeff_adicFiltration_one_zero_eq_add_of_exact`,
  `IsLocalRing.hilbertCoeff_adicFiltration_one_zero_eq_zero_of_length_ne_top`,
  `IsLocalRing.hilbertCoeff_maximalIdeal_le_length_quotient_span_singleton`,
  `IsLocalRing.hilbertCoeff_adicFiltration_one_zero_eq_finrank_mul`: unconditional degree-`1`
  Hilbert–Samuel polynomial existence (without infinite-residue-field assumptions), short-exact
  additivity, torsion/finite-length vanishing, and domain rank-multiplicity formula.
* `IsLocalRing.hilbertCoeff_maximalIdeal_powerSeries_rat`,
  `IsLocalRing.hilbertCoeff_maximalIdeal_zmod_four`: concrete `[Nontrivial]` witnesses.
-/

public section

open Polynomial
open scoped nonZeroDivisors Pointwise TensorProduct

/-! ### 1. Degree-`1` binomial Hilbert evaluations and principal-reduction multiplicity -/

section PrincipalReductionMultiplicity

namespace Ideal.Filtration

/-- At degree `1`, `hilbertBinomEval 1 e n = e 0 * (n + 1 : ℤ) - e 1`. -/
@[simp, grind =]
theorem hilbertBinomEval_one (e : ℕ → ℤ) (n : ℕ) :
    hilbertBinomEval 1 e n = e 0 * (n + 1 : ℤ) - e 1 := by
  rw [hilbertBinomEval_succ_apply 0, Finset.sum_range_one]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [Nat.choose_one_right]
  push_cast
  ring

end Ideal.Filtration

/-- Uniform regular scalar-multiplication length identity: if `x : R` is `M`-regular and both
`M ⧸ N` and `M ⧸ (x • ⊤)` have finite `R`-length, then `N ⧸ x • N` has the same `R`-length as
`M ⧸ (x • ⊤)`. -/
theorem Module.length_quotient_smul_of_isSMulRegular {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) {x : R} (hx : IsSMulRegular M x)
    (hMN : Module.length R (M ⧸ N) ≠ ⊤)
    (_hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤) :
    Module.length R (↥N ⧸ (x • N).comap N.subtype) =
      Module.length R (M ⧸ (x • (⊤ : Submodule R M))) := by
  have hxN_le_N : x • N ≤ N := Submodule.smul_le_self_of_tower x N
  have hxN_le_xM : x • N ≤ x • (⊤ : Submodule R M) := smul_mono_right x le_top
  have hchain1 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hxN_le_N
  have hchain2 := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hxN_le_xM
  let φ : M →ₗ[R] ↥(x • (⊤ : Submodule R M)) :=
    (LinearMap.lsmul R M x).codRestrict (x • ⊤) fun m ↦
      (TauCeti.range_lsmul_eq_smul_top (M := M) x).symm ▸ ⟨m, rfl⟩
  have hφ_surj : Function.Surjective φ := fun ⟨_, hm⟩ ↦ by
    obtain ⟨m, rfl⟩ := (TauCeti.range_lsmul_eq_smul_top (M := M) x).symm ▸ hm
    exact ⟨m, rfl⟩
  let π : M →ₗ[R] ↥(x • (⊤ : Submodule R M)) ⧸ (x • N).comap (x • (⊤ : Submodule R M)).subtype :=
    Submodule.mkQ _ ∘ₗ φ
  have hker : LinearMap.ker π = N := by
    ext m
    simp only [π, φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.codRestrict_apply, LinearMap.lsmul_apply,
      ← TauCeti.map_lsmul_eq_smul N x, Submodule.mem_map]
    exact ⟨fun ⟨n, hn, hxn⟩ ↦ hx hxn ▸ hn, fun hm ↦ ⟨m, hm, rfl⟩⟩
  have heq_quot :
      Module.length R
        (↥(x • (⊤ : Submodule R M)) ⧸ (x • N).comap (x • (⊤ : Submodule R M)).subtype) =
      Module.length R (M ⧸ N) := by
    have hπ_surj : Function.Surjective π := (Submodule.mkQ_surjective _).comp hφ_surj
    have he := LinearMap.quotKerEquivOfSurjective π hπ_surj
    rw [← he.length_eq, hker]
  have hsum :
      Module.length R (↥N ⧸ (x • N).comap N.subtype) + Module.length R (M ⧸ N) =
      Module.length R (M ⧸ (x • (⊤ : Submodule R M))) + Module.length R (M ⧸ N) := by
    rw [← hchain1, hchain2, heq_quot, add_comm]
  exact WithTop.add_right_cancel hMN hsum

namespace Ideal

section PrincipalReductionFormulas

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma span_singleton_smul_eq {x : R} (N : Submodule R M) :
    (Ideal.span {x}) • N = x • N :=
  Submodule.ideal_span_singleton_smul x N

/-- If `Ideal.span {x}` is a reduction of `I` on `M` with `x` `M`-regular, `M ⧸ (x • ⊤)` of finite
length, and `M ⧸ (I ^ n • ⊤)` of finite length for every `n`, then `I.adicFiltration M` admits
degree-`1` Hilbert coefficients with `e_0 = ℓ_R(M ⧸ x M)` and
`e_1 = r * ℓ_R(M ⧸ x M) - ℓ_R(M ⧸ I ^ r M)`, where `r = (Ideal.span {x}).reductionNumberOn I M`. -/
theorem IsReductionOn.hasHilbertCoeffs_adicFiltration_one {I : Ideal R} {x : R}
    (hred : (Ideal.span {x}).IsReductionOn I M) (hx : IsSMulRegular M x)
    (hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤)
    (hfin : ∀ n : ℕ, Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) ≠ ⊤) :
    let r := (Ideal.span {x}).reductionNumberOn I M
    let L : ℤ := (Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat
    let Lr : ℤ := (Module.length R (M ⧸ (I ^ r • (⊤ : Submodule R M)))).toNat
    (I.adicFiltration M).HasHilbertCoeffs 1
      (fun i ↦ if i = 0 then L else (r : ℤ) * L - Lr) := by
  set r := (Ideal.span {x}).reductionNumberOn I M
  have hstep : ∀ k ≥ r,
      Module.length R (M ⧸ (I ^ (k + 1) • (⊤ : Submodule R M))) =
        Module.length R (M ⧸ (x • (⊤ : Submodule R M))) +
          Module.length R (M ⧸ (I ^ k • (⊤ : Submodule R M))) := fun k hk ↦ by
    have hsmul : x • (I ^ k • (⊤ : Submodule R M)) = I ^ (k + 1) • ⊤ := by
      rw [← span_singleton_smul_eq]
      exact IsReductionOn.smul_pow_eq_of_ge hred.reductionNumberOn_spec hk
    have hle : I ^ (k + 1) • (⊤ : Submodule R M) ≤ I ^ k • ⊤ := by
      simpa only [Ideal.adicFiltration_N] using (I.adicFiltration M).mono k
    rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add hle, ← hsmul,
      Module.length_quotient_smul_of_isSMulRegular (I ^ k • ⊤) hx (hfin k) hMx]
  have hind : ∀ m : ℕ,
      Module.length R (M ⧸ (I ^ (r + m) • (⊤ : Submodule R M))) =
        (m : ℕ∞) * Module.length R (M ⧸ (x • (⊤ : Submodule R M))) +
          Module.length R (M ⧸ (I ^ r • (⊤ : Submodule R M))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show r + (m + 1) = (r + m) + 1 by omega, hstep (r + m) (Nat.le_add_right r m), ih,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      ac_rfl
  rw [Ideal.Filtration.hasHilbertCoeffs_iff]
  refine ⟨fun n ↦ by rw [Ideal.adicFiltration_N]; exact hfin (n + 1), r, fun n hn ↦ ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn1 : n + 1 = r + (m + 1) := by omega
  have hlen_eq := hind (m + 1)
  rw [← hn1] at hlen_eq
  rw [Ideal.adicFiltration_N]
  have hcast : ((Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat : ℕ∞) =
      ((m + 1 : ℕ) : ℕ∞) * ((Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat : ℕ∞) +
        ((Module.length R (M ⧸ (I ^ r • (⊤ : Submodule R M)))).toNat : ℕ∞) := by
    rw [ENat.natCast_toNat (hfin (n + 1)), ENat.natCast_toNat hMx, ENat.natCast_toNat (hfin r)]
    exact hlen_eq
  rw [← Nat.cast_mul, ← Nat.cast_add] at hcast
  have hnat : (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat =
      (m + 1) * (Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat +
        (Module.length R (M ⧸ (I ^ r • (⊤ : Submodule R M)))).toNat :=
    Nat.cast_injective hcast
  rw [hnat, Ideal.Filtration.hilbertBinomEval_one]
  simp only [↓reduceIte, one_ne_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  subst hm
  push_cast
  ring

/-- Multiplicity formula for a regular principal reduction: if `Ideal.span {x}` is a reduction of
`I` on `M` with `IsSMulRegular M x`, then `e_0(I; M) = ℓ_R(M ⧸ x M)`. -/
theorem IsReductionOn.hilbertCoeff_adicFiltration_one_zero {I : Ideal R} {x : R}
    (hred : (Ideal.span {x}).IsReductionOn I M) (hx : IsSMulRegular M x)
    (hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤)
    (hfin : ∀ n : ℕ, Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) ≠ ⊤) :
    (I.adicFiltration M).hilbertCoeff 1 0 =
      ((Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat : ℤ) := by
  simpa using (hred.hasHilbertCoeffs_adicFiltration_one hx hMx hfin).hilbertCoeff_eq (Nat.zero_le 1)

/-- First Hilbert coefficient `e_1(I; M)` for a regular principal reduction `Ideal.span {x}` of `I`
on `M`. -/
theorem IsReductionOn.hilbertCoeff_adicFiltration_one_one {I : Ideal R} {x : R}
    (hred : (Ideal.span {x}).IsReductionOn I M) (hx : IsSMulRegular M x)
    (hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤)
    (hfin : ∀ n : ℕ, Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) ≠ ⊤) :
    (I.adicFiltration M).hilbertCoeff 1 1 =
      ((Ideal.span {x}).reductionNumberOn I M : ℤ) *
          ((Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat : ℤ) -
        ((Module.length R
            (M ⧸ (I ^ ((Ideal.span {x}).reductionNumberOn I M) • (⊤ : Submodule R M)))).toNat :
          ℤ) := by
  simpa using (hred.hasHilbertCoeffs_adicFiltration_one hx hMx hfin).hilbertCoeff_eq le_rfl

/-- For an `M`-regular element `x : R` with `Module.length R (M ⧸ (x • ⊤)) ≠ ⊤`, the principal
adic filtration `(Ideal.span {x}).adicFiltration M` has `e_0((x); M) = ℓ_R(M ⧸ x M)`. -/
theorem hilbertCoeff_adicFiltration_span_singleton_one_zero {x : R} (hx : IsSMulRegular M x)
    (hMx : Module.length R (M ⧸ (x • (⊤ : Submodule R M))) ≠ ⊤) :
    ((Ideal.span {x}).adicFiltration M).hilbertCoeff 1 0 =
      ((Module.length R (M ⧸ (x • (⊤ : Submodule R M)))).toNat : ℤ) := by
  refine ((Ideal.span {x}).isReductionOn_self M).hilbertCoeff_adicFiltration_one_zero hx hMx
    fun n ↦ ?_
  rw [Ideal.span_singleton_pow, span_singleton_smul_eq]
  exact ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top n) hMx)
    (IsLocalRing.length_quotient_pow_smul_top_le x n)

/-- Antitonicity of degree-`1` Hilbert–Samuel multiplicity in the ideal: if `J ≤ I` and both
`I.adicFiltration M` and `J.adicFiltration M` admit degree-`1` Hilbert coefficients, then
`e_0(I; M) ≤ e_0(J; M)`. -/
theorem hilbertCoeff_adicFiltration_one_zero_anti {J I : Ideal R} (hJI : J ≤ I)
    {eJ eI : ℕ → ℤ} (hJ : (J.adicFiltration M).HasHilbertCoeffs 1 eJ)
    (hI : (I.adicFiltration M).HasHilbertCoeffs 1 eI) :
    (I.adicFiltration M).hilbertCoeff 1 0 ≤ (J.adicFiltration M).hilbertCoeff 1 0 := by
  rw [hI.hilbertCoeff_eq (Nat.zero_le 1), hJ.hilbertCoeff_eq (Nat.zero_le 1)]
  obtain ⟨NJ, hNJ⟩ := hJ.exists_natCast_toNat_eq
  obtain ⟨NI, hNI⟩ := hI.exists_natCast_toNat_eq
  by_contra! hlt
  set N : ℕ := max (max NJ NI) (Int.natAbs (eI 1 - eJ 1) + 1)
  have hle_len : Module.length R (M ⧸ (I ^ (N + 1) • (⊤ : Submodule R M))) ≤
      Module.length R (M ⧸ (J ^ (N + 1) • (⊤ : Submodule R M))) :=
    TauCeti.length_quotient_anti (Submodule.smul_mono_left (Ideal.pow_right_mono hJI (N + 1)))
  have hJ_fin : Module.length R (M ⧸ (J ^ (N + 1) • (⊤ : Submodule R M))) ≠ ⊤ := by
    have h := hJ.length_quotient_ne_top N
    rwa [Ideal.adicFiltration_N] at h
  have hle_nat : (Module.length R (M ⧸ (I ^ (N + 1) • (⊤ : Submodule R M)))).toNat ≤
      (Module.length R (M ⧸ (J ^ (N + 1) • (⊤ : Submodule R M)))).toNat :=
    ENat.toNat_le_toNat hle_len hJ_fin
  have hle_int : ((Module.length R (M ⧸ (I ^ (N + 1) • (⊤ : Submodule R M)))).toNat : ℤ) ≤
      ((Module.length R (M ⧸ (J ^ (N + 1) • (⊤ : Submodule R M)))).toNat : ℤ) := by
    exact_mod_cast hle_nat
  have hIN := hNI N ((le_max_right NJ NI).trans (le_max_left _ _))
  have hJN := hNJ N ((le_max_left NJ NI).trans (le_max_left _ _))
  rw [Ideal.adicFiltration_N] at hIN hJN
  rw [hIN, hJN, Ideal.Filtration.hilbertBinomEval_one,
    Ideal.Filtration.hilbertBinomEval_one] at hle_int
  have hdiff : (N + 1 : ℤ) ≤ (eI 0 - eJ 0) * (N + 1 : ℤ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by omega : 1 ≤ eI 0 - eJ 0) (by omega)
  have hN_gt : eI 1 - eJ 1 < (N + 1 : ℤ) := by
    have h1 : (Int.natAbs (eI 1 - eJ 1) + 1 : ℕ) ≤ N := le_max_right _ _
    have h2 : eI 1 - eJ 1 ≤ (Int.natAbs (eI 1 - eJ 1) : ℤ) := Int.le_natAbs
    omega
  linarith

end PrincipalReductionFormulas

end Ideal

end PrincipalReductionMultiplicity

/-! ### 2. Nagata's extension `R(X)` and unramified flat base-change length invariance -/

section NagataAndFlatBaseChange

namespace IsLocalRing

section BaseChangeQuotient

/-- Canonical `S`-linear isomorphism `(S ⊗[R] M) ⧸ (J S • ⊤) ≃ₗ[S] S ⊗[R] (M ⧸ (J • ⊤))` for
base change along `R → S` and any ideal `J : Ideal R`. -/
noncomputable def baseChangeQuotientSMulEquiv {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] (J : Ideal R) :
    ((S ⊗[R] M) ⧸ ((J.map (algebraMap R S)) • (⊤ : Submodule S (S ⊗[R] M)))) ≃ₗ[S]
      S ⊗[R] (M ⧸ (J • (⊤ : Submodule R M))) := by
  let pS : Submodule S (S ⊗[R] M) := (J.map (algebraMap R S)) • ⊤
  let pR : Submodule R M := J • ⊤
  let fwd0 : S ⊗[R] M →ₗ[S] S ⊗[R] (M ⧸ pR) :=
    TensorProduct.AlgebraTensorModule.lTensor S S pR.mkQ
  have hker : pS ≤ LinearMap.ker fwd0 := by
    refine Submodule.smul_le.mpr fun a ha z _ ↦ ?_
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by
        rw [add_smul, LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp hu,
          LinearMap.mem_ker.mp hv, add_zero])
      (fun s u _ hu ↦ by
        rw [smul_eq_mul, mul_smul, LinearMap.mem_ker, map_smul, LinearMap.mem_ker.mp hu,
          smul_zero])
      ha
    rintro _ ⟨r, hr, rfl⟩
    refine TensorProduct.inductionOn z (fun s m ↦ ?_) fun u v hu hv ↦ by
      rw [smul_add, LinearMap.mem_ker, map_add, LinearMap.mem_ker.mp hu,
        LinearMap.mem_ker.mp hv, add_zero]
    rw [LinearMap.mem_ker, TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def,
      TensorProduct.smul_tmul]
    change s ⊗ₜ[R] pR.mkQ (r • m) = 0
    have hrm : pR.mkQ (r • m) = 0 :=
      (Submodule.Quotient.mk_eq_zero pR).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)
    rw [hrm, TensorProduct.tmul_zero]
  let bwdStep (s : S) : M ⧸ pR →ₗ[R] (S ⊗[R] M) ⧸ pS :=
    pR.liftQ ((pS.mkQ.restrictScalars R).comp (TensorProduct.mk R S M s)) fun m hm ↦ by
      refine Submodule.smul_induction_on hm (fun r hr x _ ↦ ?_) fun u v hu hv ↦ by
        rw [LinearMap.mem_ker] at hu hv ⊢; rw [map_add, hu, hv, add_zero]
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
        TensorProduct.mk_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (algebraMap R S) hr) Submodule.mem_top
  let bwdBil : S →ₗ[S] (M ⧸ pR) →ₗ[R] (S ⊗[R] M) ⧸ pS :=
    { toFun := bwdStep
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨m, rfl⟩ := pR.mkQ_surjective q
        change pS.mkQ ((s₁ + s₂) ⊗ₜ[R] m) = pS.mkQ (s₁ ⊗ₜ[R] m) + pS.mkQ (s₂ ⊗ₜ[R] m)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun c s ↦ LinearMap.ext fun q ↦ by
        obtain ⟨m, rfl⟩ := pR.mkQ_surjective q
        change pS.mkQ ((c • s) ⊗ₜ[R] m) = c • pS.mkQ (s ⊗ₜ[R] m)
        rw [← TensorProduct.smul_tmul', map_smul] }
  let bwd : S ⊗[R] (M ⧸ pR) →ₗ[S] (S ⊗[R] M) ⧸ pS :=
    TensorProduct.AlgebraTensorModule.lift bwdBil
  exact LinearEquiv.ofLinearMap (pS.liftQ fwd0 hker) bwd
    (TensorProduct.AlgebraTensorModule.ext fun s q ↦ by
      obtain ⟨m, rfl⟩ := pR.mkQ_surjective q; rfl)
    (LinearMap.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := pS.mkQ_surjective q
      refine TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun u v h1 h2 ↦ ?_
      change (bwd.comp (pS.liftQ fwd0 hker)) (pS.mkQ u + pS.mkQ v) = pS.mkQ u + pS.mkQ v
      rw [map_add]
      exact congrArg₂ (· + ·) h1 h2)

/-- Along a flat local homomorphism `R → S` satisfying `(maximalIdeal R).map (algebraMap R S) =
maximalIdeal S`, tensoring preserves the length of every finite-length `R`-module `L`. -/
theorem length_baseChange_eq_of_map_maximalIdeal_eq {R S L : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Flat R S]
    (hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) [AddCommGroup L] [Module R L]
    (hL : Module.length R L ≠ ⊤) :
    Module.length S (S ⊗[R] L) = Module.length R L := by
  have hk : (Module.length R L).toNat = (Module.length R L).toNat := rfl
  set k := (Module.length R L).toNat
  have hLk : Module.length R L = (k : ℕ∞) := (ENat.natCast_toNat hL).symm
  clear_value k; clear hk hL
  induction k generalizing L with
  | zero =>
    have : Subsingleton L := Module.length_eq_zero_iff.mp (by simpa using hLk)
    have : Subsingleton (S ⊗[R] L) := inferInstance
    rw [hLk, Nat.cast_zero, Module.length_eq_zero_iff.mpr inferInstance]
  | succ m ih =>
    have hL_fin : Module.length R L ≠ ⊤ := by rw [hLk]; exact ENat.natCast_ne_top (m + 1)
    have hfinLen : IsFiniteLength R L := Module.length_ne_top_iff.mp hL_fin
    have : IsArtinian R L := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfinLen).2
    have : Nontrivial L := by
      rw [← not_subsingleton_iff_nontrivial, ← Module.length_eq_zero_iff (R := R), hLk]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    obtain ⟨K, hK_ne, hK_min'⟩ :=
      IsArtinian.set_has_minimal {N : Submodule R L | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
    have hK_min : ∀ N : Submodule R L, N < K → N = ⊥ := fun N hlt ↦ by
      by_contra hN
      exact hK_min' N hN hlt
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
    let φ : R →ₗ[R] K := (LinearMap.toSpanSingleton R L y).codRestrict K fun r ↦ K.smul_mem r hyK
    have hφ_surj : Function.Surjective φ := by
      have hspan_le : Submodule.span R {y} ≤ K := (Submodule.span_singleton_le_iff_mem y K).mpr hyK
      have hspan_ne : Submodule.span R {y} ≠ ⊥ := by
        intro hbot
        exact hy0 ((Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_span_singleton_self y))
      have hspan_eq : Submodule.span R {y} = K := by
        rcases eq_or_lt_of_le hspan_le with heq | hlt
        · exact heq
        · exact False.elim (hspan_ne (hK_min _ hlt))
      rintro ⟨z, hz⟩
      rw [← hspan_eq, Submodule.mem_span_singleton] at hz
      obtain ⟨r, rfl⟩ := hz
      exact ⟨r, rfl⟩
    have hker_max : LinearMap.ker φ = maximalIdeal R := by
      have hne_top : LinearMap.ker φ ≠ ⊤ := fun htop ↦ hy0 <| by
        have h1 : (1 : R) ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
        have hval : (φ 1 : L) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp h1)
        have h1y : (φ 1 : L) = y := one_smul R y
        exact h1y.symm.trans hval
      refine (maximalIdeal.isMaximal R).eq_of_le hne_top ?_ |> Eq.symm
      by_contra hnot_le
      obtain ⟨r, hr_max, hr_nker⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      let Rr : Submodule R L :=
        Submodule.map K.subtype (LinearMap.range (φ.comp (LinearMap.lsmul R R r)))
      have hlt_K : Rr ≤ K := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      have hne_bot : Rr ≠ ⊥ := by
        intro hbot
        apply hr_nker
        rw [LinearMap.mem_ker]
        have hmem : (φ r : L) ∈ Rr := ⟨φ r, ⟨1, by simp⟩, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      have heq_K : Rr = K := by
        rcases eq_or_lt_of_le hlt_K with heq | hlt
        · exact heq
        · exact False.elim (hne_bot (hK_min _ hlt))
      have hy_mem : y ∈ Rr := heq_K.symm ▸ hyK
      obtain ⟨z, ⟨a, haz⟩, hzy⟩ := hy_mem
      have hsub : r * a - 1 ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        apply Subtype.ext
        have hval : (φ (r * a) : L) = y := by
          have hz' : φ (r * a) = z := by simpa [LinearMap.lsmul_apply] using haz
          rw [hz']; exact hzy
        have h1y : (φ 1 : L) = y := one_smul R y
        exact hval.trans h1y.symm
      have hunit : IsUnit (r * a - 1) := by
        have h1 : r * a ∈ maximalIdeal R := (maximalIdeal R).mul_mem_right a hr_max
        rw [← notMem_maximalIdeal]
        intro hmem
        have : (-1 : R) ∈ maximalIdeal R := by
          simpa using sub_mem hmem h1
        exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa using (maximalIdeal R).neg_mem this))
      exact hne_top (Ideal.eq_top_of_isUnit_mem _ hsub hunit)
    have eK : (R ⧸ maximalIdeal R) ≃ₗ[R] K :=
      (Submodule.quotEquivOfEq _ _ hker_max.symm).trans
        (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
    have hlenK : Module.length R K = 1 := by
      rw [← eK.length_eq, Ideal.length_quotient_eq_one]
    have hex_R := Module.length_eq_add_of_exact K.subtype K.mkQ
      (Submodule.subtype_injective K) (Submodule.mkQ_surjective K) (LinearMap.exact_subtype_mkQ K)
    rw [hLk, hlenK, Nat.cast_add, Nat.cast_one] at hex_R
    have hLQ : Module.length R (L ⧸ K) = (m : ℕ∞) := by
      have hex_R' : (m : ℕ∞) + 1 = Module.length R (L ⧸ K) + 1 := by
        simpa [add_comm] using hex_R
      exact (WithTop.add_right_cancel (by simp : (1 : ℕ∞) ≠ ⊤) hex_R').symm
    let iS : S ⊗[R] K →ₗ[S] S ⊗[R] L := TensorProduct.AlgebraTensorModule.lTensor S S K.subtype
    let pS : S ⊗[R] L →ₗ[S] S ⊗[R] (L ⧸ K) := TensorProduct.AlgebraTensorModule.lTensor S S K.mkQ
    have hiS : Function.Injective iS :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := S) K.subtype
        (Submodule.subtype_injective K)
    have hpS : Function.Surjective pS := LinearMap.lTensor_surjective S (Submodule.mkQ_surjective K)
    have hex_S_raw : Function.Exact (K.subtype.lTensor S) (K.mkQ.lTensor S) :=
      Module.Flat.lTensor_exact S (LinearMap.exact_subtype_mkQ K)
    have hex_S : Function.Exact iS pS := hex_S_raw
    have hlenSK : Module.length S (S ⊗[R] K) = 1 := by
      let e1 : S ⊗[R] (R ⧸ maximalIdeal R) ≃ₗ[S] S ⊗[R] K :=
        TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eK
      let e2 : (S ⧸ ((maximalIdeal R).map (algebraMap R S))) ≃ₗ[S]
          S ⊗[R] (R ⧸ ((maximalIdeal R) • (⊤ : Submodule R R))) :=
        (Submodule.Quotient.equiv _ _ (TensorProduct.AlgebraTensorModule.rid R S S).symm
          (by
            ext z
            simp only [Submodule.mem_map, LinearEquiv.coe_coe,
              TensorProduct.AlgebraTensorModule.rid_symm_apply]
            refine ⟨fun ⟨s, hs, hsz⟩ ↦ ?_, fun hz ↦ ?_⟩
            · subst hsz
              rw [← mul_one s, ← smul_eq_mul, ← TensorProduct.smul_tmul']
              exact Submodule.smul_mem_smul hs Submodule.mem_top
            · refine ⟨TensorProduct.AlgebraTensorModule.rid R S S z, ?_,
                (TensorProduct.AlgebraTensorModule.rid R S S).symm_apply_apply z⟩
              refine Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_)
                (fun u v hu hv ↦ by rw [map_add]; exact add_mem hu hv)
              rw [map_smul, smul_eq_mul]
              exact Ideal.mul_mem_right _ _ ha)).trans
          (baseChangeQuotientSMulEquiv (maximalIdeal R))
      have heq_quot : (maximalIdeal R) • (⊤ : Submodule R R) = maximalIdeal R := by
        rw [smul_eq_mul, Ideal.mul_top]
      let e3 : S ⊗[R] (R ⧸ ((maximalIdeal R) • (⊤ : Submodule R R))) ≃ₗ[S]
          S ⊗[R] (R ⧸ maximalIdeal R) :=
        TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
          (Submodule.quotEquivOfEq _ _ heq_quot)
      rw [← (e2.trans (e3.trans e1)).length_eq, hmax, Ideal.length_quotient_eq_one]
    rw [Module.length_eq_add_of_exact iS pS hiS hpS hex_S, hlenSK, ih hLQ, hLQ, hLk,
      Nat.cast_add, Nat.cast_one, add_comm]

end BaseChangeQuotient

section NagataRing

/-- The extended maximal ideal `𝔪 R[X]` in the polynomial ring `R[X]` is prime. -/
instance isPrime_map_C_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    ((maximalIdeal R).map (Polynomial.C : R →+* R[X])).IsPrime := by
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  let e := (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal R)).symm
  have : IsDomain (R[X] ⧸ (maximalIdeal R).map (Polynomial.C : R →+* R[X])) :=
    Function.Injective.isDomain e.toRingHom (by exact e.injective)
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

/-- **Nagata's rational extension** `R(X) := R[X]_{𝔪 R[X]}` of a commutative local ring `(R, 𝔪)`:
a faithfully flat local algebra over `R` with maximal ideal `𝔪 R(X)` and infinite residue field. -/
abbrev NagataExtension (R : Type*) [CommRing R] [IsLocalRing R] : Type _ :=
  Localization.AtPrime ((maximalIdeal R).map (Polynomial.C : R →+* R[X]))

private lemma comap_C_map_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    ((maximalIdeal R).map (Polynomial.C : R →+* R[X])).comap Polynomial.C = maximalIdeal R := by
  ext r
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem,
    ← (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal R)).symm.injective.eq_iff,
    map_zero, Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk, Polynomial.map_C,
    Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- The canonical algebra map `R →+* NagataExtension R` is a local ring homomorphism. -/
instance instIsLocalHomAlgebraMapNagataExtension (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalHom (algebraMap R (NagataExtension R)) := by
  refine ⟨fun r hr ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply R R[X] (NagataExtension R)] at hr
  have hnot : Polynomial.C r ∉ (maximalIdeal R).map (Polynomial.C : R →+* R[X]) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (NagataExtension R)
      ((maximalIdeal R).map (Polynomial.C : R →+* R[X])) (Polynomial.C r)).mp hr
  rw [← Ideal.mem_comap, comap_C_map_maximalIdeal] at hnot
  exact notMem_maximalIdeal.mp hnot

/-- The maximal ideal of `NagataExtension R` is extended from `maximalIdeal R`. -/
theorem maximalIdeal_nagataExtension (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal (NagataExtension R) =
      (maximalIdeal R).map (algebraMap R (NagataExtension R)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  rfl

/-- The residue field of `NagataExtension R` is infinite for every commutative local ring `R`. -/
instance instInfiniteResidueFieldNagataExtension (R : Type*) [CommRing R] [IsLocalRing R] :
    Infinite (ResidueField (NagataExtension R)) := by
  let P : Ideal R[X] := (maximalIdeal R).map Polynomial.C
  let ψ : R[X] →+* ResidueField (NagataExtension R) :=
    (residue (NagataExtension R)).comp (algebraMap R[X] (NagataExtension R))
  have hker : RingHom.ker ψ = P := by
    ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal,
      mem_nonunits_iff, IsLocalization.AtPrime.isUnit_to_map_iff (NagataExtension R) P f]
    simp only [Ideal.mem_primeCompl_iff, not_not]
  let ι : (R ⧸ maximalIdeal R)[X] →+* ResidueField (NagataExtension R) :=
    (RingHom.kerLift ψ).comp
      ((Ideal.quotEquivOfEq hker.symm).toRingHom.comp
        (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal R)).toRingHom)
  have hι : Function.Injective ι :=
    (RingHom.kerLift_injective ψ).comp
      ((Ideal.quotEquivOfEq hker.symm).injective.comp
        (Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal R)).injective)
  have : Nontrivial (R ⧸ maximalIdeal R) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal R).ne_top
  exact Infinite.of_injective ι hι

end NagataRing

end IsLocalRing

end NagataAndFlatBaseChange

/-! ### 3. Unconditional 1D Hilbert–Samuel existence, exact additivity, and rank formula -/

section OneDimHilbertSamuel

namespace IsLocalRing

section ExistenceAndAdditivity

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

private def idealPowerTorsion (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {m : M | ∃ k : ℕ, ∀ r ∈ I ^ k, r • m = 0}
  add_mem' := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, fun r hr ↦ by
    rw [smul_add]
    have h1 : r ∈ I ^ k₁ := Ideal.pow_le_pow_right (Nat.le_add_right k₁ k₂) hr
    have h2 : r ∈ I ^ k₂ := Ideal.pow_le_pow_right (Nat.le_add_left k₂ k₁) hr
    rw [hk₁ r h1, hk₂ r h2, add_zero]⟩
  zero_mem' := ⟨0, fun _ _ ↦ smul_zero _⟩
  smul_mem' := fun c m ⟨k, hk⟩ ↦ ⟨k, fun r hr ↦ by rw [smul_comm, hk r hr, smul_zero]⟩

omit [IsLocalRing R] [Ring.KrullDimLE 1 R] in
private lemma exists_pow_smul_idealPowerTorsion_eq_bot (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    ∃ k₀ : ℕ, I ^ k₀ • idealPowerTorsion I M = ⊥ := by
  have hfg : (idealPowerTorsion I M).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs⟩ := hfg
  have hex : ∀ x : s, ∃ k : ℕ, ∀ r ∈ I ^ k, r • x.1 = 0 := fun x ↦ by
    have hx : x.1 ∈ idealPowerTorsion I M := hs ▸ Submodule.subset_span x.2
    exact hx
  choose k hk using hex
  classical
  let k₀ := s.attach.sup k
  refine ⟨k₀, eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr m hm ↦ ?_)⟩
  rw [← hs] at hm
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by
      rw [Submodule.mem_bot] at hu hv ⊢; rw [smul_add, hu, hv, add_zero])
    (fun c u _ hu ↦ by
      rw [Submodule.mem_bot] at hu ⊢; rw [smul_comm, hu, smul_zero]) hm
  rw [Submodule.mem_bot]
  exact hk ⟨x, hx⟩ r
    (Ideal.pow_le_pow_right (Finset.le_sup (f := k) (Finset.mem_attach s ⟨x, hx⟩)) hr)

omit [Ring.KrullDimLE 1 R] in
private lemma length_idealPowerTorsion_ne_top {I : Ideal R} (hI : IsMaximalPrimary I) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.length R (idealPowerTorsion I M) ≠ ⊤ := by
  obtain ⟨k₀, hk₀⟩ := exists_pow_smul_idealPowerTorsion_eq_bot I M
  rcases eq_or_ne k₀ 0 with rfl | hk0
  · rw [pow_zero, one_smul] at hk₀
    have : Subsingleton (idealPowerTorsion I M) := Submodule.subsingleton_iff_eq_bot.mpr hk₀
    simp
  · have hprim : IsMaximalPrimary (I ^ k₀) := hI.pow hk0
    have hfin := (I ^ k₀).isFiniteLength_quotient_smul_top_of_isMaximal_radical
      (isMaximalPrimary_iff.mp hprim ▸ maximalIdeal.isMaximal R) (idealPowerTorsion I M)
    have hbot : (I ^ k₀) • (⊤ : Submodule R (idealPowerTorsion I M)) = ⊥ := by
      apply Submodule.map_injective_of_injective (idealPowerTorsion I M).injective_subtype
      rw [Submodule.map_bot, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, hk₀]
    rw [hbot] at hfin
    rw [← (Submodule.quotEquivOfEqBot (⊥ : Submodule R (idealPowerTorsion I M)) rfl).length_eq]
    exact Module.length_ne_top_iff.mpr hfin

omit [IsLocalRing R] [Ring.KrullDimLE 1 R] in
private lemma pow_smul_quotient_idealPowerTorsion_eq_zero_iff (I : Ideal R) {M : Type*}
    [AddCommGroup M] [Module R M] {h : ℕ} {q : M ⧸ idealPowerTorsion I M}
    (hq : ∀ r ∈ I ^ h, r • q = 0) : q = 0 := by
  obtain ⟨m, rfl⟩ := (idealPowerTorsion I M).mkQ_surjective q
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (I ^ h) : (I ^ h).FG)
  have hsm : ∀ a : s, a.1 • m ∈ idealPowerTorsion I M := fun a ↦ by
    have h0 := hq a.1 (hs ▸ Ideal.subset_span a.2)
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  choose k hk using hsm
  classical
  let K := s.attach.sup k
  refine ⟨K + h, fun b hb ↦ ?_⟩
  rw [pow_add] at hb
  refine Submodule.mul_induction_on hb (fun u hu v hv ↦ ?_)
    (fun x y hx hy ↦ by rw [add_smul, hx, hy, add_zero])
  rw [← hs] at hv
  refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [mul_add, add_smul, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [smul_eq_mul, mul_left_comm, mul_smul, hx, smul_zero]) hv
  rw [mul_smul]
  exact hk ⟨a, ha⟩ u
    (Ideal.pow_le_pow_right (Finset.le_sup (f := k) (Finset.mem_attach s ⟨a, ha⟩)) hu)

omit [Ring.KrullDimLE 1 R] in
private lemma length_quotient_pow_smul_ne_top {I : Ideal R} (hI : IsMaximalPrimary I) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ) :
    Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) ≠ ⊤ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, one_smul]
    have : Subsingleton (M ⧸ (⊤ : Submodule R M)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    simp
  · exact Module.length_ne_top_iff.mpr
      ((I ^ n).isFiniteLength_quotient_smul_top_of_isMaximal_radical
        (isMaximalPrimary_iff.mp (hI.pow hn) ▸ maximalIdeal.isMaximal R) M)

/-- **Unconditional existence of degree-`1` Hilbert–Samuel coefficients**: over any Noetherian local
ring `R` with `Ring.KrullDimLE 1 R` (with no cardinality hypothesis on `ResidueField R`), for every
`𝔪`-primary ideal `I` and finitely generated `R`-module `M`, `I.adicFiltration M` admits degree-`1`
Hilbert coefficients. -/
theorem exists_hasHilbertCoeffs_adicFiltration_one {I : Ideal R} (hI : IsMaximalPrimary I)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ e : ℕ → ℤ, (I.adicFiltration M).HasHilbertCoeffs 1 e := by
  have hfin_M := length_quotient_pow_smul_ne_top hI M
  by_cases hdim0 : ringKrullDim R ≤ 0
  · have : IsArtinianRing R :=
      (isArtinianRing_iff_krullDimLE_zero (R := R)).mpr (Ring.krullDimLE_iff.mpr hdim0)
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, I ^ N₀ = ⊥ :=
      (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian I)).mpr <| by
        rw [nilradical, Ideal.zero_eq_bot, ← IsArtinianRing.jacobson_eq_radical (⊥ : Ideal R),
          Ideal.jacobson_bot, ringJacobson_eq_maximalIdeal R]
        exact hI.le_maximalIdeal
    refine ⟨fun i ↦ if i = 0 then 0 else -((Module.length R M).toNat : ℤ),
      (Ideal.Filtration.hasHilbertCoeffs_iff _ _ _).mpr
        ⟨fun n ↦ by rw [Ideal.adicFiltration_N]; exact hfin_M (n + 1), N₀, fun n hn ↦ ?_⟩⟩
    have hpow : I ^ (n + 1) = ⊥ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show N₀ + d + 1 = N₀ + (d + 1) by omega, pow_add, hN₀, Ideal.bot_mul]
    rw [Ideal.adicFiltration_N, hpow, Submodule.bot_smul,
      (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq, Ideal.Filtration.hilbertBinomEval_one]
    simp
  · have hdim1 : ringKrullDim R = 1 := by
      have hle1 : ringKrullDim R ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
      have hge0 : (0 : WithBot ℕ∞) ≤ ringKrullDim R := ringKrullDim_nonneg_of_nontrivial
      have hlt : (0 : WithBot ℕ∞) < ringKrullDim R := lt_of_not_ge hdim0
      rcases hdim : ringKrullDim R with _ | (_ | n)
      · rw [hdim] at hge0; exact False.elim (not_lt_of_ge hge0 (WithBot.bot_lt_coe 0))
      · rw [hdim] at hle1
        exact False.elim (not_lt_of_ge hle1 (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 1)))
      · rw [hdim] at hle1 hlt
        have hn1 : n ≤ 1 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle1)
        have hn0 : 0 < n := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlt)
        obtain rfl : n = 1 := by omega
        rfl
    let T := idealPowerTorsion I M
    let M' := M ⧸ T
    have hT_len : Module.length R T ≠ ⊤ := length_idealPowerTorsion_ne_top hI M
    obtain ⟨k₀, hk₀⟩ := exists_pow_smul_idealPowerTorsion_eq_bot I M
    obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I T
    have hinf_bot : ∀ n ≥ c + k₀, (I ^ n • (⊤ : Submodule R M)) ⊓ T = ⊥ := fun n hn ↦ by
      rw [hc n (by omega)]
      refine le_bot_iff.mp ((smul_mono_right (I ^ (n - c)) inf_le_right).trans ?_)
      exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega) :
        I ^ (n - c) ≤ I ^ k₀)).trans_eq hk₀
    have hrel_len : ∀ n ≥ c + k₀,
        Module.length R (M ⧸ (I ^ n • (⊤ : Submodule R M))) =
          Module.length R T + Module.length R (M' ⧸ (I ^ n • (⊤ : Submodule R M'))) := fun n hn ↦ by
      have hmap_M' : (I ^ n • (⊤ : Submodule R M')) =
          (I ^ n • (⊤ : Submodule R M)).map T.mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      have hsup : (I ^ n • (⊤ : Submodule R M)) ⊔ T = T ⊔ (I ^ n • ⊤) := sup_comm _ _
      have hex := TauCeti.length_quotient_eq_length_map_add_length_quotient_sup T
        (I ^ n • (⊤ : Submodule R M))
      have hT_map :
          Module.length R (T.map (I ^ n • (⊤ : Submodule R M)).mkQ) = Module.length R T := by
        rw [TauCeti.length_map_mkQ]
        have hcomap : Submodule.comap T.subtype (I ^ n • (⊤ : Submodule R M)) = ⊥ := by
          ext ⟨x, hx⟩
          simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot,
            Subtype.ext_iff]
          exact ⟨fun hxI ↦ (Submodule.mem_bot R).mp (hinf_bot n hn ▸ ⟨hxI, hx⟩),
            fun h0 ↦ h0 ▸ zero_mem _⟩
        rw [hcomap, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq]
      have hQ_eq : Module.length R (M ⧸ ((I ^ n • (⊤ : Submodule R M)) ⊔ T)) =
          Module.length R (M' ⧸ (I ^ n • (⊤ : Submodule R M'))) := by
        rw [hmap_M', hsup]
        exact (Submodule.quotientQuotientEquivQuotientSup T (I ^ n • ⊤)).length_eq.symm
      rw [hex, hT_map, hQ_eq]
    -- Construct a principal reduction of `I` in `S = NagataExtension R` via `EakinSathaye`!
    obtain ⟨rs, hrs_len, hrs_sop⟩ :=
      exists_isListSystemOfParameters_of_ringKrullDim_eq (R := R) hdim1
    obtain ⟨y, rfl⟩ : ∃ y : R, rs = [y] := by
      rcases rs with _ | ⟨y, _ | _⟩ <;> simp at hrs_len; exact ⟨y, rfl⟩
    have hy_prim : IsMaximalPrimary (Ideal.span {y}) := by
      have hrad : (Ideal.span (Set.range ([y].get))).radical = maximalIdeal R := hrs_sop.1.2.1
      have hrange : Set.range ([y].get) = {y} := by
        ext z; simp [eq_comm]
      rw [hrange] at hrad
      exact isMaximalPrimary_iff.mpr hrad
    have hy_fin : Module.length R (R ⧸ Ideal.span {y}) ≠ ⊤ :=
      length_quotient_ne_top_of_isMaximalPrimary hy_prim
    let L_y := (Module.length R (R ⧸ Ideal.span {y})).toNat
    let h := L_y + 1
    have hh1 : 1 ≤ h := Nat.le_add_left 1 L_y
    let S := NagataExtension R
    let IS : Ideal S := I.map (algebraMap R S)
    have hspan_IS : (IS ^ h).spanFinrank < Nat.choose (h + 1) 1 := by
      have hbound_R : ((I ^ h).spanFinrank : ℕ∞) ≤ Module.length R (R ⧸ Ideal.span {y}) :=
        spanFinrank_le_length_quotient_span_singleton (hI.pow (by omega)) hy_prim
      have hle_Ly : (I ^ h).spanFinrank ≤ L_y := by
        rw [← ENat.natCast_toNat hy_fin] at hbound_R
        exact ENat.natCast_le_natCast.mp hbound_R
      obtain ⟨gen, hgen⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
        (IsNoetherian.noetherian (I ^ h)) (I ^ h).spanFinrank).mp le_rfl
      have hIS_pow : IS ^ h = Ideal.span (Set.range (algebraMap R S ∘ gen)) := by
        calc IS ^ h = (I ^ h).map (algebraMap R S) := (Ideal.map_pow _ _ _).symm
          _ = (Ideal.span (Set.range gen)).map (algebraMap R S) := congrArg _ hgen.symm
          _ = Ideal.span (Set.range (algebraMap R S ∘ gen)) := by
            rw [Ideal.map_span, Set.range_comp]
      have hle_S : (IS ^ h).spanFinrank ≤ (I ^ h).spanFinrank :=
        (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
          (IsNoetherian.noetherian _) _).mpr ⟨algebraMap R S ∘ gen, hIS_pow.symm⟩
      rw [Nat.choose_one_right]
      omega
    obtain ⟨a, ha_mem, ha_prod⟩ := eakin_sathaye IS 1 hh1 hspan_IS
    let x : S := a 0
    have hrange_a : Ideal.span (Set.range a) = Ideal.span {x} := by
      congr 1; ext z; simp [x, eq_comm]
    rw [hrange_a] at ha_prod
    let N' := S ⊗[R] M'
    have hx_red_N' : (Ideal.span {x}).IsReductionOn IS N' := by
      rw [Ideal.isReductionOn_iff]
      refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr (ha_mem 0), h - 1, ?_⟩
      rw [show h - 1 + 1 = h by omega, ← mul_smul, ha_prod]
    have hx_reg_N' : IsSMulRegular N' x := by
      intro z₁ z₂ hz
      change x • z₁ = x • z₂ at hz
      have hsub : x • (z₁ - z₂) = 0 := by rw [smul_sub, hz, sub_self]
      have hpow_le : IS ^ h ≤ Ideal.span {x} := by
        rw [← ha_prod]; exact Ideal.mul_le_left
      obtain ⟨g, hg⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
        (IsNoetherian.noetherian (I ^ h)) (I ^ h).spanFinrank).mp le_rfl
      let θ : M' →ₗ[R] (Fin (I ^ h).spanFinrank → M') :=
        LinearMap.pi fun j ↦ LinearMap.lsmul R M' (g j)
      have hθ_inj : Function.Injective θ := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro q hq
        rw [Submodule.mem_bot]
        refine pow_smul_quotient_idealPowerTorsion_eq_zero_iff I (h := h) fun r hr ↦ ?_
        rw [← hg] at hr
        refine Submodule.span_induction (fun b ⟨j, hj⟩ ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [add_smul, hu, hv, add_zero])
          (fun c u _ hu ↦ by rw [smul_eq_mul, mul_smul, hu, smul_zero]) hr
        subst hj
        exact congrFun (LinearMap.mem_ker.mp hq) j
      have hθS_inj : Function.Injective (θ.lTensor S) :=
        Module.Flat.lTensor_preserves_injective_linearMap θ hθ_inj
      have hz0 : θ.lTensor S (z₁ - z₂) = 0 := by
        let ePi : S ⊗[R] (Fin (I ^ h).spanFinrank → M') ≃ₗ[S]
            (Fin (I ^ h).spanFinrank → S ⊗[R] M') :=
          TensorProduct.piRight R S S (fun _ : Fin (I ^ h).spanFinrank ↦ M')
        apply ePi.injective
        rw [map_zero]
        ext j
        have heval : ePi (θ.lTensor S (z₁ - z₂)) j =
            (algebraMap R S (g j)) • (z₁ - z₂) := by
          refine TensorProduct.inductionOn (z₁ - z₂) (fun s q ↦ ?_)
            fun u v hu hv ↦ by simp only [map_add, Pi.add_apply, hu, hv, smul_add]
          change s ⊗ₜ[R] (g j • q) = (algebraMap R S (g j)) • (s ⊗ₜ[R] q)
          rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul]
        rw [heval]
        have hgj_mem : algebraMap R S (g j) ∈ Ideal.span {x} :=
          hpow_le (Ideal.map_pow (algebraMap R S) I h ▸
            Ideal.mem_map_of_mem (algebraMap R S) (hg ▸ Ideal.subset_span ⟨j, rfl⟩))
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hgj_mem
        rw [hu, mul_comm, mul_smul, hsub, smul_zero]
        rfl
      exact sub_eq_zero.mp (hθS_inj (hz0.trans (map_zero _).symm))
    have hfin_M' := length_quotient_pow_smul_ne_top hI M'
    have hlen_N'_eq : ∀ n : ℕ,
        Module.length S (N' ⧸ (IS ^ n • (⊤ : Submodule S N'))) =
          Module.length R (M' ⧸ (I ^ n • (⊤ : Submodule R M'))) := fun n ↦ by
      rw [← Ideal.map_pow, (baseChangeQuotientSMulEquiv (M := M') (I ^ n)).length_eq]
      exact length_baseChange_eq_of_map_maximalIdeal_eq (maximalIdeal_nagataExtension R).symm
        (hfin_M' n)
    have hfin_N' : ∀ n : ℕ, Module.length S (N' ⧸ (IS ^ n • (⊤ : Submodule S N'))) ≠ ⊤ :=
      fun n ↦ (hlen_N'_eq n).trans_ne (hfin_M' n)
    have hNx_fin : Module.length S (N' ⧸ (x • (⊤ : Submodule S N'))) ≠ ⊤ := by
      have hpow_le : IS ^ h • (⊤ : Submodule S N') ≤ x • (⊤ : Submodule S N') := by
        rw [← ha_prod, mul_smul, Submodule.ideal_span_singleton_smul]
        exact smul_mono_right x le_top
      exact ne_top_of_le_ne_top (hfin_N' h) (TauCeti.length_quotient_anti hpow_le)
    have hHC_S := hx_red_N'.hasHilbertCoeffs_adicFiltration_one hx_reg_N' hNx_fin hfin_N'
    obtain ⟨NS, hNS⟩ := hHC_S.exists_natCast_toNat_eq
    let eS : ℕ → ℤ := fun i ↦
      if i = 0 then (Module.length S (N' ⧸ (x • (⊤ : Submodule S N')))).toNat
      else ((Ideal.span {x}).reductionNumberOn IS N' : ℤ) *
          (Module.length S (N' ⧸ (x • (⊤ : Submodule S N')))).toNat -
        (Module.length S
          (N' ⧸ (IS ^ ((Ideal.span {x}).reductionNumberOn IS N') • (⊤ : Submodule S N')))).toNat
    refine ⟨fun i ↦ if i = 0 then eS 0 else eS 1 - ((Module.length R T).toNat : ℤ),
      (Ideal.Filtration.hasHilbertCoeffs_iff _ _ _).mpr
        ⟨fun n ↦ by rw [Ideal.adicFiltration_N]; exact hfin_M (n + 1), max NS (c + k₀),
        fun n hn ↦ ?_⟩⟩
    have hnat_split : (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat =
        (Module.length R T).toNat +
          (Module.length S (N' ⧸ (IS ^ (n + 1) • (⊤ : Submodule S N')))).toNat := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [Nat.cast_add, ENat.natCast_toNat (hfin_M (n + 1)), ENat.natCast_toNat hT_len,
        ENat.natCast_toNat (hfin_N' (n + 1)), hlen_N'_eq (n + 1)]
      exact hrel_len (n + 1) (by omega)
    have hS_n := hNS n (le_of_max_le_left hn)
    rw [Ideal.adicFiltration_N] at hS_n ⊢
    rw [hnat_split, Nat.cast_add, hS_n, Ideal.Filtration.hilbertBinomEval_one,
      Ideal.Filtration.hilbertBinomEval_one]
    simp only [eS, ↓reduceIte, one_ne_zero]; ring

/-- **Exact additivity of degree-`1` Hilbert–Samuel multiplicity** on short exact sequences of
finitely generated modules over a Noetherian local ring of Krull dimension at most `1`. -/
theorem hilbertCoeff_adicFiltration_one_zero_eq_add_of_exact {I : Ideal R} (hI : IsMaximalPrimary I)
    {N M P : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup P] [Module R P] [Module.Finite R P]
    {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    (I.adicFiltration M).hilbertCoeff 1 0 =
      (I.adicFiltration N).hilbertCoeff 1 0 + (I.adicFiltration P).hilbertCoeff 1 0 := by
  obtain ⟨eN, hN⟩ := exists_hasHilbertCoeffs_adicFiltration_one hI N
  obtain ⟨eM, hM⟩ := exists_hasHilbertCoeffs_adicFiltration_one hI M
  obtain ⟨eP, hP⟩ := exists_hasHilbertCoeffs_adicFiltration_one hI P
  rw [hM.hilbertCoeff_eq (Nat.zero_le 1), hN.hilbertCoeff_eq (Nat.zero_le 1),
    hP.hilbertCoeff_eq (Nat.zero_le 1)]
  let N_sub : Submodule R M := LinearMap.range f
  let eNf : N ≃ₗ[R] N_sub := LinearEquiv.ofInjective f hf
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I N_sub
  obtain ⟨NN, hNN⟩ := hN.exists_natCast_toNat_eq
  obtain ⟨NM, hNM⟩ := hM.exists_natCast_toNat_eq
  obtain ⟨NP, hNP⟩ := hP.exists_natCast_toNat_eq
  have hsand : ∀ n ≥ max (max (NN + c) NM) NP,
      ((Module.length R (N ⧸ (I ^ (n + 1 - c) • (⊤ : Submodule R N)))).toNat : ℤ) +
          ((Module.length R (P ⧸ (I ^ (n + 1) • (⊤ : Submodule R P)))).toNat : ℤ) ≤
        ((Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat : ℤ) ∧
      ((Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat : ℤ) ≤
        ((Module.length R (N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N)))).toNat : ℤ) +
          ((Module.length R (P ⧸ (I ^ (n + 1) • (⊤ : Submodule R P)))).toNat : ℤ) := by
    intro n hn
    have hnc : c ≤ n + 1 := by omega
    have hsplit_M := TauCeti.length_quotient_eq_length_map_add_length_quotient_sup N_sub
      (I ^ (n + 1) • (⊤ : Submodule R M))
    have hP_eq : Module.length R (M ⧸ ((I ^ (n + 1) • (⊤ : Submodule R M)) ⊔ N_sub)) =
        Module.length R (P ⧸ (I ^ (n + 1) • (⊤ : Submodule R P))) := by
      have hker_g : LinearMap.ker g = N_sub := LinearMap.exact_iff.mp hex
      let eP' : (M ⧸ N_sub) ≃ₗ[R] P :=
        (Submodule.quotEquivOfEq _ _ hker_g.symm).trans (LinearMap.quotKerEquivOfSurjective g hg)
      have hmap_P : (I ^ (n + 1) • (⊤ : Submodule R P)) =
          ((I ^ (n + 1) • (⊤ : Submodule R M)).map N_sub.mkQ).map eP'.toLinearMap := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ, Submodule.map_smul'',
          Submodule.map_top, LinearEquiv.range]
      rw [sup_comm,
        ← (Submodule.quotientQuotientEquivQuotientSup N_sub (I ^ (n + 1) • ⊤)).length_eq,
        hmap_P, (Submodule.Quotient.equiv _ _ eP' rfl).length_eq]
    have hN_map_eq : Module.length R (N_sub.map (I ^ (n + 1) • (⊤ : Submodule R M)).mkQ) =
        Module.length R
          (N ⧸ Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M)))) := by
      rw [TauCeti.length_map_mkQ]
      refine (Submodule.Quotient.equiv _ _ eNf.symm ?_).length_eq
      ext x
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
        LinearEquiv.coe_coe]
      refine ⟨fun ⟨⟨z, hz⟩, hzI, hzy⟩ ↦ ?_, fun hxI ↦ ?_⟩
      · have hfz : f x = z := by
          have h1 : (eNf x : M) = z := by
            have := congrArg (fun u ↦ (eNf u : M)) hzy
            simpa using this.symm
          exact h1
        rw [hfz]
        exact ⟨hz, hzI⟩
      · refine ⟨⟨f x, ⟨x, rfl⟩⟩, hxI.2, ?_⟩
        exact eNf.symm_apply_eq.mpr rfl
    have hcomap_hi : I ^ (n + 1) • (⊤ : Submodule R N) ≤
        Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M))) := by
      refine Submodule.smul_le.mpr fun r hr x _ ↦ ?_
      rw [Submodule.mem_comap, map_smul]
      exact ⟨⟨r • x, map_smul f r x⟩, Submodule.smul_mem_smul hr Submodule.mem_top⟩
    have hcomap_lo :
        Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M))) ≤
          I ^ (n + 1 - c) • (⊤ : Submodule R N) := by
      intro x hx
      rw [Submodule.mem_comap, inf_comm, hc (n + 1) hnc] at hx
      have hsub : I ^ (n + 1 - c) • ((I ^ c • (⊤ : Submodule R M)) ⊓ N_sub) ≤
          (I ^ (n + 1 - c) • (⊤ : Submodule R N)).map f := by
        rw [Submodule.map_smul'', Submodule.map_top]
        exact smul_mono_right _ inf_le_right
      obtain ⟨y, hy, hyx⟩ := hsub hx
      exact hf hyx ▸ hy
    have hle_upper := TauCeti.length_quotient_anti hcomap_hi
    have hle_lower := TauCeti.length_quotient_anti hcomap_lo
    have hN_fin_n : Module.length R (N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N))) ≠ ⊤ := by
      have h := hN.length_quotient_ne_top n; rwa [Ideal.adicFiltration_N] at h
    have hM_fin_n : Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))) ≠ ⊤ := by
      have h := hM.length_quotient_ne_top n; rwa [Ideal.adicFiltration_N] at h
    have hP_fin_n : Module.length R (P ⧸ (I ^ (n + 1) • (⊤ : Submodule R P))) ≠ ⊤ := by
      have h := hP.length_quotient_ne_top n; rwa [Ideal.adicFiltration_N] at h
    have hfin_mid :
        Module.length R (N ⧸ Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M)))) ≠
          ⊤ := ne_top_of_le_ne_top hN_fin_n hle_upper
    have hM_nat : (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat =
        (Module.length R
            (N ⧸ Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M))))).toNat +
          (Module.length R (P ⧸ (I ^ (n + 1) • (⊤ : Submodule R P)))).toNat := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [Nat.cast_add, ENat.natCast_toNat hM_fin_n, ENat.natCast_toNat hfin_mid,
        ENat.natCast_toNat hP_fin_n, ← hN_map_eq, ← hP_eq]
      exact hsplit_M
    have hlo_nat : (Module.length R (N ⧸ (I ^ (n + 1 - c) • (⊤ : Submodule R N)))).toNat ≤
        (Module.length R
            (N ⧸ Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M))))).toNat :=
      ENat.toNat_le_toNat hle_lower hfin_mid
    have hhi_nat :
        (Module.length R
            (N ⧸ Submodule.comap f (N_sub ⊓ (I ^ (n + 1) • (⊤ : Submodule R M))))).toNat ≤
          (Module.length R (N ⧸ (I ^ (n + 1) • (⊤ : Submodule R N)))).toNat :=
      ENat.toNat_le_toNat hle_upper hN_fin_n
    exact ⟨by exact_mod_cast (hM_nat ▸ Nat.add_le_add_right hlo_nat _),
      by exact_mod_cast (hM_nat ▸ Nat.add_le_add_right hhi_nat _)⟩
  by_contra hne
  let K₁ := eN 0 * (c : ℤ) + (eN 1 + eP 1 - eM 1)
  let K₂ := eM 1 - eN 1 - eP 1
  let B : ℕ := K₁.natAbs + K₂.natAbs + 2
  let n : ℕ := max (max (max (NN + c) NM) NP) B
  have hn_ge : n ≥ max (max (NN + c) NM) NP := le_max_left _ _
  have hNNc : NN + c ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn_ge
  obtain ⟨hlo, hhi⟩ := hsand n hn_ge
  have hN1 := hNN (n - c) (by omega)
  have hN2 := hNN n (by omega)
  have hM1 := hNM n (((le_max_right _ _).trans (le_max_left _ _)).trans hn_ge)
  have hP1 := hNP n ((le_max_right _ _).trans hn_ge)
  rw [Ideal.adicFiltration_N] at hN1 hN2 hM1 hP1
  rw [show n + 1 - c = (n - c) + 1 by omega, hN1, hP1, hM1, Ideal.Filtration.hilbertBinomEval_one,
    Ideal.Filtration.hilbertBinomEval_one, Ideal.Filtration.hilbertBinomEval_one,
    show ((n - c : ℕ) + 1 : ℤ) = (n : ℤ) - (c : ℤ) + 1 by omega] at hlo
  rw [hM1, hN2, hP1, Ideal.Filtration.hilbertBinomEval_one, Ideal.Filtration.hilbertBinomEval_one,
    Ideal.Filtration.hilbertBinomEval_one] at hhi
  have hB_le : (K₁.natAbs : ℤ) + (K₂.natAbs : ℤ) + 2 ≤ (n : ℤ) := by
    exact_mod_cast le_max_right (max (max (NN + c) NM) NP) B
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : (n + 1 : ℤ) ≤ (eN 0 + eP 0 - eM 0) * (n + 1 : ℤ) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by omega : 1 ≤ eN 0 + eP 0 - eM 0) (by omega)
    have hlo' : (eN 0 + eP 0 - eM 0) * (n + 1 : ℤ) ≤ K₁ := by dsimp only [K₁]; linarith
    have : K₁ ≤ (K₁.natAbs : ℤ) := Int.le_natAbs
    have : (0 : ℤ) ≤ (K₂.natAbs : ℤ) := Int.natCast_nonneg _
    linarith
  · have hmul : (n + 1 : ℤ) ≤ (eM 0 - eN 0 - eP 0) * (n + 1 : ℤ) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by omega : 1 ≤ eM 0 - eN 0 - eP 0) (by omega)
    have hhi' : (eM 0 - eN 0 - eP 0) * (n + 1 : ℤ) ≤ K₂ := by dsimp only [K₂]; linarith
    have : K₂ ≤ (K₂.natAbs : ℤ) := Int.le_natAbs
    have : (0 : ℤ) ≤ (K₁.natAbs : ℤ) := Int.natCast_nonneg _
    linarith

/-- If `M` has finite `R`-length, its degree-`1` Hilbert–Samuel multiplicity `e_0(I; M)` vanishes.
-/
theorem hilbertCoeff_adicFiltration_one_zero_eq_zero_of_length_ne_top {I : Ideal R}
    (hI : IsMaximalPrimary I) {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.length R M ≠ ⊤) :
    (I.adicFiltration M).hilbertCoeff 1 0 = 0 := by
  obtain ⟨e, hHC⟩ := exists_hasHilbertCoeffs_adicFiltration_one hI M
  rw [hHC.hilbertCoeff_eq (Nat.zero_le 1)]
  obtain ⟨N₀, hN₀⟩ := hHC.exists_natCast_toNat_eq
  by_contra hne
  let B : ℕ := max N₀ ((e 1).natAbs + (Module.length R M).toNat + 2)
  have hn_eq := hN₀ B (le_max_left _ _)
  rw [Ideal.adicFiltration_N, Ideal.Filtration.hilbertBinomEval_one] at hn_eq
  have hhi : e 0 * (B + 1 : ℤ) - e 1 ≤ ((Module.length R M).toNat : ℤ) := by
    rw [← hn_eq]
    exact_mod_cast ENat.toNat_le_toNat
      (Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)) hM
  have hlo : 0 ≤ e 0 * (B + 1 : ℤ) - e 1 := hn_eq ▸ Int.natCast_nonneg _
  have hB : ((e 1).natAbs : ℤ) + ((Module.length R M).toNat : ℤ) + 2 ≤ (B : ℤ) := by
    exact_mod_cast le_max_right N₀ ((e 1).natAbs + (Module.length R M).toNat + 2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : ((B : ℤ) + 1) ≤ (-e 0) * ((B : ℤ) + 1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by omega : 1 ≤ -e 0) (by omega)
    have hlo' : (-e 0) * ((B : ℤ) + 1) ≤ -e 1 := by linarith
    have : -e 1 ≤ ((e 1).natAbs : ℤ) := by simpa [Int.natAbs_neg] using Int.le_natAbs (a := -e 1)
    have : (0 : ℤ) ≤ ((Module.length R M).toNat : ℤ) := Int.natCast_nonneg _
    linarith
  · have hmul : ((B : ℤ) + 1) ≤ e 0 * ((B : ℤ) + 1) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by omega : 1 ≤ e 0) (by omega)
    have : e 1 ≤ ((e 1).natAbs : ℤ) := Int.le_natAbs
    linarith

private lemma hilbertCoeff_adicFiltration_one_zero_pi_fin {I : Ideal R} (hI : IsMaximalPrimary I)
    (r : ℕ) :
    (I.adicFiltration (Fin r → R)).hilbertCoeff 1 0 =
      (r : ℤ) * (I.adicFiltration R).hilbertCoeff 1 0 := by
  induction r with
  | zero =>
    have hlen : Module.length R (Fin 0 → R) ≠ ⊤ := by simp
    rw [hilbertCoeff_adicFiltration_one_zero_eq_zero_of_length_ne_top hI hlen, Nat.cast_zero,
      zero_mul]
  | succ r ih =>
    let e : (Fin (r + 1) → R) ≃ₗ[R] R × (Fin r → R) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ Fin.cons_self_tail f
        right_inv := fun p ↦ by
          refine Prod.ext (Fin.cons_zero (α := fun _ ↦ R) p.1 p.2) ?_
          funext i
          exact Fin.cons_succ (α := fun _ ↦ R) p.1 p.2 i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hex_prod : Function.Exact (LinearMap.inl R R (Fin r → R))
        (LinearMap.snd R R (Fin r → R)) := by
      rw [LinearMap.exact_iff]; ext ⟨a, b⟩; simp [eq_comm]
    have hprod := hilbertCoeff_adicFiltration_one_zero_eq_add_of_exact hI
      (f := LinearMap.inl R R (Fin r → R)) (g := LinearMap.snd R R (Fin r → R))
      LinearMap.inl_injective LinearMap.snd_surjective hex_prod
    have heq_e := hilbertCoeff_adicFiltration_one_zero_eq_add_of_exact hI
      (f := (0 : Unit →ₗ[R] (Fin (r + 1) → R))) (g := e.toLinearMap)
      (fun _ _ _ ↦ Subsingleton.elim _ _) e.surjective
      (LinearMap.exact_iff.mpr (by ext x; simp))
    have h0 : (I.adicFiltration Unit).hilbertCoeff 1 0 = 0 :=
      hilbertCoeff_adicFiltration_one_zero_eq_zero_of_length_ne_top hI (by simp)
    rw [h0, zero_add] at heq_e
    rw [heq_e, hprod, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- For any `M`-regular element `z ∈ maximalIdeal R` over a Noetherian local ring of Krull dimension
at most `1` with `M ⧸ (z • ⊤)` of finite length, `e_0(𝔪; M) ≤ ℓ_R(M ⧸ z M)`. -/
theorem hilbertCoeff_maximalIdeal_le_length_quotient_span_singleton {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] {z : R} (hz_mem : z ∈ maximalIdeal R)
    (hz_reg : IsSMulRegular M z) (hz_fin : Module.length R (M ⧸ (z • (⊤ : Submodule R M))) ≠ ⊤) :
    ((maximalIdeal R).adicFiltration M).hilbertCoeff 1 0 ≤
      ((Module.length R (M ⧸ (z • (⊤ : Submodule R M)))).toNat : ℤ) := by
  obtain ⟨em, hm⟩ := exists_hasHilbertCoeffs_adicFiltration_one (isMaximalPrimary_maximalIdeal R) M
  have hz_hc := ((Ideal.span {z}).isReductionOn_self M).hasHilbertCoeffs_adicFiltration_one
    hz_reg hz_fin fun n ↦ by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      exact ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top n) hz_fin)
        (length_quotient_pow_smul_top_le z n)
  rw [← Ideal.hilbertCoeff_adicFiltration_span_singleton_one_zero hz_reg hz_fin]
  exact Ideal.hilbertCoeff_adicFiltration_one_zero_anti
    ((Ideal.span_singleton_le_iff_mem _).mpr hz_mem) hz_hc hm

end ExistenceAndAdditivity

section DomainRankFormula

private lemma exists_smul_eq_one_tmul_of_fractionRing {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] (z : FractionRing R ⊗[R] N) :
    ∃ (s : R⁰) (n : N), (s : R) • z = 1 ⊗ₜ[R] n := by
  refine TensorProduct.inductionOn z (fun q n ↦ ?_) ?_
  · obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj R⁰ q
    refine ⟨s, a • n, ?_⟩
    have hs' : (s : R) • q = algebraMap R (FractionRing R) a := by
      simpa [Algebra.smul_def, mul_comm] using hs
    rw [TensorProduct.smul_tmul', hs', ← mul_one (algebraMap R (FractionRing R) a),
      ← Algebra.smul_def, TensorProduct.smul_tmul]
  · rintro x y ⟨s₁, n₁, h₁⟩ ⟨s₂, n₂, h₂⟩
    refine ⟨s₁ * s₂, (s₂ : R) • n₁ + (s₁ : R) • n₂, ?_⟩
    rw [Submonoid.coe_mul, smul_add, mul_comm (s₁ : R) (s₂ : R), mul_smul, h₁,
      mul_comm (s₂ : R) (s₁ : R), mul_smul, h₂, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul]

/-- **Rank-multiplicity formula over a one-dimensional Noetherian local domain**: for every
`𝔪`-primary ideal `I` and finitely generated `R`-module `M`,
`e_0(I; M) = rank_R(M) * e_0(I; R)`. -/
theorem hilbertCoeff_adicFiltration_one_zero_eq_finrank_mul {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] (hdim : ringKrullDim R = 1) {I : Ideal R}
    (hI : IsMaximalPrimary I) (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (I.adicFiltration M).hilbertCoeff 1 0 =
      (Module.finrank (FractionRing R) (FractionRing R ⊗[R] M) : ℤ) *
        (I.adicFiltration R).hilbertCoeff 1 0 := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let K := FractionRing R
  have : Module.Finite K (K ⊗[R] M) := inferInstance
  let r := Module.finrank K (K ⊗[R] M)
  let b := Module.finBasis K (K ⊗[R] M)
  choose s v hv using fun i : Fin r ↦ exists_smul_eq_one_tmul_of_fractionRing (b i)
  let φ : (Fin r → R) →ₗ[R] M := Fintype.linearCombination R v
  let φK : K ⊗[R] (Fin r → R) →ₗ[K] K ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.lTensor K K φ
  have hφK_surj : Function.Surjective φK := by
    rw [← LinearMap.range_eq_top, eq_top_iff]; intro z _
    rw [← b.sum_repr z]
    refine sum_mem fun i _ ↦ Submodule.smul_mem _ _
      ⟨(algebraMap R K (s i : R))⁻¹ • (1 ⊗ₜ[R] Pi.single i 1), ?_⟩
    have hunit : IsUnit (algebraMap R K (s i : R)) := IsLocalization.map_units K (s i)
    rw [map_smul]
    change (algebraMap R K (s i : R))⁻¹ • (1 ⊗ₜ[R] φ (Pi.single i 1)) = b i
    have hφi : φ (Pi.single i 1) = v i := by simp [φ]
    rw [hφi, ← hv i, ← IsScalarTower.algebraMap_smul K (s i : R) (b i),
      inv_smul_smul₀ hunit.ne_zero]
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]
    have h0 : ∑ i : Fin r, (c i) • v i = 0 := by
      simpa [φ, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hc
    have hK0 : ∑ i : Fin r, (algebraMap R K (c i) * (algebraMap R K (s i : R))) • b i = 0 := by
      have htmul : (1 : K) ⊗ₜ[R] (∑ i : Fin r, (c i) • v i) = 0 := by
        rw [h0, TensorProduct.tmul_zero]
      rw [TensorProduct.tmul_sum] at htmul
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) htmul
      rw [mul_smul, IsScalarTower.algebraMap_smul K (s i : R) (b i), hv i,
        IsScalarTower.algebraMap_smul K (c i), TensorProduct.tmul_smul]
    ext i
    have hci := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hK0 i
    exact IsFractionRing.injective R K
      ((mul_eq_zero.mp hci).resolve_right (IsLocalization.map_units K (s i)).ne_zero |>.trans
        (map_zero _).symm)
  let C := M ⧸ LinearMap.range φ
  have hC_tors : ∃ t : R⁰, ∀ q : C, (t : R) • q = 0 := by
    obtain ⟨gen, hgen⟩ := (IsNoetherian.noetherian (⊤ : Submodule R M) : (⊤ : Submodule R M).FG)
    have hvan : ∀ m : gen, ∃ t : R⁰, (t : R) • m.1 ∈ LinearMap.range φ := fun m ↦ by
      obtain ⟨w, hw⟩ := hφK_surj (1 ⊗ₜ[R] m.1)
      obtain ⟨t, u, htu⟩ := exists_smul_eq_one_tmul_of_fractionRing w
      have heq_tmul : (1 : K) ⊗ₜ[R] (φ u) = (1 : K) ⊗ₜ[R] ((t : R) • m.1) := by
        calc (1 : K) ⊗ₜ[R] (φ u) = φK (1 ⊗ₜ[R] u) := rfl
          _ = φK ((t : R) • w) := by rw [htu]
          _ = (t : R) • φK w := LinearMap.map_smul_of_tower φK (t : R) w
          _ = (t : R) • (1 ⊗ₜ[R] m.1) := by rw [hw]
          _ = 1 ⊗ₜ[R] ((t : R) • m.1) := by rw [TensorProduct.tmul_smul]
      let eLoc : K ⊗[R] M ≃ₗ[R] LocalizedModule R⁰ M :=
        (TensorProduct.congr (IsLocalization.algEquiv R⁰ K (Localization R⁰)).toLinearEquiv
          (LinearEquiv.refl R M)).trans
          ((LocalizedModule.equivTensorProduct R⁰ M).symm.restrictScalars R)
      have hloc_eq : LocalizedModule.mk (S := R⁰) (φ u) 1 =
          LocalizedModule.mk (S := R⁰) ((t : R) • m.1) 1 := by
        have h := congrArg eLoc heq_tmul
        simp only [eLoc, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          AlgEquiv.toLinearEquiv_apply, map_one, LinearEquiv.refl_apply,
          LinearEquiv.restrictScalars_apply,
          LocalizedModule.equivTensorProduct_symm_apply_tmul_one] at h
        exact h
      obtain ⟨s', hs'⟩ := LocalizedModule.mk_eq.mp hloc_eq
      simp only [one_smul] at hs'
      have hs'' : (s' : R) • φ u = (s' : R) • (t : R) • m.1 := hs'
      exact ⟨s' * t, ⟨(s' : R) • u, by rw [map_smul, hs'', Submonoid.coe_mul, mul_smul]⟩⟩
    choose t ht using hvan
    classical
    refine ⟨∏ m ∈ gen.attach, t m, fun q ↦ ?_⟩
    obtain ⟨m, rfl⟩ := (LinearMap.range φ).mkQ_surjective q
    have hm_top : m ∈ Submodule.span R (gen : Set M) := hgen ▸ Submodule.mem_top
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [smul_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hu) hm_top
    rw [← Finset.prod_erase_mul gen.attach t (Finset.mem_attach gen ⟨x, hx⟩), Submonoid.coe_mul,
      mul_smul]
    exact Submodule.smul_mem _ _ (ht ⟨x, hx⟩)
  obtain ⟨t, ht⟩ := hC_tors
  have hC_len : Module.length R C ≠ ⊤ :=
    Module.length_ne_top_iff.mpr <|
      TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator (A := R) (M := C)
        (Module.mem_annihilator.mpr ht) t.2
  have hex_φ := hilbertCoeff_adicFiltration_one_zero_eq_add_of_exact hI hφ_inj
    (Submodule.mkQ_surjective (LinearMap.range φ)) (LinearMap.exact_map_mkQ_range φ)
  rw [hex_φ, hilbertCoeff_adicFiltration_one_zero_eq_zero_of_length_ne_top hI hC_len, add_zero,
    hilbertCoeff_adicFiltration_one_zero_pi_fin hI r]

end DomainRankFormula

section Witnesses

/-- Over the one-dimensional discrete valuation ring `PowerSeries ℚ = ℚ⟦X⟧`, the degree-`1`
Hilbert–Samuel multiplicity of `maximalIdeal (PowerSeries ℚ)` on `PowerSeries ℚ` equals `1`. -/
theorem hilbertCoeff_maximalIdeal_powerSeries_rat :
    ((maximalIdeal (PowerSeries ℚ)).adicFiltration (PowerSeries ℚ)).hilbertCoeff 1 0 = 1 := by
  have hx_reg : IsSMulRegular (PowerSeries ℚ) (PowerSeries.X : PowerSeries ℚ) :=
    fun a b hab ↦ mul_left_cancel₀ PowerSeries.X_ne_zero (by simpa [smul_eq_mul] using hab)
  have hlen1 :
      Module.length (PowerSeries ℚ)
        (PowerSeries ℚ ⧸ ((PowerSeries.X : PowerSeries ℚ) • (⊤ : Submodule (PowerSeries ℚ)
          (PowerSeries ℚ)))) = 1 := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top,
      ← PowerSeries.maximalIdeal_eq_span_X, Ideal.length_quotient_eq_one]
  rw [PowerSeries.maximalIdeal_eq_span_X,
    Ideal.hilbertCoeff_adicFiltration_span_singleton_one_zero hx_reg (by simp [hlen1]), hlen1]
  rfl

/-- Over the Artinian local ring `ZMod 4`, the degree-`1` Hilbert–Samuel multiplicity of
`maximalIdeal (ZMod 4)` on `ZMod 4` vanishes. -/
theorem hilbertCoeff_maximalIdeal_zmod_four :
    ((maximalIdeal (ZMod 4)).adicFiltration (ZMod 4)).hilbertCoeff 1 0 = 0 := by
  have hdim0 : Ring.KrullDimLE 0 (ZMod 4) := inferInstance
  have : Ring.KrullDimLE 1 (ZMod 4) :=
    Ring.krullDimLE_iff.mpr ((Ring.krullDimLE_iff.mp hdim0).trans (by norm_num))
  have hlen : Module.length (ZMod 4) (ZMod 4) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance,
      inferInstance⟩)
  exact hilbertCoeff_adicFiltration_one_zero_eq_zero_of_length_ne_top
    (isMaximalPrimary_maximalIdeal (ZMod 4)) hlen

end Witnesses

end IsLocalRing

end OneDimHilbertSamuel
