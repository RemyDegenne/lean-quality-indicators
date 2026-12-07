/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogDiscrepancyBound
import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Chart Coordinate Orders, Prime Divisor Ideals, and Relative Canonical Discrepancies

Under standard Lean axioms, this module develops three foundational toolkits for valuative
divisor-order and log-discrepancy computations on smooth algebraic varieties and algebraic normal
crossings charts:

1. **Ideal-sheaf, `primeDivisorIdeal`, and effective Cartier comparisons**: affine ideal-sheaf
   evaluation and monotonicity, identification of `Scheme.ord` with `IsDiscreteValuationRing.addVal`
   at codimension-one points, characterization of inclusions into powers of `primeDivisorIdeal` via
   Cartier-to-Weil divisor multiplicities, and pullback/multiplier-ideal comparison bounds.
2. **Local UFD, étale chart coordinate, and order-of-product helpers**: prime divisibility and
   factorization in domains and UFDs, regularity, primality, and pairwise non-association of
   localized étale chart coordinates, existence of codimension-one divisors associated to prime
   stalk elements and chart boundary coordinates, and additivity of discrete valuations and orders
   on finite coordinate power products.
3. **Birational modification, compatible canonical divisor, and discrepancy helpers**: birational
   invariance of vanishing orders and codimension-one lifts outside exceptional loci, composition of
   compatible canonical Weil divisors, row-replacement determinants, and the relative canonical
   Cartier divisor decomposition of log discrepancies along a commutative square of modifications.

## Main results

All public theorems live in
`PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder`:

- `ord_algebraMap_stalk_eq_addVal`: equality between `Scheme.ord` and the normalized discrete
  valuation at a codimension-one point.
- `isEffectiveCartier_le_primeDivisorIdeal_pow_iff`: characterization of effective Cartier
  ideal-sheaf inclusions into prime divisor powers via Weil divisor coefficients.
- `le_map_primeDivisorIdeal_pow_of_ord` and `multiplierIdeal_le_primeDivisorIdeal_pow_map`:
  order-based inclusion into pushforwards of prime divisor powers and projection of valuative
  multiplier ideals.
- `prime_algebraMap_coord_atPrime`, `not_associated_coord_X_of_ne`, and
  `exists_codimOne_of_chart_coord`: primality, pairwise non-association, and Kronecker-delta
  codimension-one divisors for algebraic normal crossings chart coordinates.
- `ord_stalk_prod_pow`, `ord_Y_prod_pow_at_coord`, and `ord_pullback_eq_W`: additive valuation
  and birational pullback order identities.
- `isCompatibleCanonicalDivisor_comp` and `exists_relCanonicalCartier_and_discrepancy_eq`:
  composition of compatible canonical divisors and relative canonical Cartier divisor decomposition
  of log discrepancies.

## References

- R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
  DOI `10.1007/978-3-642-18810-7`, Chapter 9 (Proposition 9.2.28 and Proposition 9.2.32).
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in
  Mathematics, vol. 134, Cambridge University Press, 1998, ISBN `978-0-521-63277-5`,
  DOI `10.1017/cbo9780511662560`, Section 2.3 (Lemma 2.29 and Corollary 2.31).
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open scoped BigOperators nonZeroDivisors

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder

noncomputable section

/-! ### 1. Ideal-Sheaf, `primeDivisorIdeal`, and Effective Cartier Comparison Helpers -/

section IdealSheafHelpers

/-- The ring of sections of an integral scheme over any nonempty open subset is an integral
domain. -/
theorem isDomain_sections_of_isIntegral {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : IsDomain Γ(X, U) := by
  have _ : Nonempty U := hU.to_subtype
  have _ : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  exact Function.Injective.isDomain U.topIso.symm.commRingCatIsoToRingEquiv.toRingHom
    U.topIso.symm.commRingCatIsoToRingEquiv.injective

/-- On an affine scheme `X`, evaluating `Scheme.IdealSheafData.ofIdealTop J` on the top affine open
recovers `J`. -/
theorem ofIdealTop_ideal_top {X : Scheme.{u}} [IsAffine X] (J : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top X⟩ = J := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  change Ideal.map (X.presheaf.map (𝟙 (⊤ : X.Opens)).op).hom J = J
  rw [op_id, X.presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]

/-- On an affine scheme `X`, a nonzero global ideal `J : Ideal Γ(X, ⊤)` generates a nonzero ideal
sheaf `ofIdealTop J`. -/
theorem ofIdealTop_ne_bot_of_isAffine {X : Scheme.{u}} [IsAffine X]
    {J : Ideal Γ(X, ⊤)} (hJ : J ≠ ⊥) : Scheme.IdealSheafData.ofIdealTop J ≠ ⊥ := by
  intro hbot; apply hJ
  have h1 := congrArg (fun I : X.IdealSheafData ↦ I.ideal ⟨⊤, isAffineOpen_top X⟩) hbot
  simpa only [ofIdealTop_ideal_top, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using h1

/-- If a global section `h` lies in `J ^ d`, then the ideal sheaf generated by `{h}` is contained
in the `d`-th power of the ideal sheaf generated by `J`. -/
theorem ofIdealTop_span_le_pow {X : Scheme.{u}} {J : Ideal Γ(X, ⊤)} {d : ℕ} {h : Γ(X, ⊤)}
    (hh : h ∈ J ^ d) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}) ≤
      Scheme.IdealSheafData.ofIdealTop J ^ d := fun U ↦ by
  change (Scheme.IdealSheafData.ofIdealTop (Ideal.span {h})).ideal U ≤
    (Scheme.IdealSheafData.ofIdealTop J ^ d).ideal U
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.ofIdealTop_ideal,
    Scheme.IdealSheafData.ofIdealTop_ideal, ← Ideal.map_pow]
  exact Ideal.map_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))

/-- On an affine scheme `X`, inclusion of quasi-coherent ideal sheaves is determined by inclusion on
global sections. -/
theorem idealSheafData_le_of_ideal_top_le {X : Scheme.{u}} [IsAffine X]
    {I J : X.IdealSheafData}
    (htop : I.ideal ⟨⊤, isAffineOpen_top X⟩ ≤ J.ideal ⟨⊤, isAffineOpen_top X⟩) : I ≤ J :=
  fun U ↦ by
  have hI := I.map_ideal' (U := U) (V := ⟨⊤, isAffineOpen_top X⟩) (homOfLE le_top).op
  have hJ := J.map_ideal' (U := U) (V := ⟨⊤, isAffineOpen_top X⟩) (homOfLE le_top).op
  change I.ideal U ≤ J.ideal U; rw [← hI, ← hJ]; exact Ideal.map_mono htop

/-- On an affine open `U` of a scheme `Y`, a section lying in the prime ideal of `y ∈ U`
maps into the maximal ideal of the stalk `𝒪_{Y, y}`. -/
theorem mem_maximalIdeal_stalk_of_mem_prime {Y : Scheme.{u}}
    (U : Y.affineOpens) {y : Y} (hyU : y ∈ U.1) {s : Γ(Y, U.1)}
    (hs : s ∈ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal) :
    (Y.presheaf.germ U.1 y hyU).hom s ∈ maximalIdeal (Y.presheaf.stalk y) := by
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨y, hyU⟩
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (Y.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal s).mpr hs

/-- On an affine open `U` of a scheme `Y`, a section outside the prime ideal of `y ∈ U`
maps to a unit in the stalk `𝒪_{Y, y}`. -/
theorem isUnit_germ_of_notMem_prime {Y : Scheme.{u}}
    (U : Y.affineOpens) {y : Y} (hyU : y ∈ U.1) {s : Γ(Y, U.1)}
    (hs : s ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal) :
    IsUnit ((Y.presheaf.germ U.1 y hyU).hom s) := by
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := (Y.presheaf.germ U.1 y hyU).hom.toAlgebra
  have := U.2.isLocalization_stalk ⟨y, hyU⟩
  let eAlg := IsLocalization.algEquiv (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl
    (Localization.AtPrime (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal) (Y.presheaf.stalk y)
  have heAlg : ∀ r, eAlg (algebraMap _ _ r) = (Y.presheaf.germ U.1 y hyU).hom r := eAlg.commutes
  rw [← heAlg s]
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ s).mpr hs).map eAlg.toRingHom.toMonoidHom

/-- At a codimension-one point `w` of a normal locally Noetherian integral scheme `W`, the order of
vanishing of a nonzero stalk element `a ∈ 𝒪_{W, w}` in the function field equals its normalized
discrete valuation `addVal`. -/
theorem ord_algebraMap_stalk_eq_addVal {W : Scheme.{u}} [IsIntegral W] [IsNormalScheme W]
    [IsLocallyNoetherian W] (w : CodimensionOnePoint W) {a : W.presheaf.stalk w.1} (ha : a ≠ 0) :
    W.ord (algebraMap (W.presheaf.stalk w.1) W.functionField a) w.1 =
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1) a).toNat : ℤ) := by
  let V := W.presheaf.stalk w.1
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme w
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ0 : algebraMap V W.functionField π ≠ 0 := fun h0 ↦
    hπ.ne_zero (IsFractionRing.injective V W.functionField (h0.trans (map_zero _).symm))
  have hord_pos : 1 ≤ W.ord (algebraMap V W.functionField π) w.1 := by
    have := Scheme.ord_algebraMap_nonneg (X := W) (x := w.1) hπ.ne_zero; by_contra hlt
    obtain ⟨b, hb⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg
      (show 0 ≤ W.ord (algebraMap V W.functionField π)⁻¹ w.1 by rw [Scheme.ord_inv]; omega)
    exact hπ.not_isUnit (IsUnit.of_mul_eq_one b (IsFractionRing.injective V W.functionField
      (by rw [map_mul, hb, map_one, mul_inv_cancel₀ hπ0])))
  have hupow : ∀ (k : ℕ) (u : Vˣ), W.ord (algebraMap V W.functionField ((u : V) * π ^ k)) w.1 =
      (k : ℤ) * W.ord (algebraMap V W.functionField π) w.1 := fun k u ↦ by
    have hu0 : algebraMap V W.functionField (u : V) ≠ 0 := fun h0 ↦
      Units.ne_zero u (IsFractionRing.injective V W.functionField (h0.trans (map_zero _).symm))
    rw [map_mul, map_pow, W.ord_mul hu0 (pow_ne_zero k hπ0),
      Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit, zero_add, W.ord_pow]
  have hord1 : W.ord (algebraMap V W.functionField π) w.1 = 1 := by
    obtain ⟨g, hg⟩ := SchemeWeilDivisor.exists_orderAt_eq w 1
    rw [SchemeWeilDivisor.orderAt_apply] at hg
    obtain ⟨r, hr⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg (hg.symm ▸ zero_le_one)
    have hr0 : r ≠ 0 := by rintro rfl; rw [map_zero] at hr; exact Units.ne_zero _ hr.symm
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ
    have h1 := hupow k u; rw [← hu, hr, hg] at h1; by_cases hk : k = 0
    · simp [hk] at h1
    · have : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      nlinarith
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [IsDiscreteValuationRing.addVal_def a u hπ k hu, ENat.toNat_natCast, hu, hupow, hord1,
    mul_one]

private lemma primeDivisorIdeal_isEffectiveCartier {Z : Scheme.{u}}
    [IsRegular Z] (z : CodimensionOnePoint Z) : (Z.primeDivisorIdeal z).IsEffectiveCartier := by
  have := IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Z
  rw [Scheme.primeDivisorIdeal_def]
  exact Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton z.2

private lemma primeDivisorIdeal_toCartierDivisor_toWeilDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsNoetherian Z] [IsRegular Z] (z : CodimensionOnePoint Z) :
    (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor.toWeilDivisor =
      WeilDivisor.ofPoint z := by
  have hEC := primeDivisorIdeal_isEffectiveCartier z; ext y
  obtain ⟨U, hyU, a, -, hUa⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hEC y.1
  have : Nonempty U.1 := ⟨⟨y.1, hyU⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyU _
    (hEC.toCartierDivisor_restrict_of_ideal_eq_span U hUa).symm]
  simp only [Units.val_mk0, ← Z.algebraMap_germ_eq_germToFunctionField hyU a]
  have hygerm0 : Z.presheaf.germ U.1 y.1 hyU a ≠ 0 :=
    (map_ne_zero_iff _ (germ_injective_of_isIntegral Z y.1 hyU)).mpr
      (hEC.ne_zero_of_ideal_eq_span hUa)
  have hmap := congrArg (Ideal.map (Z.presheaf.germ U.1 y.1 hyU).hom) hUa
  rw [Ideal.map_span, Set.image_singleton, Scheme.primeDivisorIdeal_def] at hmap
  by_cases hyz : y = z
  · subst hyz; rw [WeilDivisor.coeff_ofPoint_self]
    rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes
      hyU specializes_rfl] at hmap
    exact Scheme.ord_algebraMap_stalk_eq_one y.2 specializes_rfl hmap
  · rw [WeilDivisor.coeff_ofPoint_of_ne hyz]
    rw [Scheme.IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_not_specializes
      hyU (fun hsp ↦ hyz (CodimensionOnePoint.eq_of_specializes hsp).symm)] at hmap
    rw [Scheme.ord_algebraMap_stalk_eq_zero_iff y.2 specializes_rfl hygerm0, Ideal.mem_comap,
      TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Ideal.span_singleton_eq_top.mp hmap.symm

private lemma primeDivisorIdeal_pow_isEffectiveCartier {Z : Scheme.{u}}
    [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (Z.primeDivisorIdeal z ^ m).IsEffectiveCartier := by
  let D : Scheme.IdealSheafData.effectiveCartierSubmonoid Z :=
    ⟨Z.primeDivisorIdeal z, Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mpr
      (primeDivisorIdeal_isEffectiveCartier z)⟩
  exact Scheme.IdealSheafData.mem_effectiveCartierSubmonoid_iff.mp
    (by simpa only [Scheme.IdealSheafData.coe_pow_effectiveCartierSubmonoid] using (D ^ m).2)

private lemma primeDivisorIdeal_pow_toCartierDivisor {Z : Scheme.{u}} [IsIntegral Z]
    [IsRegular Z] (z : CodimensionOnePoint Z) (m : ℕ) :
    (primeDivisorIdeal_pow_isEffectiveCartier z m).toCartierDivisor =
      m • (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor := by
  induction m with
  | zero =>
    simp only [zero_smul]
    exact (Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
      (Scheme.IdealSheafData.isEffectiveCartier_top Z) (pow_zero _)).trans
        Scheme.IdealSheafData.toCartierDivisor_top
  | succ k ih =>
    rw [add_smul, one_smul, ← ih]
    exact (Scheme.IdealSheafData.IsEffectiveCartier.toCartierDivisor_congr _
      (TauCeti.isEffectiveCartier_mul (primeDivisorIdeal_pow_isEffectiveCartier z k)
        (primeDivisorIdeal_isEffectiveCartier z)) (pow_succ _ k)).trans
      (Scheme.IdealSheafData.toCartierDivisor_mul _ _)

/-- On a regular normal Noetherian integral scheme `Z`, an effective Cartier ideal sheaf `K` is
contained in `(primeDivisorIdeal z) ^ m` if and only if the associated Weil divisor has coefficient
at least `m` at `z`. -/
theorem isEffectiveCartier_le_primeDivisorIdeal_pow_iff {Z : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] [IsNoetherian Z] [IsRegular Z]
    {K : Z.IdealSheafData} (hK : K.IsEffectiveCartier) (z : CodimensionOnePoint Z) (m : ℕ) :
    K ≤ Z.primeDivisorIdeal z ^ m ↔
      (m : ℤ) ≤ WeilDivisor.coeff hK.toCartierDivisor.toWeilDivisor z := by
  rw [Scheme.IdealSheafData.IsEffectiveCartier.le_iff_isEffective_sub
    (primeDivisorIdeal_pow_isEffectiveCartier z m) hK,
    Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme,
    ← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
    Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply,
    primeDivisorIdeal_pow_toCartierDivisor,
    ← Scheme.CartierDivisor.toWeilDivisorHom_apply
      (m • (primeDivisorIdeal_isEffectiveCartier z).toCartierDivisor),
    map_nsmul, Scheme.CartierDivisor.toWeilDivisorHom_apply,
    primeDivisorIdeal_toCartierDivisor_toWeilDivisor, sub_nonneg]
  have hK_eff : 0 ≤ hK.toCartierDivisor.toWeilDivisor :=
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme _).mp
      hK.isEffective_toCartierDivisor
  refine ⟨fun hle ↦ ?_, fun hm y ↦ ?_⟩
  · have hle_z := hle z
    change WeilDivisor.coeff (m • WeilDivisor.ofPoint z) z ≤
      WeilDivisor.coeff hK.toCartierDivisor.toWeilDivisor z at hle_z
    simpa only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, nsmul_eq_mul,
      mul_one] using hle_z
  · change WeilDivisor.coeff (m • WeilDivisor.ofPoint z) y ≤
      WeilDivisor.coeff hK.toCartierDivisor.toWeilDivisor y
    by_cases hyz : y = z
    · subst hyz; simpa only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_self, nsmul_eq_mul,
        mul_one] using hm
    · have h0 : (0 : ℤ) ≤ WeilDivisor.coeff hK.toCartierDivisor.toWeilDivisor y := hK_eff y
      simpa only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_ofPoint_of_ne hyz, nsmul_eq_mul,
        mul_zero] using h0

/-- The pullback along `g : Z ⟶ X` of the principal ideal sheaf generated by a global section
`s ∈ Γ(X, ⊤)` evaluates on every affine open `V` of `Z` to the principal ideal generated by
`g.appLE ⊤ V.1 le_top s`. -/
theorem ideal_comap_ofIdealTop_span {X Z : Scheme.{u}} [IsAffine X]
    (g : Z ⟶ X) (s : Γ(X, ⊤)) (V : Z.affineOpens) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).comap g).ideal V =
      Ideal.span {(g.appLE ⊤ V.1 le_top).hom s} := by
  rw [Scheme.IdealSheafData.ideal_comap_of_le _ g ⟨⊤, isAffineOpen_top X⟩ V le_top,
    ofIdealTop_ideal_top, Ideal.map_span, Set.image_singleton]

/-- Along a dominant morphism `g : Z ⟶ X` of integral schemes, taking the function-field germ of
`g.appLE ⊤ V.1 le_top s` on any nonempty affine open `V` equals `g.functionFieldMap` applied to the
function-field germ of `s`. -/
theorem germToFunctionField_appLE_top {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (g : Z ⟶ X) [IsDominant g] (V : Z.affineOpens) [Nonempty V.1] (s : Γ(X, ⊤)) :
    Z.germToFunctionField V.1 ((g.appLE ⊤ V.1 le_top).hom s) =
      g.functionFieldMap (X.germToFunctionField ⊤ s) := by
  have hcomm := ConcreteCategory.congr_hom (g.germToFunctionField_functionFieldMap ⊤) s
  simp only [CommRingCat.comp_apply] at hcomm
  exact (Z.presheaf.germ_res_apply (homOfLE (g.preimage_top.symm ▸ le_top))
    (genericPoint Z) _ _).trans hcomm.symm

/-- Pulling back the principal ideal sheaf of a nonzero global section `s ∈ Γ(X, ⊤)` along a
dominant morphism `g : Z ⟶ X` from an integral scheme onto an affine integral scheme produces an
effective Cartier ideal sheaf. -/
theorem comap_ofIdealTop_span_isEffectiveCartier {X Z : Scheme.{u}} [IsAffine X]
    [IsIntegral X] [IsIntegral Z] (g : Z ⟶ X) [IsDominant g] {s : Γ(X, ⊤)} (hs : s ≠ 0) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).comap g).IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]; intro z
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top z) (⊤ : Z.Opens).isOpen
  let V' : Z.affineOpens := ⟨V, hV⟩; have : Nonempty V'.1 := ⟨⟨z, hzV⟩⟩
  have hne0 : (g.appLE ⊤ V'.1 le_top).hom s ≠ 0 := fun h0 ↦ hs <|
    X.germToFunctionField_injective ⊤ <| (g.functionFieldMap.hom.injective (by
      rw [← germToFunctionField_appLE_top g V' s, h0, map_zero, map_zero])).trans
      (map_zero (X.germToFunctionField ⊤).hom).symm
  have : IsDomain Γ(Z, V'.1) := isDomain_sections_of_isIntegral V'.1 ⟨z, hzV⟩
  exact ⟨V', hzV, (g.appLE ⊤ V'.1 le_top).hom s, (isRegular_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr hne0)).isSMulRegular, ideal_comap_ofIdealTop_span g s V'⟩

/-- If a nonzero global section `s ∈ Γ(X, ⊤)` pulls back along a dominant morphism `g : Z ⟶ X`
(with `Z` regular, normal, Noetherian, and integral) to have vanishing order at least `m` at
`z ∈ Z^{(1)}`, then `ofIdealTop (span {s})` is contained in `((primeDivisorIdeal z) ^ m).map g`. -/
theorem le_map_primeDivisorIdeal_pow_of_ord {X Z : Scheme.{u}} [IsAffine X]
    [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [IsRegular Z]
    (g : Z ⟶ X) [IsDominant g] (z : CodimensionOnePoint Z) (m : ℕ) {s : Γ(X, ⊤)} (hs : s ≠ 0)
    (hord : (m : ℤ) ≤ Z.ord (g.functionFieldMap (X.germToFunctionField ⊤ s)) z.1) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) ≤ (Z.primeDivisorIdeal z ^ m).map g := by
  rw [Scheme.IdealSheafData.le_map_iff_comap_le]
  have hK := comap_ofIdealTop_span_isEffectiveCartier g hs
  rw [isEffectiveCartier_le_primeDivisorIdeal_pow_iff hK z m]
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top z.1) (⊤ : Z.Opens).isOpen
  let V' : Z.affineOpens := ⟨V, hV⟩; have : Nonempty V'.1 := ⟨⟨z.1, hzV⟩⟩
  change (m : ℤ) ≤ WeilDivisor.coeff hK.toCartierDivisor.toWeilDivisor z
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z hzV _
    (hK.toCartierDivisor_restrict_of_ideal_eq_span V' (ideal_comap_ofIdealTop_span g s V')).symm]
  simpa only [Units.val_mk0, germToFunctionField_appLE_top g V' s] using hord

/-- The valuative multiplier ideal `X.multiplierIdeal K I α` is contained in the pushforward term
associated to any smooth `K`-modification `f : Y ⟶ X`, compatible canonical divisors `(K_X, K_Y)`,
and codimension-one point `e` with log discrepancy `≥ 1` and `I.comap f ≤ primeDivisorIdeal e ^ r`.
-/
theorem multiplierIdeal_le_primeDivisorIdeal_pow_map {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    {K_X : SchemeWeilDivisor X}
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    {K_Y : SchemeWeilDivisor Y}
    (hcomp_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    (e : CodimensionOnePoint Y) (hA : 1 ≤ SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y e)
    (I : X.IdealSheafData) (α : ℝ) (r : ℕ) (hIr : I.comap f ≤ Y.primeDivisorIdeal e ^ r) :
    X.multiplierIdeal K I α ≤ (Y.primeDivisorIdeal e ^
      (⌊α * (r : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y e⌋).toNat).map f := by
  change (⨅ (Y' : Scheme.{u}) (_ : Y'.Over (Spec (.of K))) (_ : IsIntegral Y')
    (_ : IsNormalScheme Y') (_ : IsNoetherian Y') (_ : LocallyOfFiniteType (Y' ↘ Spec (.of K)))
    (_ : Y'.IsSmoothVarietyOver K) (f' : Y' ⟶ X) (_ : f'.IsOver (Spec (.of K)))
    (_ : IsModification f') (K_X' : SchemeWeilDivisor X)
    (hRC : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X' + 0))
    (K_Y' : SchemeWeilDivisor Y')
    (_ : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f' K_X' K_Y')
    (y' : CodimensionOnePoint Y')
    (_ : 1 ≤ SchemeWeilDivisor.logDiscrepancy f' K_X' 0 hRC K_Y' y')
    (r' : ℕ) (_ : I.comap f' ≤ Y'.primeDivisorIdeal y' ^ r'),
    (Y'.primeDivisorIdeal y' ^
      (⌊α * (r' : ℝ) + 1 - SchemeWeilDivisor.logDiscrepancy f' K_X' 0 hRC K_Y' y'⌋).toNat).map
        f') ≤ _
  exact iInf_le_of_le Y <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le f <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K_X <| iInf_le_of_le hRC_X <|
    iInf_le_of_le K_Y <| iInf_le_of_le hcomp_f <| iInf_le_of_le e <| iInf_le_of_le hA <|
    iInf_le_of_le r <| iInf_le _ hIr

end IdealSheafHelpers

/-! ### 2. Local UFD, Étale Coordinate, and Order-of-Product Helpers -/

section LocalUFDHelpers

private lemma exists_pow_mul_of_dvd_prime_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {p g b : R} (hp : Prime p) :
    ∀ n : ℕ, g ∣ p ^ n * b → ∃ k : ℕ, ∃ g' : R, g = p ^ k * g' ∧ g' ∣ b
  | 0, h => ⟨0, g, by simp, by simpa using h⟩
  | n + 1, h => by
    rw [pow_succ', mul_assoc] at h
    by_cases hpg : p ∣ g
    · obtain ⟨g₁, hg₁_eq⟩ := hpg; obtain ⟨q, hq⟩ := h
      obtain ⟨k, g', hg', hg'b⟩ := exists_pow_mul_of_dvd_prime_pow_mul (g := g₁) (b := b) hp n
        ⟨q, mul_left_cancel₀ hp.ne_zero (by rw [hg₁_eq] at hq; linear_combination hq)⟩
      exact ⟨k + 1, g', by rw [hg₁_eq, hg', pow_succ', mul_assoc], hg'b⟩
    · obtain ⟨q, hq⟩ := h
      obtain ⟨q', hq'⟩ := (hp.dvd_or_dvd ⟨p ^ n * b, hq.symm⟩).resolve_left hpg
      exact exists_pow_mul_of_dvd_prime_pow_mul (g := g) (b := b) hp n
        ⟨q', mul_left_cancel₀ hp.ne_zero (by rw [hq'] at hq; linear_combination hq)⟩

/-- In an integral domain `R`, any divisor of `(∏ i ∈ s, f i) ^ m`, where each `f i` is either a
unit or prime, is associated to a product `∏ i ∈ s, f i ^ e i` for some exponent function `e`. -/
theorem exists_associated_prod_pow_of_dvd_prod_pow {R ι : Type*} [CommRing R] [IsDomain R]
    (f : ι → R) :
    ∀ (s : Finset ι), (∀ i ∈ s, IsUnit (f i) ∨ Prime (f i)) →
      ∀ (m : ℕ) (g : R), g ∣ (∏ i ∈ s, f i) ^ m →
        ∃ e : ι → ℕ, Associated g (∏ i ∈ s, f i ^ e i) := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro _ _ g hg; rw [Finset.prod_empty, one_pow] at hg
    exact ⟨fun _ ↦ 0, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hg)⟩
  | insert a s has ih =>
    intro hfa m g hg; rw [Finset.prod_insert has, mul_pow] at hg
    have hfa' : ∀ i ∈ s, IsUnit (f i) ∨ Prime (f i) :=
      fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi)
    rcases hfa a (Finset.mem_insert_self a s) with hu | hp
    · obtain ⟨q, hq⟩ := hg; obtain ⟨u, hu'⟩ := hu.pow m
      obtain ⟨e, he⟩ := ih hfa' m g ⟨(↑u⁻¹ : R) * q, by
        calc (∏ i ∈ s, f i) ^ m = (↑u⁻¹ : R) * (↑u * (∏ i ∈ s, f i) ^ m) := by simp [← mul_assoc]
          _ = g * ((↑u⁻¹ : R) * q) := by rw [hu', hq]; ring⟩
      refine ⟨Function.update e a 0, ?_⟩
      rw [Finset.prod_insert has, Function.update_self, pow_zero, one_mul]
      exact he.trans (Associated.of_eq (Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (by rintro rfl; exact has hi)]))
    · obtain ⟨k, g', rfl, hg'⟩ := exists_pow_mul_of_dvd_prime_pow_mul hp m hg
      obtain ⟨e, he⟩ := ih hfa' m g' hg'
      refine ⟨Function.update e a k, ?_⟩; rw [Finset.prod_insert has, Function.update_self]
      exact (Associated.mul_left (f a ^ k) he).trans (Associated.of_eq (congrArg (f a ^ k * ·)
        (Finset.prod_congr rfl fun i hi ↦
          by rw [Function.update_of_ne (by rintro rfl; exact has hi)])))

private noncomputable def mvPolynomialQuotientXEquiv (K : Type u) [Field K] {n : ℕ} (k : Fin n) :
    (MvPolynomial (Fin n) K ⧸ Ideal.span {MvPolynomial.X (R := K) k}) ≃ₐ[K]
      MvPolynomial {j : Fin n // j ≠ k} K := by
  classical
  let J : Ideal (MvPolynomial (Fin n) K) := Ideal.span {MvPolynomial.X k}
  let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial {j : Fin n // j ≠ k} K :=
    MvPolynomial.aeval fun j ↦ if h : j = k then 0 else MvPolynomial.X ⟨j, h⟩
  let ι : MvPolynomial {j : Fin n // j ≠ k} K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.rename Subtype.val
  have hπι : π.comp ι = AlgHom.id K _ := MvPolynomial.algHom_ext fun j ↦ by
    change π (MvPolynomial.rename Subtype.val (MvPolynomial.X j)) = MvPolynomial.X j
    rw [MvPolynomial.rename_X]; dsimp only [π]; rw [MvPolynomial.aeval_X]
    simp only [j.2, ↓reduceDIte, Subtype.coe_eta]
  have hq : (Ideal.Quotient.mkₐ K J).comp (ι.comp π) = Ideal.Quotient.mkₐ K J :=
    MvPolynomial.algHom_ext fun j ↦ by
      change Ideal.Quotient.mk J (ι (π (MvPolynomial.X j))) = Ideal.Quotient.mk J (MvPolynomial.X j)
      dsimp only [π]; rw [MvPolynomial.aeval_X]; split_ifs with h
      · subst h; rw [map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
      · dsimp only [ι]; rw [MvPolynomial.rename_X]
  have hker : RingHom.ker π.toRingHom = J := le_antisymm (fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.mp (by
      have h1 := AlgHom.congr_fun hq p; have hp0 : π p = 0 := hp
      simp only [AlgHom.comp_apply, hp0, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h1; exact h1.symm))
    ((Ideal.span_singleton_le_iff_mem _).mpr (by
      change π (MvPolynomial.X k) = 0; dsimp only [π]; rw [MvPolynomial.aeval_X]; simp))
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective fun p ↦ ⟨ι p, AlgHom.congr_fun hπι p⟩)

private lemma smooth_quotient_coord {K R : Type u} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (k : Fin c.n) :
    ((Ideal.Quotient.mk (Ideal.span {c.coord (MvPolynomial.X k)})).comp σ).Smooth := by
  let J : Ideal (MvPolynomial (Fin c.n) K) := Ideal.span {MvPolynomial.X k}
  let t : R := c.coord (MvPolynomial.X k); let eA := mvPolynomialQuotientXEquiv K k
  let eR : (R ⧸ J.map c.coord) ≃+* (R ⧸ Ideal.span {t}) :=
    (Ideal.quotientEquivAlgOfEq R (by rw [Ideal.map_span, Set.image_singleton])).toRingEquiv
  let ψ : MvPolynomial {j : Fin c.n // j ≠ k} K →+* (R ⧸ Ideal.span {t}) :=
    (eR.toRingHom.comp (Ideal.quotientMap (J.map c.coord) c.coord Ideal.le_comap_map)).comp
      eA.symm.toRingEquiv.toRingHom
  have hψ_et : ψ.Etale := RingHom.Etale.respectsIso.2 _ eA.symm.toRingEquiv <|
    RingHom.Etale.respectsIso.1 _ eR <|
      RingHom.Etale.isStableUnderBaseChange.quotientMap c.coord J c.etale
  have hcomp : ψ.comp MvPolynomial.C = (Ideal.Quotient.mk (Ideal.span {t})).comp σ := by
    ext a
    have heA : eA.symm (MvPolynomial.C a) = Ideal.Quotient.mk J (MvPolynomial.C a) :=
      eA.injective (by rw [eA.apply_symm_apply]; exact (eA.commutes a).symm)
    change eR (Ideal.quotientMap (J.map c.coord) c.coord Ideal.le_comap_map
      (eA.symm (MvPolynomial.C a))) = Ideal.Quotient.mk (Ideal.span {t}) (σ a)
    rw [heA, Ideal.quotientMap_mk, c.coord_C]; rfl
  rw [← hcomp]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance)
    (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp hψ_et).isStandardSmooth.smooth

/-- Every étale coordinate `c.coord (X k)` of an algebraic normal crossings chart `c` is a
non-zerodivisor in `R`. -/
theorem coord_X_mem_nonZeroDivisors {K R : Type*} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (k : Fin c.n) :
    c.coord (MvPolynomial.X k) ∈ nonZeroDivisors R := by
  let _ := c.coord.toAlgebra; let _ : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := R)
    (mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero (R := K) k))
  exact mem_nonZeroDivisors_iff_left.mpr fun x hmul ↦
    h (by simpa only [Algebra.smul_def, c.coord.algebraMap_toAlgebra, mul_zero] using hmul)

/-- If an étale coordinate `c.coord (X k)` lies in a prime ideal `P` of `R`, then its image in
`Localization.AtPrime P` is a prime element. -/
theorem prime_algebraMap_coord_atPrime {K R : Type u} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (k : Fin c.n) (P : Ideal R) [P.IsPrime]
    (hkP : c.coord (MvPolynomial.X k) ∈ P) :
    Prime (algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X k))) := by
  let t : R := c.coord (MvPolynomial.X k)
  obtain ⟨Q, hQprime, rfl⟩ : ∃ Q : Ideal (R ⧸ Ideal.span {t}), Q.IsPrime ∧
      Q.comap (Ideal.Quotient.mk (Ideal.span {t})) = P :=
    ⟨P.map (Ideal.Quotient.mk (Ideal.span {t})),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]),
      by rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hkP)]⟩
  set P' := Q.comap (Ideal.Quotient.mk (Ideal.span {t})); set RP := Localization.AtPrime P'
  have ht_ne : algebraMap R RP t ≠ 0 := fun h0 ↦ one_ne_zero ((mem_nonZeroDivisors_iff_left.mp
    (IsLocalization.map_nonZeroDivisors_le P'.primeCompl RP
      ⟨t, coord_X_mem_nonZeroDivisors c k, rfl⟩)) 1 (by simp [h0]))
  let _ : Algebra K (R ⧸ Ideal.span {t}) :=
    ((Ideal.Quotient.mk (Ideal.span {t})).comp σ).toAlgebra
  have : Algebra.Smooth K (R ⧸ Ideal.span {t}) :=
    RingHom.smooth_algebraMap.mp (smooth_quotient_coord c k)
  have : IsRegularRing (R ⧸ Ideal.span {t}) := TauCeti.IsRegularRing.of_smooth (R := K)
  have hspan : (Ideal.span {t}).map (algebraMap R RP) = Ideal.span {algebraMap R RP t} := by
    rw [Ideal.map_span, Set.image_singleton]
  have : IsLocalization Q.primeCompl (RP ⧸ (Ideal.span {t}).map (algebraMap R RP)) := by
    rw [← Q.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization
      (Algebra.algebraMapSubmonoid (R ⧸ Ideal.span {t}) P'.primeCompl)
      (RP ⧸ (Ideal.span {t}).map (algebraMap R RP)))
  have : IsRegularLocalRing (RP ⧸ Ideal.span {algebraMap R RP t}) := .of_ringEquiv
    ((IsLocalization.algEquiv Q.primeCompl _ (Localization.AtPrime Q)).toRingEquiv.symm.trans
      (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv)
  exact (Ideal.span_singleton_prime ht_ne).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

/-- Distinct étale coordinates `c.coord (X i)` and `c.coord (X j)` lying in a prime ideal `P` map
to non-associated elements of `Localization.AtPrime P`. -/
theorem not_associated_coord_X_of_ne {K R : Type u} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : AlgebraicChart K σ I) (P : Ideal R) [hP : P.IsPrime]
    {i j : Fin c.n} (hij : i ≠ j) (hiP : c.coord (MvPolynomial.X i) ∈ P)
    (hjP : c.coord (MvPolynomial.X j) ∈ P) :
    ¬ Associated (algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X i)))
      (algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X j))) := by
  rintro ⟨r, hr⟩
  let rloc : Localization.AtPrime P := r
  obtain ⟨⟨u, s, hs⟩, hrs⟩ := IsLocalization.surj P.primeCompl rloc; dsimp only at hrs
  have huP_not : u ∉ P := fun huP ↦ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hrs ▸
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P u).mpr huP)
      (r.isUnit.mul (IsLocalization.map_units (Localization.AtPrime P) ⟨s, hs⟩)))
  have hmul : algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X i) * u) =
      algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X j) * s) := by
    rw [map_mul, map_mul, ← hrs, ← mul_assoc, hr]
  obtain ⟨⟨t, ht⟩, hteq⟩ :=
    (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hmul
  dsimp only [Submonoid.coe_mul] at hteq
  let _ : Algebra K R := σ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin c.n) K) R := c.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin c.n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (c.coord_C a).symm
  have : Algebra.Etale (MvPolynomial (Fin c.n) K) R := c.etale
  let δ : Derivation K R R :=
    ((Algebra.linearMap (MvPolynomial (Fin c.n) K) R).compDer
      (MvPolynomial.pderiv i)).extendOfFormallyEtale R
  have hderiv := congrArg δ hteq
  have hxi : δ (c.coord (MvPolynomial.X i)) = 1 := by
    change δ (algebraMap (MvPolynomial (Fin c.n) K) R (MvPolynomial.X i)) = 1
    rw [Derivation.extendOfFormallyEtale_algebraMap]
    change c.coord (MvPolynomial.pderiv i (MvPolynomial.X i)) = 1
    rw [MvPolynomial.pderiv_X_self, map_one]
  have hxj : δ (c.coord (MvPolynomial.X j)) = 0 := by
    change δ (algebraMap (MvPolynomial (Fin c.n) K) R (MvPolynomial.X j)) = 0
    rw [Derivation.extendOfFormallyEtale_algebraMap]
    change c.coord (MvPolynomial.pderiv i (MvPolynomial.X j)) = 0
    rw [MvPolynomial.pderiv_X_of_ne hij.symm, map_zero]
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    hxi, hxj] at hderiv
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hderiv
  have htu : t * u = (t * (c.coord (MvPolynomial.X j) * δ s) + c.coord (MvPolynomial.X j) * s * δ t)
      - (t * (c.coord (MvPolynomial.X i) * δ u) + c.coord (MvPolynomial.X i) * u * δ t) := by
    linear_combination hderiv
  have htu_P : t * u ∈ P := by
    rw [htu]
    exact P.sub_mem (P.add_mem (P.mul_mem_left _ (P.mul_mem_right _ hjP))
      (P.mul_mem_right _ (P.mul_mem_right _ hjP))) (P.add_mem
        (P.mul_mem_left _ (P.mul_mem_right _ hiP)) (P.mul_mem_right _ (P.mul_mem_right _ hiP)))
  rcases hP.mem_or_mem htu_P with htP | huP <;> [exact ht htP; exact huP_not huP]

private lemma not_dvd_coord_X_of_ne {K R : Type u} [Field K] [CommRing R] [IsDomain R]
    {σ : K →+* R} {I : Ideal R} (c : AlgebraicChart K σ I) (P : Ideal R) [P.IsPrime]
    {i j : Fin c.n} (hij : i ≠ j) (hiP : c.coord (MvPolynomial.X i) ∈ P) :
    ¬ (algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X i)) ∣
      algebraMap R (Localization.AtPrime P) (c.coord (MvPolynomial.X j))) := by
  intro hdvd
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hpi := prime_algebraMap_coord_atPrime c i P hiP
  by_cases hjP : c.coord (MvPolynomial.X j) ∈ P
  · exact not_associated_coord_X_of_ne c P hij hiP hjP
      (hpi.associated_of_dvd (prime_algebraMap_coord_atPrime c j P hjP) hdvd)
  · exact hpi.not_isUnit (isUnit_of_dvd_unit hdvd
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P _).mpr hjP))

/-- A prime element `p` of a commutative ring divides a finite product `∏ i ∈ s, f i` if and only
if it divides `f i` for some `i ∈ s`. -/
theorem prime_dvd_finset_prod_iff {R ι : Type*} [CommRing R]
    {p : R} (hp : Prime p) (s : Finset ι) (f : ι → R) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact fun hd ↦ hp.not_isUnit (isUnit_of_dvd_one hd)
  | insert a s has ih =>
    rw [Finset.prod_insert has]; refine ⟨fun h ↦ ?_, ?_⟩
    · rcases hp.dvd_or_dvd h with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨i, hi, hdi⟩ := ih.mp hs; exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩
    · rintro ⟨i, hi, hdi⟩; rcases Finset.mem_insert.mp hi with rfl | his
      · exact dvd_mul_of_dvd_left hdi _
      · exact dvd_mul_of_dvd_right (ih.mpr ⟨i, his, hdi⟩) _

/-- If pairwise non-associated prime elements `p i` (`i ∈ s`) satisfy `p i ^ m i ∣ b` in an integral
domain `R`, then the product `∏ i ∈ s, p i ^ m i` divides `b`. -/
theorem dvd_prod_pow_of_forall_prime_pow_dvd {R ι : Type*} [CommRing R] [IsDomain R]
    (p : ι → R) (m : ι → ℕ) (b : R) :
    ∀ s : Finset ι, (∀ i ∈ s, Prime (p i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (p i) (p j)) →
      (∀ i ∈ s, p i ^ m i ∣ b) → (∏ i ∈ s, p i ^ m i) ∣ b := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro _ _ _; simp
  | insert a s has ih =>
    intro hp hna hdvd; rw [Finset.prod_insert has]
    obtain ⟨c, hc⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij ↦ hna i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have ha_dvd : p a ^ m a ∣ (∏ i ∈ s, p i ^ m i) * c := hc ▸ hdvd a (Finset.mem_insert_self a s)
    have hpa : Prime (p a) := hp a (Finset.mem_insert_self a s)
    have hcop : ∀ k : ℕ, ∀ c₀ : R, p a ^ k ∣ (∏ i ∈ s, p i ^ m i) * c₀ → p a ^ k ∣ c₀ := by
      intro k; induction k with
      | zero => intro _ _; simp
      | succ k ihk =>
        intro c₀ hk; rw [pow_succ'] at hk ⊢
        have hpa_not_prod : ¬ p a ∣ ∏ i ∈ s, p i ^ m i := fun hd ↦ by
          obtain ⟨i, hi, hdi⟩ := (prime_dvd_finset_prod_iff hpa s _).mp hd
          exact hna a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (by rintro rfl; exact has hi)
            (hpa.associated_of_dvd (hp i (Finset.mem_insert_of_mem hi)) (hpa.dvd_of_dvd_pow hdi))
        obtain ⟨c', rfl⟩ :=
          (hpa.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) hk)).resolve_left hpa_not_prod
        obtain ⟨q, hq⟩ := hk
        obtain ⟨d', hd'⟩ := ihk c' ⟨q, mul_left_cancel₀ hpa.ne_zero (by linear_combination hq)⟩
        exact ⟨d', by rw [hd']; ring⟩
    obtain ⟨d, hd⟩ := hcop (m a) c ha_dvd; exact ⟨d, by rw [hc, hd]; ring⟩

/-- In a unique factorization domain `R`, if every prime divisor of a nonzero element `b` is
associated to one of the prime elements `p i` (`i ∈ Λ`), then `b = u * ∏ i ∈ Λ, p i ^ e i` for some
unit `u` and exponents `e : ι → ℕ`. -/
theorem exists_prod_pow_associated_of_ufd {R ι : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (p : ι → R) (Λ : Finset ι)
    (hp : ∀ i ∈ Λ, Prime (p i)) {b : R} (hb0 : b ≠ 0)
    (hfac : ∀ q : R, Prime q → q ∣ b → ∃ i ∈ Λ, Associated q (p i)) :
    ∃ (e : ι → ℕ) (u : Rˣ), b = (u : R) * ∏ i ∈ Λ, p i ^ e i := by
  classical
  let _ := Classical.decEq R
  let _ : NormalizationMonoid R :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  induction hlen : (UniqueFactorizationMonoid.normalizedFactors b).card generalizing b with
  | zero =>
    have hunit : IsUnit b := by
      by_contra hnu; obtain ⟨q, hq⟩ := WfDvdMonoid.exists_irreducible_factor hnu hb0
      obtain ⟨q', hq'mem, -⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hb0 hq.1 hq.2
      have hpos : 0 < (UniqueFactorizationMonoid.normalizedFactors b).card :=
        Multiset.card_pos.mpr (by intro h0; rw [h0] at hq'mem; simp at hq'mem)
      omega
    exact ⟨fun _ ↦ 0, hunit.unit, by simp⟩
  | succ k ih =>
    have hne : (UniqueFactorizationMonoid.normalizedFactors b) ≠ 0 := by
      intro h0; simp [h0] at hlen
    obtain ⟨q, hqmem⟩ := Multiset.exists_mem_of_ne_zero hne
    have hqprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqmem)
    have hqdvd : q ∣ b := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqmem
    obtain ⟨i₀, hi₀, hassoc⟩ := hfac q hqprime hqdvd
    obtain ⟨b', rfl⟩ := hassoc.symm.dvd.trans hqdvd
    have hb'0 : b' ≠ 0 := right_ne_zero_of_mul hb0
    have hcard : (UniqueFactorizationMonoid.normalizedFactors b').card = k := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (hp i₀ hi₀).ne_zero hb'0,
        Multiset.card_add,
        UniqueFactorizationMonoid.normalizedFactors_irreducible (hp i₀ hi₀).irreducible,
        Multiset.card_singleton] at hlen; omega
    obtain ⟨e, u, hu⟩ :=
      ih hb'0 (fun q' hq'p hq'd ↦ hfac q' hq'p (hq'd.trans (dvd_mul_left _ _))) hcard
    refine ⟨Function.update e i₀ (e i₀ + 1), u, ?_⟩
    rw [hu, ← Finset.mul_prod_erase Λ (fun i ↦ p i ^ Function.update e i₀ (e i₀ + 1) i) hi₀,
      Function.update_self, pow_succ']
    have hrest : (∏ i ∈ Λ.erase i₀, p i ^ Function.update e i₀ (e i₀ + 1) i) =
        ∏ i ∈ Λ.erase i₀, p i ^ e i := Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, ← Finset.mul_prod_erase Λ (fun i ↦ p i ^ e i) hi₀]; ring

/-- Every prime element `π` in the stalk `𝒪_{Y, y₀}` of a Noetherian integral scheme `Y` at
a point `y₀` in an affine open `U` defines a codimension-one point `e ∈ U` specializing to `y₀`
whose prime ideal in `Γ(Y, U)` is the contraction of `(π)`. -/
theorem exists_codimOne_of_prime_stalk {Y : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y]
    (U : Y.affineOpens) {y₀ : Y} (hyU : y₀ ∈ U.1)
    {π : Y.presheaf.stalk y₀} (hπ : Prime π) :
    ∃ (e : CodimensionOnePoint Y) (heU : e.1 ∈ U.1), e.1 ⤳ y₀ ∧
      (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal =
        (Ideal.span {π}).comap (Y.presheaf.germ U.1 y₀ hyU).hom := by
  let R := Γ(Y, U.1); let P : Ideal R := (U.2.primeIdealOf ⟨y₀, hyU⟩).asIdeal
  let ι_P : R →+* Y.presheaf.stalk y₀ := (Y.presheaf.germ U.1 y₀ hyU).hom
  let _ : Algebra R (Y.presheaf.stalk y₀) := ι_P.toAlgebra
  have hlocP : IsLocalization.AtPrime (Y.presheaf.stalk y₀) P := U.2.isLocalization_stalk ⟨y₀, hyU⟩
  let eAlg : Localization.AtPrime P ≃ₐ[R] Y.presheaf.stalk y₀ :=
    IsLocalization.algEquiv P.primeCompl _ _
  let I_P : Ideal (Y.presheaf.stalk y₀) := Ideal.span {π}
  have hIP_prime : I_P.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  have hRP_noeth : IsNoetherianRing (Y.presheaf.stalk y₀) :=
    IsLocalization.isNoetherianRing P.primeCompl _ (IsLocallyNoetherian.component_noetherian U)
  have hIP_ht_le : I_P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    I_P I_P ⟨⟨hIP_prime, le_rfl⟩, fun _ ⟨_, hle⟩ _ ↦ hle⟩
  let Q : Ideal R := I_P.comap ι_P; have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap ι_P
  have hQP : Q ≤ P :=
    ((IsLocalization.AtPrime.orderIsoOfPrime (Y.presheaf.stalk y₀) P) ⟨I_P, hIP_prime⟩).2.2
  have hR_dom : IsDomain R := isDomain_sections_of_isIntegral U.1 ⟨y₀, hyU⟩
  have hLoc_dom : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hRP_dom : IsDomain (Y.presheaf.stalk y₀) :=
    Function.Injective.isDomain eAlg.symm.toRingEquiv.toRingHom eAlg.symm.injective
  have hQ_ht_le : Q.height ≤ 1 := by
    change Q.height ≤ ((1 : ℕ) : ℕ∞); rw [Ideal.height_le_iff]; intro q hq hqlt
    let iso := IsLocalization.AtPrime.orderIsoOfPrime (Y.presheaf.stalk y₀) P
    let q_P := iso.symm ⟨q, hq, hqlt.le.trans hQP⟩
    have hq_P_lt : q_P.1 < I_P := by
      have hlt_sub : q_P < ⟨I_P, hIP_prime⟩ := by
        rw [← iso.lt_iff_lt, iso.apply_symm_apply]; exact hqlt
      exact hlt_sub
    have hq_P_ht : q_P.1.height < 1 :=
      lt_of_lt_of_le ((Ideal.height_le_iff.mp hIP_ht_le) q_P.1 q_P.2 hq_P_lt) le_rfl
    have hq_P_0 : q_P.1.height = 0 := by
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hq_P_ht)
      rw [← hn] at hq_P_ht ⊢; norm_cast at hq_P_ht ⊢; omega
    have hq_P_min := @Ideal.height_eq_zero_iff (Y.presheaf.stalk y₀) _ q_P.1 q_P.2 |>.mp hq_P_0
    have hq_P_bot : q_P.1 = ⊥ :=
      le_antisymm (hq_P_min.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
    have hq_bot : q = ⊥ := by
      have h2 := congrArg (fun x : {p // p.IsPrime ∧ p ≤ P} ↦ x.1)
        (iso.apply_symm_apply ⟨q, hq, hqlt.le.trans hQP⟩)
      change (iso q_P).1 = q at h2; rw [← h2]; change q_P.1.comap ι_P = ⊥
      rw [hq_P_bot, Ideal.comap_bot_of_injective ι_P
        (IsLocalization.injective (Y.presheaf.stalk y₀) P.primeCompl_le_nonZeroDivisors)]
    rw [hq_bot, Ideal.height_bot]; exact zero_lt_one
  have hQ_ne_bot : Q ≠ ⊥ := fun hQbot ↦ by
    obtain ⟨⟨a, s, hs⟩, hrs⟩ := IsLocalization.surj P.primeCompl π; dsimp only at hrs
    have ha_mem : a ∈ Q := Ideal.mem_comap.mpr
      (hrs ▸ Ideal.mul_mem_right _ I_P (Ideal.subset_span rfl))
    rw [hQbot] at ha_mem; have ha0 : a = 0 := ha_mem; rw [ha0, map_zero, mul_comm] at hrs
    exact hπ.ne_zero (mul_left_cancel₀
      (IsLocalization.map_units (Y.presheaf.stalk y₀) ⟨s, hs⟩).ne_zero (by rw [hrs, mul_zero]))
  have hQ_ht : Q.height = 1 := by
    have hne0 : Q.height ≠ 0 := fun h0 ↦ hQ_ne_bot
      (le_antisymm ((Ideal.height_eq_zero_iff.mp h0).2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hQ_ht_le)
    rw [← hn] at hQ_ht_le hne0 ⊢; norm_cast at hQ_ht_le hne0 ⊢; omega
  have _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let q_pt : Spec (.of R) := ⟨Q, hQ_prime⟩; let e_pt : Y := U.2.fromSpec q_pt
  have heU : e_pt ∈ U.1 := by
    change e_pt ∈ (U.1 : Set Y); rw [← U.2.range_fromSpec]; exact Set.mem_range_self q_pt
  have he_coh : Order.coheight e_pt = 1 :=
    (coheight_eq_of_isOpenImmersion U.2.fromSpec).trans
      ((idealHeight_eq_coheight (.of R) q_pt).symm.trans hQ_ht)
  have hsp : e_pt ⤳ y₀ := by
    have hfrom := ((PrimeSpectrum.le_iff_specializes q_pt (U.2.primeIdealOf ⟨y₀, hyU⟩)).mp hQP).map
      U.2.fromSpec.continuous
    rwa [U.2.fromSpec_primeIdealOf ⟨y₀, hyU⟩] at hfrom
  exact ⟨⟨e_pt, he_coh⟩, heU, hsp, congrArg PrimeSpectrum.asIdeal
    (U.2.fromSpec.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf ⟨e_pt, heU⟩))⟩

/-- Each boundary coordinate `x_i` of an algebraic normal crossings chart `c_U` vanishing at `y₀`
defines a codimension-one point `e ∈ U` specializing to `y₀` with `Y.ord x_i e = 1` and
`Y.ord x_j e = 0` for all boundary indices `j ≠ i`. -/
theorem exists_codimOne_of_chart_coord {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    (U : Y.affineOpens) {y₀ : Y} (hyU : y₀ ∈ U.1) [Nonempty U.1]
    {B : Y.IdealSheafData} (c_U : AlgebraicChart K
      (((Y.baseRingToStructurePresheaf K).app (op U.1)).hom) (B.ideal U))
    (i : Fin c_U.r)
    (hiP : c_U.coord (MvPolynomial.X (Fin.castLE c_U.le i)) ∈
      (U.2.primeIdealOf ⟨y₀, hyU⟩).asIdeal) :
    ∃ (e : CodimensionOnePoint Y) (heU : e.1 ∈ U.1), e.1 ⤳ y₀ ∧
      (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal =
        (Ideal.span (Set.singleton ((Y.presheaf.germ U.1 y₀ hyU).hom
          (c_U.coord (MvPolynomial.X (Fin.castLE c_U.le i)))))).comap
            (Y.presheaf.germ U.1 y₀ hyU).hom ∧
      Y.ord (Y.germToFunctionField U.1 (c_U.coord (MvPolynomial.X (Fin.castLE c_U.le i))))
        e.1 = 1 ∧
      ∀ j : Fin c_U.r, j ≠ i →
        Y.ord (Y.germToFunctionField U.1 (c_U.coord (MvPolynomial.X (Fin.castLE c_U.le j))))
          e.1 = 0 := by
  let R := Γ(Y, U.1); let P : Ideal R := (U.2.primeIdealOf ⟨y₀, hyU⟩).asIdeal
  let ι_P : R →+* Y.presheaf.stalk y₀ := (Y.presheaf.germ U.1 y₀ hyU).hom
  let _ : Algebra R (Y.presheaf.stalk y₀) := ι_P.toAlgebra
  have hlocP : IsLocalization.AtPrime (Y.presheaf.stalk y₀) P := U.2.isLocalization_stalk ⟨y₀, hyU⟩
  let k := Fin.castLE c_U.le i; let x_i : R := c_U.coord (MvPolynomial.X k)
  let eAlg : Localization.AtPrime P ≃ₐ[R] Y.presheaf.stalk y₀ :=
    IsLocalization.algEquiv P.primeCompl _ _
  have heAlg : ∀ r : R, eAlg (algebraMap R (Localization.AtPrime P) r) = ι_P r := eAlg.commutes
  have hprime_P : Prime (ι_P x_i) := by
    rw [← heAlg x_i]
    exact (MulEquiv.prime_iff eAlg.toRingEquiv.toMulEquiv).mpr
      (prime_algebraMap_coord_atPrime c_U k P hiP)
  obtain ⟨e, heU, hsp, hprime_eq⟩ := exists_codimOne_of_prime_stalk U hyU hprime_P
  have hx_mem_prime : x_i ∈ (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := by
    rw [hprime_eq]; exact Ideal.mem_comap.mpr (Ideal.subset_span (Set.mem_singleton _))
  let _ : Algebra R (Y.presheaf.stalk e.1) := (Y.presheaf.germ U.1 e.1 heU).hom.toAlgebra
  have hlocE : IsLocalization.AtPrime (Y.presheaf.stalk e.1)
      (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := U.2.isLocalization_stalk ⟨e.1, heU⟩
  let eAlgE : Localization.AtPrime (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal ≃ₐ[R]
      Y.presheaf.stalk e.1 :=
    IsLocalization.algEquiv (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal.primeCompl _ _
  have heAlgE : ∀ r : R, eAlgE (algebraMap R _ r) = (Y.presheaf.germ U.1 e.1 heU).hom r :=
    eAlgE.commutes
  have hprime_E : Prime ((Y.presheaf.germ U.1 e.1 heU).hom x_i) := by
    rw [← heAlgE x_i]
    exact (MulEquiv.prime_iff eAlgE.toRingEquiv.toMulEquiv).mpr
      (prime_algebraMap_coord_atPrime c_U k _ hx_mem_prime)
  have hord_self : Y.ord (Y.germToFunctionField U.1 x_i) e.1 = 1 := by
    rw [← Y.algebraMap_germ_eq_germToFunctionField heU x_i,
      ord_algebraMap_stalk_eq_addVal e hprime_E.ne_zero]
    have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme e
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk e.1)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hprime_E.ne_zero hϖ
    have hm1 : m = 1 := by
      rcases eq_or_ne m 0 with rfl | hm0
      · exact (hprime_E.not_isUnit (by rw [hu, pow_zero, mul_one]; exact u.isUnit)).elim
      · by_contra hm_ne1; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ m)
        rcases hprime_E.irreducible.isUnit_or_isUnit
            (show (Y.presheaf.germ U.1 e.1 heU).hom x_i = ϖ * ((u : _) * ϖ ^ (m' + 1)) by
              rw [hu]; ring) with h1 | h2
        · exact hϖ.not_isUnit h1
        · exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨(u : _) * ϖ ^ m', by rw [pow_succ]; ring⟩ h2)
    subst hm1; rw [IsDiscreteValuationRing.addVal_def _ u hϖ 1 (by simpa using hu)]; simp
  refine ⟨e, heU, hsp, hprime_eq, hord_self, fun j hj ↦ ?_⟩
  have hR_dom : IsDomain R := isDomain_sections_of_isIntegral U.1 ⟨y₀, hyU⟩
  let x_j : R := c_U.coord (MvPolynomial.X (Fin.castLE c_U.le j))
  have hxj_not_mem : x_j ∉ (U.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := fun hmem ↦ by
    rw [hprime_eq, Ideal.mem_comap] at hmem
    change ι_P x_j ∈ Ideal.span {ι_P x_i} at hmem; rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    exact not_dvd_coord_X_of_ne c_U P (fun h ↦ hj (Fin.castLE_injective c_U.le h).symm) hiP
      ⟨eAlg.symm q, eAlg.injective (by rw [map_mul, eAlg.apply_symm_apply, heAlg, heAlg, hq])⟩
  rw [← Y.algebraMap_germ_eq_germToFunctionField heU x_j]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit (isUnit_germ_of_notMem_prime U heU hxj_not_mem)

/-- At a codimension-one point `w` of a normal locally Noetherian scheme `W`, any nonzero
stalk element has finite additive valuation (`addVal ≠ ⊤`). -/
theorem addVal_ne_top_of_ne_zero {W : Scheme.{u}} [IsNormalScheme W]
    [IsLocallyNoetherian W] (w : CodimensionOnePoint W) {z : W.presheaf.stalk w.1} (hz : z ≠ 0) :
    IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1) z ≠ ⊤ := by
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme w
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (W.presheaf.stalk w.1)
  obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hϖ
  rw [IsDiscreteValuationRing.addVal_def z u hϖ k hk]; simp

/-- Along a ring homomorphism `φ : S →+* 𝒪_{W, w}` into the DVR stalk at `w ∈ W^{(1)}`, the
discrete valuation of `φ (u * ∏ i ∈ Λ, x i ^ e i)` equals `∑ i ∈ Λ, e i * addVal (φ (x i))` when
each `φ (x i) ≠ 0`. -/
theorem ord_stalk_prod_pow {W : Scheme.{u}} [IsNormalScheme W]
    [IsNoetherian W] {S : Type*} [CommRing S] (wpt : CodimensionOnePoint W)
    (φ : S →+* W.presheaf.stalk wpt.1) {ι : Type*} (Λ : Finset ι)
    (b : S) (u : Sˣ) (x : ι → S) (e : ι → ℕ)
    (hfac : b = (u : S) * ∏ i ∈ Λ, x i ^ e i) (hx_ne : ∀ i ∈ Λ, φ (x i) ≠ 0) :
    ((IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1) (φ b)).toNat : ℤ) =
      ∑ i ∈ Λ, (e i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1)
        (φ (x i))).toNat : ℤ) := by
  classical
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme wpt
  have hu_eq : IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1) (φ (u : S)) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_of_unit (u.map φ.toMonoidHom)
  have hprod_eq : ∀ s : Finset ι, (∀ i ∈ s, φ (x i) ≠ 0) →
      IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1) (∏ i ∈ s, φ (x i) ^ e i) ≠ ⊤ ∧
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1)
        (∏ i ∈ s, φ (x i) ^ e i)).toNat : ℤ) =
        ∑ i ∈ s, (e i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1)
          (φ (x i))).toNat : ℤ) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      obtain ⟨hs_nt, hs_sum⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (W.presheaf.stalk wpt.1)
      obtain ⟨na, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (hs a (Finset.mem_insert_self a s)) hϖ
      have hna : IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1) (φ (x a)) = (na : ℕ∞) :=
        IsDiscreteValuationRing.addVal_def _ ua hϖ na hua
      have hpow_eq : IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1) (φ (x a) ^ e a) =
          ((e a * na : ℕ) : ℕ∞) := by
        rw [AddValuation.map_pow, hna, ← Nat.cast_smul_eq_nsmul ℕ∞, smul_eq_mul, Nat.cast_mul]
      have hpow_nt : IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1) (φ (x a) ^ e a) ≠ ⊤ :=
        by rw [hpow_eq]; exact ENat.natCast_ne_top _
      have hpow_val : ((IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1)
          (φ (x a) ^ e a)).toNat : ℤ) =
          (e a : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk wpt.1)
            (φ (x a))).toNat : ℤ) := by
        rw [hpow_eq, hna]; simp [Nat.cast_mul]
      rw [Finset.prod_insert has, AddValuation.map_mul]
      refine ⟨WithTop.add_ne_top.mpr ⟨hpow_nt, hs_nt⟩, ?_⟩
      rw [ENat.toNat_add hpow_nt hs_nt, Nat.cast_add, hpow_val, hs_sum, Finset.sum_insert has]
  obtain ⟨_, hsum⟩ := hprod_eq Λ hx_ne
  rw [hfac, map_mul, map_prod]; simp_rw [map_pow]
  rw [AddValuation.map_mul, hu_eq, zero_add]; exact hsum

/-- If a stalk element `b_stalk ∈ 𝒪_{Y, y₀}` factors as a unit times a product of powers of nonzero
sections `x j ∈ Γ(Y, U)` and `e ∈ Y^{(1)} ∩ U` specializes to `y₀` with Kronecker-delta vanishing
orders `ord_e(x i) = 1` and `ord_e(x j) = 0` (`j ≠ i`), then the specialization of `b_stalk` to
`𝒪_{Y, e}` has vanishing order `r i` at `e`. -/
theorem ord_Y_prod_pow_at_coord {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] (U : Y.affineOpens) {y₀ : Y} (hyU : y₀ ∈ U.1) [Nonempty U.1]
    {ι : Type*} (Λ : Finset ι) (x : ι → Γ(Y, U.1)) (hx_ne : ∀ i, x i ≠ 0)
    (b_stalk : Y.presheaf.stalk y₀) (u : (Y.presheaf.stalk y₀)ˣ) (r : ι → ℕ)
    (hfac : b_stalk = (u : _) * ∏ i ∈ Λ, ((Y.presheaf.germ U.1 y₀ hyU).hom (x i)) ^ r i)
    {i : ι} (hi : i ∈ Λ) (e : CodimensionOnePoint Y) (heU : e.1 ∈ U.1) (hsp : e.1 ⤳ y₀)
    (hord_self : Y.ord (Y.germToFunctionField U.1 (x i)) e.1 = 1)
    (hord_ne : ∀ j, j ≠ i → Y.ord (Y.germToFunctionField U.1 (x j)) e.1 = 0) :
    Y.ord (algebraMap (Y.presheaf.stalk e.1) Y.functionField
      ((Y.presheaf.stalkSpecializes hsp).hom b_stalk)) e.1 = (r i : ℤ) := by
  classical
  let ψ := (Y.presheaf.stalkSpecializes hsp).hom
  have hgerm_sp : ∀ s : Γ(Y, U.1), (Y.presheaf.germ U.1 e.1 heU).hom s =
      ψ ((Y.presheaf.germ U.1 y₀ hyU).hom s) := fun s ↦
    (ConcreteCategory.congr_hom (Y.presheaf.germ_stalkSpecializes hyU hsp) s).symm
  have hx_e : ∀ j, algebraMap (Y.presheaf.stalk e.1) Y.functionField
      (ψ ((Y.presheaf.germ U.1 y₀ hyU).hom (x j))) ≠ 0 := fun j h0 ↦
    hx_ne j (Y.germToFunctionField_injective U.1 (by
      rw [← Y.algebraMap_germ_eq_germToFunctionField heU, hgerm_sp, h0,
        map_zero (Y.germToFunctionField U.1).hom]))
  rw [hfac, map_mul, map_prod]; simp_rw [map_pow]
  have hu0 : algebraMap (Y.presheaf.stalk e.1) Y.functionField (ψ (u : _)) ≠ 0 := fun h0 ↦
    (u.isUnit.map ψ.toMonoidHom).ne_zero (IsFractionRing.injective _ Y.functionField
      (h0.trans (map_zero _).symm))
  have hprod0 : algebraMap (Y.presheaf.stalk e.1) Y.functionField
      (∏ j ∈ Λ, ψ ((Y.presheaf.germ U.1 y₀ hyU).hom (x j)) ^ r j) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]; intro j _; rw [map_pow]; exact pow_ne_zero _ (hx_e j)
  have hu_ord : Y.ord (algebraMap (Y.presheaf.stalk e.1) Y.functionField (ψ (u : _))) e.1 = 0 :=
    Scheme.ord_algebraMap_eq_zero_of_isUnit (u.isUnit.map ψ.toMonoidHom)
  change Y.ord (algebraMap (Y.presheaf.stalk e.1) Y.functionField
    (ψ (u : _) * ∏ j ∈ Λ, ψ ((Y.presheaf.germ U.1 y₀ hyU).hom (x j)) ^ r j)) e.1 = (r i : ℤ)
  rw [map_mul, Y.ord_mul hu0 hprod0, hu_ord, zero_add, map_prod]; simp_rw [map_pow]
  rw [Y.ord_prod e.1 Λ (fun j ↦ (algebraMap (Y.presheaf.stalk e.1) Y.functionField
    (ψ ((Y.presheaf.germ U.1 y₀ hyU).hom (x j)))) ^ r j) (fun j _ ↦ pow_ne_zero _ (hx_e j)),
    ← Finset.add_sum_erase Λ (fun j ↦ Y.ord ((algebraMap (Y.presheaf.stalk e.1) Y.functionField
      (ψ ((Y.presheaf.germ U.1 y₀ hyU).hom (x j)))) ^ r j) e.1) hi]
  have h0 : ∑ j ∈ Λ.erase i, Y.ord ((algebraMap (Y.presheaf.stalk e.1) Y.functionField
      (ψ ((Y.presheaf.germ U.1 y₀ hyU).hom (x j)))) ^ r j) e.1 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Y.ord_pow, ← hgerm_sp, Y.algebraMap_germ_eq_germToFunctionField heU,
        hord_ne j (Finset.ne_of_mem_erase hj), mul_zero]
  rw [h0, add_zero, Y.ord_pow, ← hgerm_sp,
    Y.algebraMap_germ_eq_germToFunctionField heU, hord_self, mul_one]

end LocalUFDHelpers

/-! ### 3. Birational Modification, Canonical Divisor, and Discrepancy Helpers -/

section BirationalAndDiscrepancyHelpers

private lemma coheight_apply_of_notMem_exceptionalLocus {Y Z : Scheme.{u}} (f : Y ⟶ Z) {y : Y}
    (hy : y ∉ f.exceptionalLocus) : Order.coheight (f y) = Order.coheight y := by
  let yU : (f ⁻¹ᵁ f.maxIsoOpen).toScheme :=
    ⟨y, not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)⟩
  rw [show f y = f.maxIsoOpen.ι ((f ∣_ f.maxIsoOpen) yU) from by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]; rfl,
    coheight_eq_of_isOpenImmersion f.maxIsoOpen.ι, coheight_eq_of_isOpenImmersion (f ∣_ _),
    ← coheight_eq_of_isOpenImmersion (f ⁻¹ᵁ f.maxIsoOpen).ι (x := yU)]
  rfl

private lemma ord_functionFieldMap_of_notMem_exceptionalLocus {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsBirational f] (g : Z.functionField) {y : Y} (hy : y ∉ f.exceptionalLocus) :
    Y.ord (f.functionFieldMap g) y = Z.ord g (f y) := by
  let W : Z.Opens := f.maxIsoOpen; let W' : Y.Opens := f ⁻¹ᵁ W
  have hfyW : f y ∈ W := not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hy)
  have : Nonempty W := ⟨⟨f y, hfyW⟩⟩; have : Nonempty W' := ⟨⟨y, hfyW⟩⟩
  have : IsDominant W.ι := ⟨W.ι.isOpenEmbedding.isOpen_range.dense ⟨f y, ⟨⟨f y, hfyW⟩, rfl⟩⟩⟩
  have : IsDominant W'.ι := ⟨W'.ι.isOpenEmbedding.isOpen_range.dense ⟨y, ⟨⟨y, hfyW⟩, rfl⟩⟩⟩
  let fW : W'.toScheme ⟶ W.toScheme := f ∣_ W; have := f.isIso_morphismRestrict_maxIsoOpen
  let y' : W'.toScheme := ⟨y, hfyW⟩
  have hsq : fW ≫ W.ι = W'.ι ≫ f := morphismRestrict_ι f W
  have hpt : W.ι (fW y') = f y := by change (fW ≫ W.ι) y' = f y; rw [hsq]; rfl
  have hcongr : ∀ {f₁ f₂ : W'.toScheme ⟶ Z} [IsDominant f₁] [IsDominant f₂],
      f₁ = f₂ → f₁.functionFieldMap g = f₂.functionFieldMap g := by rintro _ _ _ _ rfl; rfl
  have h2 : W'.ι.functionFieldMap (f.functionFieldMap g) =
      fW.functionFieldMap (W.ι.functionFieldMap g) := by
    have ha : (W'.ι ≫ f).functionFieldMap g = W'.ι.functionFieldMap (f.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    have hb : (fW ≫ W.ι).functionFieldMap g = fW.functionFieldMap (W.ι.functionFieldMap g) := by
      rw [Scheme.Hom.functionFieldMap_comp]; rfl
    rw [← ha, ← hb]; exact hcongr hsq.symm
  have hy_eq : W'.ι y' = y := rfl
  rw [← hy_eq, ← Scheme.ord_functionFieldMap W'.ι (f.functionFieldMap g) y', h2,
    Scheme.ord_functionFieldMap fW (W.ι.functionFieldMap g) y',
    Scheme.ord_functionFieldMap W.ι g (fW y'), hpt, hy_eq]

/-- In a commutative square `p ≫ f = q_Z ≫ g_Z` with `q_Z` birational and `w ∉ q_Z.exceptionalLocus`
mapping to `z`, the vanishing order of `g_Z^* s` at `z` equals the vanishing order of
`p^* (f^# s |_ U)` at `w` on any nonempty affine open `U` of `Y`. -/
theorem ord_pullback_eq_W {X Y Z W : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsNoetherian Z]
    [IsIntegral W] [IsNoetherian W]
    (f : Y ⟶ X) (g_Z : Z ⟶ X) (p : W ⟶ Y) (q_Z : W ⟶ Z)
    [IsDominant f] [IsDominant g_Z] [IsDominant p] [IsBirational q_Z]
    (hcomm : p ≫ f = q_Z ≫ g_Z) (z : CodimensionOnePoint Z) (w : CodimensionOnePoint W)
    (hw_notExc : w.1 ∉ q_Z.exceptionalLocus) (hqwz : q_Z w.1 = z.1)
    (U : Y.affineOpens) [Nonempty U.1] (s : Γ(X, ⊤)) :
    Z.ord (g_Z.functionFieldMap (X.germToFunctionField ⊤ s)) z.1 =
      W.ord (p.functionFieldMap (Y.germToFunctionField U.1 ((f.appLE ⊤ U.1 le_top).hom s)))
        w.1 := by
  rw [← hqwz, ← ord_functionFieldMap_of_notMem_exceptionalLocus q_Z _ hw_notExc]
  have hcongr : ∀ {m₁ m₂ : W ⟶ X} [IsDominant m₁] [IsDominant m₂], m₁ = m₂ →
      m₁.functionFieldMap (X.germToFunctionField ⊤ s) =
        m₂.functionFieldMap (X.germToFunctionField ⊤ s) := by rintro _ _ _ _ rfl; rfl
  have hpf : (p ≫ f).functionFieldMap (X.germToFunctionField ⊤ s) =
      p.functionFieldMap (f.functionFieldMap (X.germToFunctionField ⊤ s)) := by
    rw [Scheme.Hom.functionFieldMap_comp]; rfl
  have hqg : (q_Z ≫ g_Z).functionFieldMap (X.germToFunctionField ⊤ s) =
      q_Z.functionFieldMap (g_Z.functionFieldMap (X.germToFunctionField ⊤ s)) := by
    rw [Scheme.Hom.functionFieldMap_comp]; rfl
  rw [← hqg, ← hcongr hcomm, hpf]
  exact congrArg (fun u₀ ↦ W.ord (p.functionFieldMap u₀) w.1)
    (germToFunctionField_appLE_top f U s).symm

/-- Along a modification `f : Y ⟶ Z` onto a normal Noetherian integral scheme `Z`, every
codimension-one point `z ∈ Z^{(1)}` lifts to a codimension-one point `y ∈ Y^{(1)}` outside the
exceptional locus of `f`. -/
theorem exists_codimOne_preimage_notMem_exceptionalLocus {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsModification f] (z : CodimensionOnePoint Z) :
    ∃ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus ∧ f (y : Y) = (z : Z) := by
  have hz : (z : Z) ∈ f.maxIsoOpen := mem_maxIsoOpen_of_coheight_eq_one f z
  let u_y : (f ⁻¹ᵁ f.maxIsoOpen).toScheme := inv (f ∣_ f.maxIsoOpen) ⟨z.1, hz⟩
  have hfy : f u_y.1 = z.1 := by
    have h := congrArg (fun g : (f.maxIsoOpen).toScheme ⟶ Z ↦ g ⟨z.1, hz⟩)
      (by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] :
        inv (f ∣_ f.maxIsoOpen) ≫ (f ∣_ f.maxIsoOpen) ≫ f.maxIsoOpen.ι = f.maxIsoOpen.ι)
    rwa [morphismRestrict_ι] at h
  have hy_notExc : u_y.1 ∉ f.exceptionalLocus := by
    rw [Scheme.Hom.mem_exceptionalLocus_iff, hfy, not_not]; exact hz
  exact ⟨⟨u_y.1, (coheight_apply_of_notMem_exceptionalLocus f hy_notExc).symm.trans
    (hfy.symm ▸ z.2)⟩, hy_notExc, hfy⟩

private lemma notMem_exceptionalLocus_left_of_comp {W' Y Z : Scheme.{u}}
    (p : W' ⟶ Y) (f : Y ⟶ Z) {w' : W'}
    (hw'_pf : w' ∉ (p ≫ f).exceptionalLocus) (hpw'_f : p w' ∉ f.exceptionalLocus) :
    w' ∉ p.exceptionalLocus := by
  let V_Z : Z.Opens := (p ≫ f).maxIsoOpen ⊓ f.maxIsoOpen
  have hmem_VZ : f (p w') ∈ V_Z :=
    ⟨not_not.mp (((p ≫ f).mem_exceptionalLocus_iff).not.mp hw'_pf),
      not_not.mp ((f.mem_exceptionalLocus_iff).not.mp hpw'_f)⟩
  have hiso_pf : IsIso ((p ≫ f) ∣_ V_Z) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_left
  have hiso_f : IsIso (f ∣_ V_Z) := Scheme.Hom.le_maxIsoOpen_iff.mp inf_le_right
  have : IsIso ((p ∣_ (f ⁻¹ᵁ V_Z)) ≫ (f ∣_ V_Z)) := morphismRestrict_comp p f V_Z ▸ hiso_pf
  have hiso_p : IsIso (p ∣_ (f ⁻¹ᵁ V_Z)) :=
    IsIso.of_isIso_comp_right (p ∣_ (f ⁻¹ᵁ V_Z)) (f ∣_ V_Z)
  rw [p.mem_exceptionalLocus_iff, not_not]; exact p.le_maxIsoOpen_iff.mpr hiso_p hmem_VZ

/-- Compatibility of canonical Weil divisors composes along `q ≫ g` whenever `g : W ⟶ Z` is a
modification. -/
theorem isCompatibleCanonicalDivisor_comp {k : Type u} [Field k]
    {W' W Z : Scheme.{u}} [Scheme.Over W' (Spec (.of k))] [Scheme.Over W (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))]
    [IsIntegral W'] [IsNormalScheme W'] [IsNoetherian W'] [LocallyOfFiniteType (W' ↘ Spec (.of k))]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
    {q : W' ⟶ W} {g : W ⟶ Z} [IsModification g]
    {K_Z : SchemeWeilDivisor Z} {K_W : SchemeWeilDivisor W} {K_W' : SchemeWeilDivisor W'}
    (hg : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k g K_Z K_W)
    (hq : SchemeWeilDivisor.IsCompatibleCanonicalDivisor k q K_W K_W') :
    SchemeWeilDivisor.IsCompatibleCanonicalDivisor k (q ≫ g) K_Z K_W' := by
  refine ⟨hg.1, hq.2.1, fun w' hw' ↦ ?_⟩
  let z : CodimensionOnePoint Z :=
    ⟨(q ≫ g) w'.1, (coheight_apply_of_notMem_exceptionalLocus (q ≫ g) hw').trans w'.2⟩
  have hqw'_notExc : q w'.1 ∉ g.exceptionalLocus := by
    rw [g.mem_exceptionalLocus_iff, not_not]; exact mem_maxIsoOpen_of_coheight_eq_one g z
  obtain ⟨w, hqw, hKW'⟩ := hq.2.2 w' (notMem_exceptionalLocus_left_of_comp q g hw' hqw'_notExc)
  obtain ⟨z₀, hgz₀, hKW⟩ := hg.2.2 w (hqw ▸ hqw'_notExc)
  exact ⟨z, rfl, hKW'.trans (hKW.trans (congrArg K_Z
    (Subtype.ext (hgz₀.symm.trans (by change g (w : W) = g (q w'.1); rw [hqw])))))⟩

/-- Replacing row `k₀` of the identity matrix by a row vector `v` yields determinant `v k₀`. -/
theorem det_updateRow_one {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (k₀ : n) (v : n → R) : (Matrix.updateRow (1 : Matrix n n R) k₀ v).det = v k₀ := by
  have hv : v = ∑ k : n, v k • (1 : Matrix n n R) k := by ext j; simp [Matrix.one_apply, eq_comm]
  have h1 := congrArg (fun u : n → R ↦ (Matrix.updateRow (1 : Matrix n n R) k₀ u).det) hv
  rw [Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one] at h1; exact h1

private lemma pullback_cartier_apply_of_notMem_exc {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsNoetherian Y] [IsIntegral Z] [IsNoetherian Z]
    (f : Y ⟶ Z) [IsBirational f] (C : Scheme.CartierDivisor Z) {y : CodimensionOnePoint Y}
    (hy : (y : Y) ∉ f.exceptionalLocus) {z : CodimensionOnePoint Z} (hfy : f (y : Y) = (z : Z)) :
    WeilDivisor.coeff (Scheme.CartierDivisor.pullback f C).toWeilDivisor y =
      WeilDivisor.coeff C.toWeilDivisor z := by
  obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (z : Z)
  obtain ⟨V, hzV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
  have : Nonempty V := ⟨⟨(z : Z), hzV⟩⟩
  have hyV : (y : Y) ∈ f ⁻¹ᵁ V := by change f (y : Y) ∈ V; rw [hfy]; exact hzV
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨(y : Y), hyV⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyV _
    (Scheme.CartierDivisor.pullback_restrict_rationalUnitClass f hV),
    Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z hzV _ hV]
  simp only [Units.coe_map]
  exact (ord_functionFieldMap_of_notMem_exceptionalLocus f (g : Z.functionField) hy).trans
    (hfy ▸ rfl)

/-- For a commutative square `p ≫ f = q ≫ g_Z` of `K`-modifications with `X` and `Y` smooth over a
characteristic-zero field `K`, there exists an effective relative canonical Cartier divisor
`C_rel = K_Y - f^* K_X` on `Y` supported in `f.exceptionalLocus` satisfying
`1 + coeff(C_rel, e) = a(e; X, 0)` for every `e ∈ Y^{(1)}` and
`a(z; X, 0) = a(w; Y, 0) + coeff(p^* C_rel, w)` whenever `w ∉ q.exceptionalLocus` and `q w = z`. -/
theorem exists_relCanonicalCartier_and_discrepancy_eq {K : Type u} [Field K] [CharZero K]
    {X Y Z W : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [Scheme.IsSmoothVarietyOver K (X := X)]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z]
    [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    [Scheme.Over W (Spec (.of K))] [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    [LocallyOfFiniteType (W ↘ Spec (.of K))]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    (g_Z : Z ⟶ X) [IsModification g_Z]
    (p : W ⟶ Y) [IsModification p]
    (q : W ⟶ Z) [IsModification q]
    (hcomm : p ≫ f = q ≫ g_Z)
    {K_X : SchemeWeilDivisor X}
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    {K_Y : SchemeWeilDivisor Y}
    (hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0))
    {K_Z : SchemeWeilDivisor Z} {K_W : SchemeWeilDivisor W}
    (hcomp_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    (_hcomp_p : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K p K_Y K_W)
    (hcomp_q : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K q K_Z K_W)
    (z : CodimensionOnePoint Z) (w : CodimensionOnePoint W)
    (hw_notExc : w.1 ∉ q.exceptionalLocus) (hqwz : q w.1 = z.1) :
    ∃ C_rel : Scheme.CartierDivisor Y, C_rel.IsEffective ∧
      (∀ e : CodimensionOnePoint Y, e.1 ∉ f.exceptionalLocus →
        WeilDivisor.coeff C_rel.toWeilDivisor e = 0) ∧
      (∀ e : CodimensionOnePoint Y,
        1 + (WeilDivisor.coeff C_rel.toWeilDivisor e : ℝ) =
          SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y e) ∧
      SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z =
        SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w +
          ((WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_rel).toWeilDivisor w : ℤ) :
            ℝ) := by
  let hlp_X := PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
    K (X := X) hcomp_f.1
  let hlp_Y := PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
    K (X := Y) hcomp_f.2.1
  let C_X := hlp_X.cartierDivisorOfIsNormalScheme; let C_Y := hlp_Y.cartierDivisorOfIsNormalScheme
  have hCX : C_X.toWeilDivisor = K_X :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_X
  have hCY : C_Y.toWeilDivisor = K_Y :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_Y
  let C_rel := C_Y - Scheme.CartierDivisor.pullback f C_X
  have hCrel_weil : C_rel.toWeilDivisor =
      K_Y - (Scheme.CartierDivisor.pullback f C_X).toWeilDivisor := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
      Scheme.CartierDivisor.toWeilDivisorHom_apply,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, hCY]
  have hpb_f : SchemeRealWeilDivisor.pullbackRCartier f
      (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X =
      WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback f C_X).toWeilDivisor := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f hRC_X (C := (1 : ℝ) ⊗ₜ[ℤ] C_X)
      (by simp [hCX]), Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
  have hdisc_rel : ∀ e : CodimensionOnePoint Y,
      1 + (WeilDivisor.coeff C_rel.toWeilDivisor e : ℝ) =
        SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y e := fun e ↦ by
    rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpb_f, hCrel_weil]
    simp only [WeilDivisor.toRealWeilDivisor_apply, WeilDivisor.coeff_sub, Int.cast_sub]; rfl
  have hCrel_eff : C_rel.IsEffective := by
    rw [Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_of_isNormalScheme]; intro e
    have h1 := one_le_logDiscrepancy_of_smooth f hcomp_f hRC_X e; rw [← hdisc_rel e] at h1
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (WeilDivisor.coeff C_rel.toWeilDivisor e : ℝ))
  have hCrel_exc : ∀ e : CodimensionOnePoint Y, e.1 ∉ f.exceptionalLocus →
      WeilDivisor.coeff C_rel.toWeilDivisor e = 0 := fun e he ↦ by
    obtain ⟨x, hfx, hKx⟩ := hcomp_f.2.2 e he
    rw [hCrel_weil, WeilDivisor.coeff_sub, pullback_cartier_apply_of_notMem_exc f C_X he hfx, hCX]
    change K_Y e - K_X x = 0; rw [hKx, sub_self]
  refine ⟨C_rel, hCrel_eff, hCrel_exc, hdisc_rel, ?_⟩
  have hKW_eq : K_W w = K_Z z := by
    obtain ⟨z', hqz', hKW⟩ := hcomp_q.2.2 w hw_notExc; rw [hKW, Subtype.ext (hqz'.symm.trans hqwz)]
  have hpb_comp_eq : SchemeRealWeilDivisor.pullbackRCartier (q ≫ g_Z)
      (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X w =
      SchemeRealWeilDivisor.pullbackRCartier g_Z (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X z :=
    by rw [SchemeRealWeilDivisor.pullbackRCartier_comp q g_Z _ hRC_X]
       exact pullbackRCartier_apply_of_notMem_exceptionalLocus q _ hw_notExc hqwz
  have hpb_pf_eq : SchemeRealWeilDivisor.pullbackRCartier (p ≫ f)
      (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X = WeilDivisor.toRealWeilDivisor
      (Scheme.CartierDivisor.pullback p (Scheme.CartierDivisor.pullback f C_X)).toWeilDivisor := by
    rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq (p ≫ f) hRC_X (C := (1 : ℝ) ⊗ₜ[ℤ] C_X)
      (by simp [hCX]), Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul,
      Scheme.CartierDivisor.pullback_comp, AddMonoidHom.comp_apply]
  have hpb_p_Y : SchemeRealWeilDivisor.pullbackRCartier p (WeilDivisor.toRealWeilDivisor K_Y + 0)
      hRC_Y = WeilDivisor.toRealWeilDivisor (Scheme.CartierDivisor.pullback p C_Y).toWeilDivisor :=
    by rw [SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq p hRC_Y (C := (1 : ℝ) ⊗ₜ[ℤ] C_Y)
        (by simp [hCY]), Scheme.RealCartierDivisor.pullback_tmul,
        Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul]
  have hpb_p_rel : WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_rel).toWeilDivisor w =
      WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_Y).toWeilDivisor w -
      WeilDivisor.coeff (Scheme.CartierDivisor.pullback p
        (Scheme.CartierDivisor.pullback f C_X)).toWeilDivisor w := by
    dsimp only [C_rel]; rw [map_sub, ← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_sub,
      Scheme.CartierDivisor.toWeilDivisorHom_apply,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, WeilDivisor.coeff_sub]
  have hcomm_pb : SchemeRealWeilDivisor.pullbackRCartier (p ≫ f)
      (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X w =
      SchemeRealWeilDivisor.pullbackRCartier (q ≫ g_Z)
        (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X w := by
    have hcongr : ∀ {m₁ m₂ : W ⟶ X} [IsDominant m₁] [IsDominant m₂], m₁ = m₂ →
        SchemeRealWeilDivisor.pullbackRCartier m₁ (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X w =
        SchemeRealWeilDivisor.pullbackRCartier m₂ (WeilDivisor.toRealWeilDivisor K_X + 0) hRC_X w :=
      by rintro _ _ _ _ rfl; rfl
    exact hcongr hcomm
  rw [SchemeWeilDivisor.logDiscrepancy_def, SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub,
    Finsupp.coe_sub, Pi.sub_apply, Pi.sub_apply, ← hpb_comp_eq, ← hcomm_pb, hpb_pf_eq, hpb_p_Y,
    hpb_p_rel]
  simp only [WeilDivisor.toRealWeilDivisor_apply, hKW_eq, Int.cast_sub]
  change 1 + ((K_Z z : ℝ) -
      (WeilDivisor.coeff (Scheme.CartierDivisor.pullback p
        (Scheme.CartierDivisor.pullback f C_X)).toWeilDivisor w : ℝ)) =
    1 + ((K_Z z : ℝ) -
      (WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_Y).toWeilDivisor w : ℝ)) +
    ((WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_Y).toWeilDivisor w : ℝ) -
      (WeilDivisor.coeff (Scheme.CartierDivisor.pullback p
        (Scheme.CartierDivisor.pullback f C_X)).toWeilDivisor w : ℝ))
  ring

end BirationalAndDiscrepancyHelpers

end

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
