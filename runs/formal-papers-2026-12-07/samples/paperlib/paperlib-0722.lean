@[expose] public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

section UniversalPropertyAndNormalUniqueness

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
  [QuasiCompact f] [QuasiSeparated f]

theorem isIso_separableNormalizationDesc [IsIntegral Z] [IsNormalScheme Z]
    (p : X ⟶ Z) (q : Z ⟶ Y) [IsDominant p] [UniversallyInjective p] [IsIntegralHom q]
    [IsDominant q] (hpq : f = p ≫ q) (hq : q.IsSeparableMorphism) :
    IsIso (f.separableNormalizationDesc p q hpq hq) := by
  let d := f.separableNormalizationDesc p q hpq hq
  let 𝒰Z := Z.openCoverOfIsOpenCover (fun U : Y.affineOpens ↦ q ⁻¹ᵁ U.1)
    (TopologicalSpace.IsOpenCover.comap (iSup_affineOpens_eq_top Y) q.base.hom)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰Z).mpr fun U ↦ ?_
  let U₀ : Y.affineOpens := U
  let U' : Y.AffineZariskiSite := ⟨U₀.1, U₀.2⟩
  change MorphismProperty.isomorphisms Scheme (pullback.snd d (q ⁻¹ᵁ U₀.1).ι)
  have hZ_aff : IsAffineOpen (q ⁻¹ᵁ U₀.1) := U₀.2.preimage q
  have : IsOpenImmersion hZ_aff.fromSpec := hZ_aff.isOpenImmersion_fromSpec
  have hrange : Set.range (pullback.fst d (q ⁻¹ᵁ U₀.1).ι) =
      Set.range (f.separableNormalizationChart U') := by
    rw [Pullback.range_fst, Opens.range_ι, ← Scheme.Hom.coe_preimage,
      ← Scheme.Hom.comp_preimage,
      f.separableNormalizationDesc_fromSeparableNormalization p q hpq hq,
      f.fromSeparableNormalization_preimage U', Hom.coe_opensRange]
  let e := IsOpenImmersion.isoOfRangeEq (pullback.fst d (q ⁻¹ᵁ U₀.1).ι)
    (f.separableNormalizationChart U') hrange
  rw [← MorphismProperty.cancel_left_of_respectsIso (.isomorphisms _) e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso (.isomorphisms _) _ hZ_aff.isoSpec.hom]
  let ψ : Γ(Z, q ⁻¹ᵁ U'.toOpens) →+* sepSubring f U'.toOpens :=
    (p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])).hom.codRestrict
      (sepSubring f U'.toOpens) (f.appLE_mem_separableNormalizationSubalgebra p q hpq hq U'.2)
  have hmap_eq : (e.inv ≫ pullback.snd d (q ⁻¹ᵁ U₀.1).ι) ≫ hZ_aff.isoSpec.hom =
      Spec.map (CommRingCat.ofHom ψ) := by
    rw [← cancel_mono hZ_aff.fromSpec, Category.assoc, Category.assoc, hZ_aff.isoSpec_hom_fromSpec,
      ← pullback.condition, ← Category.assoc,
      show e.inv ≫ pullback.fst d (q ⁻¹ᵁ U₀.1).ι = f.separableNormalizationChart U' from
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _]
    exact f.ι_separableNormalizationDesc p q hpq hq U'
  rw [hmap_eq]
  change IsIso (Spec.map (CommRingCat.ofHom ψ))
  suffices hbij : Function.Bijective ψ by
    have : IsIso (CommRingCat.ofHom ψ) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    infer_instance
  by_cases hUn : Nonempty U'.toOpens
  · let A := Γ(Y, U'.toOpens); let C := Γ(Z, q ⁻¹ᵁ U'.toOpens); let B := Γ(X, f ⁻¹ᵁ U'.toOpens)
    let K := Y.functionField; let M := Z.functionField; let L := X.functionField
    let _ : Algebra A C := q.appAlgebra U'.toOpens
    let _ : Algebra C B :=
      (p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) (by simp [hpq])).hom.toAlgebra
    let _ : Algebra A B := f.appAlgebra U'.toOpens
    have : IsScalarTower A C B := .of_algebraMap_eq fun a ↦ by
      change f.app U'.toOpens a =
        (q.app U'.toOpens ≫ p.appLE (q ⁻¹ᵁ U'.toOpens) (f ⁻¹ᵁ U'.toOpens) _) a
      rw [q.app_eq_appLE, Hom.appLE_comp_appLE, f.app_eq_appLE]; simp_rw [hpq]
    have : Algebra.IsIntegral A C := algebraMap_isIntegral_iff.mp (q.isIntegral_app U'.toOpens U'.2)
    let _ : Algebra K M := q.functionFieldAlgebra
    let _ : Algebra M L := p.functionFieldAlgebra
    let _ : Algebra K L := f.functionFieldAlgebra
    let _ : Algebra A L := f.sectionFunctionFieldAlgebra U'.toOpens
    let _ : Algebra C L := p.sectionFunctionFieldAlgebra (q ⁻¹ᵁ U'.toOpens)
    have : IsScalarTower K M L := .of_algebraMap_eq fun y ↦ by
      change f.functionFieldMap y = p.functionFieldMap (q.functionFieldMap y)
      rw [functionFieldMap_congr hpq, functionFieldMap_comp]; rfl
    have := p.isScalarTower_section_functionField (q ⁻¹ᵁ U'.toOpens)
    have : IsScalarTower C B L := .of_algebraMap_eq fun c ↦
      (congr($(p.germToFunctionField_functionFieldMap (q ⁻¹ᵁ U'.toOpens)) c)).trans
        (X.presheaf.germ_res_apply (homOfLE (by simp [hpq])) (genericPoint X) _
          (p.app (q ⁻¹ᵁ U'.toOpens) c)).symm
    have := f.isScalarTower_section_functionField U'.toOpens
    have := f.isScalarTower_section_preimage_functionField U'.toOpens
    have : IsDomain C := IsIntegral.component_integral (q ⁻¹ᵁ U'.toOpens)
    have := functionField_isFractionRing_of_isAffineOpen Z (q ⁻¹ᵁ U'.toOpens) hZ_aff
    have : IsIntegrallyClosed C := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hZ_aff
    have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr
      (X.germToFunctionField_injective (f ⁻¹ᵁ U'.toOpens))
    have : Algebra.IsSeparable K M := hq
    have : IsPurelyInseparable M L := p.isPurelyInseparable_functionField_of_universallyInjective
    let eSub := (sepSubringEquiv f U'.toOpens).symm
    have hψ_eq : ψ = eSub.toRingHom.comp (separableInterRestrict A K L C M B).toRingHom := rfl
    rw [hψ_eq]
    exact eSub.bijective.comp (bijective_separableInterRestrict_of_isIntegrallyClosed A K L C M B)
  · have : Subsingleton Γ(Y, U'.toOpens) :=
      CommRingCat.subsingleton_of_isTerminal
        (Y.sheaf.isTerminalOfEqEmpty (eq_bot_iff.mpr fun x hx ↦ hUn ⟨⟨x, hx⟩⟩))
    have : Subsingleton Γ(Z, q ⁻¹ᵁ U'.toOpens) := (q.app U'.toOpens).hom.codomain_trivial
    have := f.subsingleton_separableNormalizationSubalgebra_of_not_nonempty hUn
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end UniversalPropertyAndNormalUniqueness
end AlgebraicGeometry.Scheme.Hom
end
