public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TopologicalSpace

open MonoidalCategory MonoidalClosed

open AlgebraicGeometry TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry

open scoped AlgebraicGeometry.SerreDualityProof ZeroObject

universe u

namespace AlgebraicGeometry.SerreDualityProof

section AbstractSchemeHelpers

variable {k : Type u} [Field k]

scoped instance instFunctorLinearIhom {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : X.Modules) : (ihom L).Linear k where
  map_smul f c := by
    let r := Scheme.Modules.baseRingToGlobalSections k X c
    change (ihom L).map (Scheme.Modules.globalSectionsSmul _ r ≫ f) =
      Scheme.Modules.globalSectionsSmul _ r ≫ (ihom L).map f
    rw [CategoryTheory.Functor.map_comp, Scheme.Modules.ihom_map_globalSectionsSmul]

scoped instance instFunctorLinearTensorLeft {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : X.Modules) : (MonoidalCategory.tensorLeft L).Linear k where
  map_smul {A B} f c := by
    let adj := ihom.adjunction L
    apply (adj.homEquiv A (L ⊗ B)).injective
    have hmap (h : A ⟶ B) :
        adj.homEquiv A (L ⊗ B) ((MonoidalCategory.tensorLeft L).map h) =
          h ≫ adj.unit.app B := by
      have := adj.homEquiv_naturality_left h (𝟙 (L ⊗ B))
      simpa [adj.homEquiv_unit] using this
    rw [hmap (c • f), ihomAdjunction_homEquiv_smul, hmap f, Linear.smul_comp]

scoped instance instFunctorLinearTensorRight {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : X.Modules) : (MonoidalCategory.tensorRight L).Linear k where
  map_smul {A B} f c := by
    have hbraid (h : A ⟶ B) :
        (MonoidalCategory.tensorRight L).map h =
          (β_ A L).hom ≫ (MonoidalCategory.tensorLeft L).map h ≫ (β_ B L).inv := by
      change h ▷ L = (β_ A L).hom ≫ (L ◁ h) ≫ (β_ B L).inv
      rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hbraid (c • f), hbraid f, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

lemma exact_dualMap_of_exact {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] V₃} (hfg : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  intro φ
  constructor
  · intro hφ
    have hle : LinearMap.ker g ≤ LinearMap.ker φ := by
      intro x hx
      obtain ⟨y, rfl⟩ := (hfg x).mp hx
      exact LinearMap.congr_fun hφ y
    let φq : (V₂ ⧸ LinearMap.ker g) →ₗ[k] k := Submodule.liftQ (LinearMap.ker g) φ hle
    let φr : LinearMap.range g →ₗ[k] k := φq.comp g.quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range g)
    let p : V₃ →ₗ[k] LinearMap.range g :=
      Submodule.projectionOnto (LinearMap.range g) W hW
    refine ⟨φr.comp p, LinearMap.ext fun x ↦ ?_⟩
    change φr (p (g x)) = φ x
    have hpg : p (g x) = g.rangeRestrict x :=
      Submodule.projectionOnto_apply_left hW ⟨g x, ⟨x, rfl⟩⟩
    rw [hpg]
    change φq (g.quotKerEquivRange.symm (g.rangeRestrict x)) = φ x
    have hq : g.quotKerEquivRange.symm (g.rangeRestrict x) = Submodule.Quotient.mk x := by
      apply g.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  · rintro ⟨ψ, rfl⟩
    ext y
    change ψ (g (f y)) = 0
    rw [(hfg (f y)).mpr ⟨y, rfl⟩, map_zero]

end AbstractSchemeHelpers
end AlgebraicGeometry.SerreDualityProof
end
end
