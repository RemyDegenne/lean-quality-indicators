public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti

open _root_.RepresentationTheory.Quiver

open PaperLib.CategoryTheory.ObjectProperty
  (addClosure le_addClosure addClosure_iff biproduct_mem_addClosure)

open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)

open scoped BigOperators ZeroObject ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

local instance instFinDimFullSubObjEuclClosure {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

local instance instClosedUnderFiniteProductsFinDimEuclClosure (k Λ : Type u) [Field k] [Ring Λ]
    [Algebra k Λ] : (ModuleCat.finDimProp k Λ).IsClosedUnderFiniteProducts := .mk'

local instance instIsKrullSchmidtFinDimPropEuclClosure {k Λ : Type u} [Field k] [Ring Λ]
    [Algebra k Λ] : TauCeti.IsKrullSchmidt (ModuleCat.finDimProp k Λ).FullSubcategory := by
  refine (ModuleCat.finDimProp k Λ).isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct
    fun X hX ↦ ?_
  have : FiniteDimensional k X := (ModuleCat.finDimProp_iff k Λ X).mp hX
  have : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  obtain ⟨n, P, hP, ⟨e⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct X
  refine ⟨n, P, fun i ↦ (TauCeti.indecomposable_iff_isLocalRing_end (P i) ?_).mp (hP i), ⟨e⟩⟩
  have : FiniteDimensional k (P i) := (ModuleCat.finDimProp_iff k Λ (P i)).mp
    ((ModuleCat.finDimProp k Λ).prop_of_retract
      ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩ hX)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩

section DefectClassification

theorem isPreprojectiveIndec_iff_defect_neg {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (M : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    isPreprojectiveIndec k (pathAlgebra k Q) M ↔
      Indecomposable M ∧ euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) < 0 := by
  classical
  rw [isPreprojectiveIndec_iff]
  refine ⟨fun ⟨hi, hex⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hneg⟩ ↦ ⟨hi, ?_⟩⟩
  · let t := Nat.find hex
    have ht : Projective ((arTransObj k)^[t] M.obj) := Nat.find_spec hex
    have hstep : ∀ s ≤ t, Indecomposable ((arTransObj k)^[s] M.obj) ∧
        euclideanDefect Q (intDimVector.{u, v, w} k Q ((arTransObj k)^[s] M.obj)) =
          euclideanDefect Q (intDimVector.{u, v, w} k Q M.obj) := fun s hs ↦ by
      induction s with
      | zero => exact ⟨(finMod_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih (Nat.le_of_succ_le hs)
        have : FiniteDimensional k ((arTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arTransObj k s M.obj
        have hnP : ¬ Projective ((arTransObj k)^[s] M.obj) :=
          Nat.find_min hex (Nat.lt_of_succ_le hs)
        rw [iterate_succ_apply']
        exact ⟨(indecomposable_arTransObj_iff k _ his).mpr hnP, by
          rw [intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} _ his hnP,
            euclideanDefect_coxeterTransform, hds]⟩
    obtain ⟨hit, hdt⟩ := hstep t (le_refl t)
    have : FiniteDimensional k ((arTransObj k)^[t] M.obj) :=
      finiteDimensional_iterate_arTransObj k t M.obj
    rw [← hdt]
    exact euclideanDefect_neg_of_indecomposable_projective.{u, v, w} _ hit
  · by_contra hno
    push Not at hno
    have hstep : ∀ s : ℕ, Indecomposable ((arTransObj k)^[s] M.obj) ∧
        intDimVector.{u, v, w} k Q ((arTransObj k)^[s] M.obj) =
          (coxeterTransform Q)^[s] (intDimVector.{u, v, w} k Q M.obj) := fun s ↦ by
      induction s with
      | zero => exact ⟨(finMod_indec_iff M).mp hi, rfl⟩
      | succ s ih =>
        obtain ⟨his, hds⟩ := ih
        have : FiniteDimensional k ((arTransObj k)^[s] M.obj) :=
          finiteDimensional_iterate_arTransObj k s M.obj
        rw [iterate_succ_apply', iterate_succ_apply']
        exact ⟨(indecomposable_arTransObj_iff k _ his).mpr (hno s), by
          rw [intDimVector_arTransObj_eq_coxeterTransform.{u, v, w} _ his (hno s), hds]⟩
    obtain ⟨m, c, _, hc, hm⟩ := coxeterTransform_pow_eq_add_smul_radical Q
    let i₀ := euclideanBaseVertex Q
    let d := intDimVector.{u, v, w} k Q M.obj
    let r := (d i₀).toNat + 1
    have hnonneg := intDimVector_nonneg.{u, v, w} ((arTransObj k)^[r * m] M.obj) i₀
    rw [(hstep (r * m)).2, coxeterTransform_mul_pow_eq_add hm] at hnonneg
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, i₀] at hnonneg
    rw [euclideanRadical_baseVertex, mul_one] at hnonneg
    change 0 ≤ d i₀ + (r : ℤ) * (c * euclideanDefect Q d) at hnonneg
    have h0 : 0 ≤ d i₀ := intDimVector_nonneg.{u, v, w} M.obj i₀
    have hlt : d i₀ < (r : ℤ) := by dsimp only [r]; omega
    have hcd : c * euclideanDefect Q d ≤ -1 := by nlinarith
    have hle : (r : ℤ) * (c * euclideanDefect Q d) ≤ -(r : ℤ) := by nlinarith
    linarith

end DefectClassification
end PaperLib.RepresentationTheory.Quiver
end
