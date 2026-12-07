public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Abelian
  CategoryTheory.Pretriangulated ZeroObject Opposite

universe w v v' u u'

namespace PaperLib.CategoryTheory.ObjectProperty

open PaperLib.CategoryTheory

section EquivalenceInvariance

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

theorem isCover_map_iff_of_equivalence (F : C ⥤ D) [F.IsEquivalence]
    {P : ObjectProperty C} {Q : ObjectProperty D} [Q.IsClosedUnderIsomorphisms]
    (hPQ : ∀ U, P U ↔ Q (F.obj U)) {A X : C} (f : A ⟶ X) :
    IsCover Q (F.map f) ↔ IsCover P f :=
  isCover_map_iff_of_equivalence_of_surj F hPQ (fun B hB ↦
    ⟨F.objPreimage B, (hPQ _).mpr (Q.prop_of_iso (F.objObjPreimageIso B).symm hB),
      ⟨F.objObjPreimageIso B⟩⟩) f

end EquivalenceInvariance
end PaperLib.CategoryTheory.ObjectProperty
end
