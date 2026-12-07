public section

open CategoryTheory Category

namespace PaperLib

namespace CategoryTheory

universe w v v₁ v₂ u u₁ u₂

section CatMoritaWitnesses

theorem not_isEquivalence_finTwoToFinThreeFunctor : ¬ finTwoToFinThreeFunctor.IsEquivalence := by
  rw [Adjunction.isEquivalence_left_iff_reflectsIsomorphisms_right_of_iso
    finTwoToFinThreeAdj finTwoToFinThreeCompIsoId]
  exact not_reflectsIsomorphisms_finThreeToFinTwoFunctor

end CatMoritaWitnesses
end CategoryTheory
end PaperLib
end
