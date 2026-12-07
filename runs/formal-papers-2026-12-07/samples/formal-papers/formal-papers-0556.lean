public section

namespace Papers.arxiv_2106_00336

section Cohomology

section AlgBase

variable (K A V : Type*) [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [AddCommGroup V] [Module K V]

theorem cohomMk_surjective : Function.Surjective (cohomMk K A V) :=
  (SecondCohomology.toQuotient K A V).symm.surjective.comp (Submodule.mkQ_surjective _)

end AlgBase
end Cohomology
end Papers.arxiv_2106_00336
end
