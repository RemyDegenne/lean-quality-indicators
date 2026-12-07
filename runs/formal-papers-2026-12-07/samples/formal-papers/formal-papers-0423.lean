public section

namespace Papers.arxiv_2412_20599

attribute [local instance] LieRing.ofAssociativeRing

section Ring

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

theorem innerAd_def (Z : ZinbielAlgebra R A) :
    innerAd Z = rightMulLinear Z - leftMulLinear Z := by rfl

end Ring
end Papers.arxiv_2412_20599
end
