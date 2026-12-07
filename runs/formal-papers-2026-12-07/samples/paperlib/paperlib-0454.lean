public section

noncomputable section

open Complex

open scoped ENNReal NNReal InnerProductSpace ComplexStarModule lp

namespace TauCeti

section SpectralTriples

variable (A : Type*) [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A H}

namespace EvenSpectralTriple

variable (E : EvenSpectralTriple A H)

@[simp] theorem star_grading : star E.grading = E.grading := E.isSelfAdjoint_grading.star_eq

end EvenSpectralTriple
end SpectralTriples
end TauCeti
end
end
