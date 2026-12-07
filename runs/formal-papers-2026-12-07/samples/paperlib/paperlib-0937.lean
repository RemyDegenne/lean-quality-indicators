public section

open scoped Polynomial LaurentPolynomial

namespace PaperLib

namespace GradedAlgebra

section AlgebraDefs

variable {G R A : Type*} [Add G] [CommSemiring R] [Semiring A] [Algebra R A]

@[grind =] theorem isStronglyGraded_iff {𝒜 : G → Submodule R A} :
    IsStronglyGraded 𝒜 ↔ ∀ g h : G, 𝒜 g * 𝒜 h = 𝒜 (g + h) := Iff.rfl

end AlgebraDefs
end GradedAlgebra
end PaperLib
end
