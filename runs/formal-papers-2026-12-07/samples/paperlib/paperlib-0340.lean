public section

open Set

namespace MvPolynomial

section NonsingularDefs

variable {K σ : Type*} [Field K]

theorem IsNonsingular.isNonsingularOpen {U X : Set (σ → K)} (hX : IsNonsingular K X)
    (hU : IsZariskiOpenIn U X) : IsNonsingularOpen K U X := ⟨hU, fun x _ ↦ hX x⟩

end NonsingularDefs
end MvPolynomial
end
