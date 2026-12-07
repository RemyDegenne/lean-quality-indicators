public section

namespace PaperLib.LieAlgebra.IndefiniteSymplectic

open Matrix LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

section RootSpaces

@[simp, grind =]
theorem sumNegRoot_apply (p q : ℕ) (i j : Fin p ⊕ Fin q) (H : diagonalCartan p q) :
    sumNegRoot p q i j H = -(coordFunctional p q i H + coordFunctional p q j H) := by
  rfl

end RootSpaces
end PaperLib.LieAlgebra.IndefiniteSymplectic
end
