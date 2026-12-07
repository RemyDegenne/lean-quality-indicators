@[expose] public section

open Finset Function

namespace SimpleGraph

section IsomorphismsAndAutomorphisms

@[simp] theorem foldedHypercubeCoordPermIso_symm_apply (d : ℕ) (σ : Equiv.Perm (Fin d))
    (x : Fin d → Bool) :
    (foldedHypercubeCoordPermIso d σ).symm x = fun i ↦ x (σ i) := rfl

end IsomorphismsAndAutomorphisms
end SimpleGraph
end
