public section

open scoped BigOperators Finset

namespace PaperLib.AlgebraicTopology

open MvPolynomial TauCeti

open Nat.Partition (distincts)

open YoungDiagram (ofPartition)

section GeneratorsAndIdeal

variable (R : Type*) [CommRing R]

theorem lagrangianRel_mem_lagrangianIdeal (n : ℕ) (i : Fin n) :
    lagrangianRel R n i ∈ lagrangianIdeal R n := Ideal.subset_span ⟨i, rfl⟩

end GeneratorsAndIdeal
end PaperLib.AlgebraicTopology
end
