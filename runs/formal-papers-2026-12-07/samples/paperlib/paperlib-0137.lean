@[expose] public section

open Filter Multiplicative Set Topology

open scoped NNReal

namespace TauCeti.Toric

section ComplexComparison

theorem surjective_affineComplexLogMap {S : Type*} [AddCommMonoid S] :
    Function.Surjective (affineComplexLogMap (S := S)) :=
  fun x ↦ ⟨affineComplexLogSection x, affineComplexLogMap_section x⟩

end ComplexComparison
end TauCeti.Toric
end
