@[expose] public section

namespace TauCeti

open Bornology Filter Metric Set Topology

open scoped LinearAlgebra.Projectivization Pointwise

section LineFreeAndFullCones

variable {V : Type*} [AddCommGroup V]

lemma neg_subset_fullCone (C : Set V) : -C ⊆ fullCone C := subset_union_right

end LineFreeAndFullCones
end TauCeti
end
