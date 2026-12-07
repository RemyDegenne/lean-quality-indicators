public section

open Finset Function Sum

namespace PaperLib

namespace AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex

section JoinRealizationContractible

open scoped Topology

open Filter

variable {α β : Type*}

theorem contractibleSpace_realization_join_right [Finite α] [Finite β]
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    [ContractibleSpace (Realization L)] : ContractibleSpace (Realization (K.join L)) := by
  have : ContractibleSpace (Realization (L.join K)) := contractibleSpace_realization_join_left L K
  exact (joinSwapRealizationHomeomorph K L).contractibleSpace

end JoinRealizationContractible
end AbstractSimplicialComplex
end PaperLib
end
