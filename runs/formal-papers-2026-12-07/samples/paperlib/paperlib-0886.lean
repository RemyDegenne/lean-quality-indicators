@[expose] public section

namespace InverseSemigroup

namespace WeakPartialAction

section PointwiseAndRelationalAPI

open Set

variable {S X : Type*} [InverseSemigroup S] [TopologicalSpace X] (θ : WeakPartialAction S X)

theorem rel_of_mem_idempotents {e : S} (he : e ∈ idempotents S) :
    θ.rel e = PaperLib.SetRel.partialId (θ.dom e) :=
  congrArg PaperLib.OpenPartialHomeo.graph (θ.oph_idempotent he)

end PointwiseAndRelationalAPI
end WeakPartialAction
end InverseSemigroup
end
