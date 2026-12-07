@[expose] public section

namespace Order

section PartialOrder

variable {P : Type*} [PartialOrder P]

lemma isNormalCut_iff_isClosed {S : Set P} : IsNormalCut S ↔ (dmClosure P).IsClosed S :=
  (dmClosure P).isClosed_iff.symm

end PartialOrder
end Order
end
