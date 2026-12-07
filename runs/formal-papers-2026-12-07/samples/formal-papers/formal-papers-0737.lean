namespace Papers.arxiv_2209_10313

namespace Classifier

public section

universe u v

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α] {T : Type v}

section Partitions

namespace StatePartition

theorem mem_blocks_indexOf {C : Classifier α T} (P : StatePartition C) (q : Fin C.size) :
    q ∈ P.blocks[(P.indexOf q).val] :=
  Classical.choose_spec (P.cover q)

end StatePartition
end Partitions
end
end Classifier
end Papers.arxiv_2209_10313
