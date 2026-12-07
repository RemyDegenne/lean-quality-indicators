@[expose] public section

namespace Papers.arxiv_2208_02995

open Matrix

section VectorizationAndBlocks

variable {F C K : Type*}

@[simp, grind =] theorem rowPartitionEquiv_apply (pat : Finset (F × C)) (e : PatternIdx pat) :
    rowPartitionEquiv pat e = ⟨e.1.1, ⟨e.1.2, e.2⟩⟩ := rfl

end VectorizationAndBlocks
end Papers.arxiv_2208_02995
end
