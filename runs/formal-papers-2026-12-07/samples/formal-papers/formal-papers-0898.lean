@[expose] public section

open Filter Function MeasureTheory Set SimpleGraph

open scoped ENNReal

namespace Papers.arxiv_2311_03868

namespace ReducedInvWord

section GroupStructure

variable {D : ℕ}

theorem gen_injective : Injective (gen (D := D)) := fun _ _ h ↦ by
  have := congrArg val h; simpa using this

end GroupStructure
end ReducedInvWord
end Papers.arxiv_2311_03868
end
