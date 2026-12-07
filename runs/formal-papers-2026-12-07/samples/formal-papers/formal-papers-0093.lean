public section

open Set

namespace Papers.arxiv_2503_13512

section PolytopalSetsAndCones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isOpenPolyhedron_empty : IsOpenPolyhedron (∅ : Set E) := ⟨1, fun _ => 0, by ext x; simp⟩

end PolytopalSetsAndCones
end Papers.arxiv_2503_13512
end
