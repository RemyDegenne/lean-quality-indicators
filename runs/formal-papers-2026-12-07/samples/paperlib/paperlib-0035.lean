public section

open Set Matroid

open scoped Graph Sym2

universe u v

namespace Graph

section VertexSpanAndLaman

variable {α : Type u} {β : Type v} {G : Graph α β} {k ℓ : ℕ} {A B F F₁ F₂ : Set β}

theorem ncard_edgeVertexSpan_union_add_one_le_of_inter_nonempty (hA : A.Finite) (hB : B.Finite)
    (hne : (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).Nonempty) :
    (G.edgeVertexSpan (A ∪ B)).ncard + 1 ≤
      (G.edgeVertexSpan A).ncard + (G.edgeVertexSpan B).ncard := by
  have hVA := G.finite_edgeVertexSpan hA
  have hident := ncard_union_add_ncard_inter (G.edgeVertexSpan A) (G.edgeVertexSpan B) hVA
    (G.finite_edgeVertexSpan hB)
  have hpos : 1 ≤ (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).ncard :=
    (ncard_pos (hVA.inter_of_left _)).mpr hne
  rw [edgeVertexSpan_union]; omega

end VertexSpanAndLaman
end Graph
end
