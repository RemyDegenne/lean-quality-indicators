@[expose] public section

namespace SimpleGraph

section MaximalCliqueFree

variable {V : Type*}

theorem IsMaximalTriangleFree.xor_adj_of_unique_neighbor_of_isIndepSet
    {G : SimpleGraph V} (hG : PaperLib.SimpleGraph.IsMaximalTriangleFree G) {X Y : Set V}
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Set.univ) (hY : G.IsIndepSet Y)
    {u₁ u₂ y : V} (hu₁ : u₁ ∈ X) (hu₁₂ : G.Adj u₁ u₂)
    (huniq : ∀ x ∈ X, G.Adj u₁ x → x = u₂) (hy : y ∈ Y) :
    Xor (G.Adj u₁ y) (G.Adj u₂ y) := by
  have hiff :=
    IsMaximalTriangleFree.adj_iff_not_adj_of_unique_neighbor_of_isIndepSet
      hG hdisj hcov hY hu₁ hu₁₂ huniq hy
  by_cases h : G.Adj u₁ y
  · exact Or.inl ⟨h, hiff.mp h⟩
  · exact Or.inr ⟨not_not.mp (fun h' ↦ h (hiff.mpr h')), h⟩

end MaximalCliqueFree
end SimpleGraph
end
