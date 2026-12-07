public section

open Finset

open scoped Hypergraph

namespace TauCeti.UniformHypergraph

section HypergraphBerge

variable {k : ℕ} {V V' W W₁ W₂ : Type*}

lemma IsExactBergeHypergraph.containsBergeHypergraph {H : UniformHypergraph k V}
    {F : Hypergraph W} (h : H.IsExactBergeHypergraph F) : H.ContainsBergeHypergraph F :=
  let ⟨b, _⟩ := h; ⟨b⟩

end HypergraphBerge
end TauCeti.UniformHypergraph
end
