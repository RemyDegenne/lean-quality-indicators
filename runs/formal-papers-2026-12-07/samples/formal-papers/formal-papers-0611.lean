@[expose] public section

open Filter Finset Matrix MeasureTheory MetricGraph Set SimpleGraph

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2312_09116

section MetricGraphRealization

theorem simpleGraphMetricGraph_def {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    simpleGraphMetricGraph G ℓ hℓ =
      ⟨fun e ↦ (Quot.out e.1).1, fun e ↦ (Quot.out e.1).2, fun e ↦ ⟨ℓ e, hℓ e⟩, Empty.elim⟩ :=
  rfl

end MetricGraphRealization
end Papers.arxiv_2312_09116
end
