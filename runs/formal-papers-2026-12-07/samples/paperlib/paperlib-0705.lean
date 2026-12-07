@[expose] public section

open scoped ENNReal InnerProductSpace Topology

namespace WeightedGraph

namespace WeightedLp

section FinsuppConesEmbeddings

variable {X : Type*} {μ : X → ℝ} {hμ : ∀ x : X, 0 < μ x} {p : ℝ≥0∞}

theorem ofFinsupp_injective : Function.Injective (ofFinsupp μ hμ p) := fun φ ψ h ↦
  Finsupp.ext fun x ↦ by simpa using DFunLike.congr_fun h x

end FinsuppConesEmbeddings
end WeightedLp
end WeightedGraph
end
