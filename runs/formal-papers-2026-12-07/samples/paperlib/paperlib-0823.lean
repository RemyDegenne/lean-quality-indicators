@[expose] public section

open scoped Finset

namespace SimpleGraph

namespace EdgeLabeling

section WeightedDegree

variable {V M : Type*} {G : SimpleGraph V}

theorem weightedDegree_congr_on_incident [Fintype V] [DecidableRel G.Adj] [AddCommMonoid M]
    {ω₁ ω₂ : G.EdgeLabeling M} {v : V}
    (h : ∀ e : G.edgeSet, v ∈ e.1 → ω₁ e = ω₂ e) :
    ω₁.weightedDegree v = ω₂.weightedDegree v :=
  weightedDegree_congr_of_get fun w hadj ↦ h ⟨s(v, w), hadj⟩ (Sym2.mem_mk_left v w)

end WeightedDegree
end EdgeLabeling
end SimpleGraph
end
