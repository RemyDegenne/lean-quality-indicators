@[expose] public section

universe u v w

namespace TauCeti.PolygonalComplex

section SymCheeger

theorem cheeger1Sym_nonneg (C : PolygonalComplex.{u, v, w}) [Fintype C.graph.E]
    [Fintype C.Face] (μ₁ : FiniteProbDist C.graph.E) (μ₂ : FiniteProbDist C.Face) :
    0 ≤ cheeger1Sym C μ₁ μ₂ :=
  guardedInf_nonneg fun _ ⟨_, _, _, α, _, hr⟩ ↦
    hr ▸ div_nonneg (coboundary1Norm_nonneg _ μ₂ α) (distToCocycleSym_nonneg μ₁ α)

end SymCheeger
end TauCeti.PolygonalComplex
end
