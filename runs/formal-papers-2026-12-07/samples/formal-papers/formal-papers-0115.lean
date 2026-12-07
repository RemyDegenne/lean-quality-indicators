@[expose] public section

namespace Papers.arxiv_2310_01203

open Filter Metric Set

open scoped EuclideanGeometry InnerProductSpace Real Topology

@[simp, grind =]
theorem relativePolarState_apply_two (R vP a θP0 : ℝ) (pE0 : EuclideanSpace ℝ (Fin 2))
    (vE ψE : ℝ) (lam : ℝ → ℝ) (t : ℝ) :
    relativePolarState R vP a θP0 pE0 vE ψE lam t 2 = evaderRelAngle ψE (lam t) := rfl

end Papers.arxiv_2310_01203
end
