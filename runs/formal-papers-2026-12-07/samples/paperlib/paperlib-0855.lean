public section

open Set Filter Topology

open scoped ContDiff Manifold InnerProductSpace

namespace Real

namespace OMinimalStructure

namespace IsDefinableTubularNhds

variable {D : OMinimalStructure} {n : ℕ} {q q' : ℕ∞ω}
  {M U : Set (EuclideanSpace ℝ (Fin n))}
  {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

theorem submanifoldFDeriv_apply (h : D.IsDefinableTubularNhds q M U r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ M)
    (u : Manifold.euclideanTangentSubspace M x) :
    Manifold.submanifoldFDeriv M r x u = u := by
  rw [h.submanifoldFDeriv_eq hx, Submodule.subtypeL_apply]

end IsDefinableTubularNhds
end OMinimalStructure
end Real
end
