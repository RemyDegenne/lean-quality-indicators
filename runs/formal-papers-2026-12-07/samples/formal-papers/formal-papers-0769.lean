public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Filter Matrix RealInnerProductSpace Set TopologicalSpace

open scoped ContDiff InnerProductSpace Manifold Topology

@[simp]
lemma phaseIX4_apply (ωBD F₀ : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    phaseIX4 ωBD F₀ (q, p) =
      -(-(q 0 / 3 * q 2) * p 0 + q 1 * q 2 * p 1 +
        1 / F₀ ^ 2 * Real.log (q 0 / q 1 ^ (1 + ωBD)) * p 2) := by rfl

end Papers.arxiv_2206_03302
end
end
