public section

open Bundle Filter Manifold Set Topology TopologicalSpace

open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_26693

theorem negNegRindlerNullMap_def (a : ℝ) (ha : 0 < a) :
    Subtype.val ∘ negNegRindlerNullMap a ha =
      fun x ↦ -a⁻¹ * Real.exp (-a * (-a⁻¹ * Real.exp (-a * x))) := by
  ext x
  change (diffeomorphOpensComp (negExpNullMap a ha) _ _ _ _ _ _ _ _ x : ℝ) = _
  rw [coe_diffeomorphOpensComp_apply, coe_negExpNullMap_apply]

end Papers.arxiv_2607_26693
end
end
