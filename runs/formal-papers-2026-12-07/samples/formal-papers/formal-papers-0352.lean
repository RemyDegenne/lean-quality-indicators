public section

namespace Papers.arxiv_2606_30674

open Filter Matrix

open TauCeti.PDE (crossVec3 crossVec3_apply_zero crossVec3_apply_one crossVec3_apply_two)

open scoped Topology Matrix

noncomputable section

theorem midSurfaceTangent_def (x : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (α : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    midSurfaceTangent x α θ = surfPartial x α θ := by rfl

end
end Papers.arxiv_2606_30674
end
