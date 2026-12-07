public section

namespace Papers.arxiv_2206_00887

open Filter Topology Set LocallyConvex

open scoped BoundedContinuousFunction ENNReal NNReal Pointwise Uniformity ZeroAtInfty

universe u v w

section Remark3_19

theorem remark3_19_c_dualMackey (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] :
    IsCompleteSaks (dualMackeySaks 𝕜 X) ∧ IsSemiReflexiveSaks (dualMackeySaks 𝕜 X) :=
  ⟨(isCompleteSaks_iff _).mpr (completeSpace_dualMackeySaks_mixed 𝕜 X),
    (isSemiReflexiveSaks_iff _).mpr (isSemiReflexive_dualMackeySaks_mixed 𝕜 X)⟩

end Remark3_19
end Papers.arxiv_2206_00887
end
