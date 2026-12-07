@[expose] public section

open Filter Asymptotics Set Metric ContinuousLinearMap Topology

open scoped Pointwise NNReal

section BoundCovering

namespace ContinuousLinearMap

theorem isBoundCovering_id (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : (ContinuousLinearMap.id 𝕜 E).IsBoundCovering :=
  fun B hB ↦ ⟨B, hB, by simp⟩

end ContinuousLinearMap
end BoundCovering
end
