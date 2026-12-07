public section

open Function Module Set Topology

open scoped ContDiff Manifold Topology

namespace Manifold

section Witnesses

theorem id_notMem_linearCorankStratum_finTwo_one :
    ContinuousLinearMap.id ℝ (Fin 2 → ℝ) ∉ linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1 := by
  rw [mem_linearCorankStratum_iff, linearCorank_def]
  have hrange : LinearMap.range (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toLinearMap = ⊤ :=
    LinearMap.range_id
  rw [hrange, finrank_top]
  simp

end Witnesses
end Manifold
end
