@[expose] public section

open scoped InnerProductSpace Pointwise

namespace Metric

section PointCloudCorrespondence

variable {X : Type*} [PseudoMetricSpace X]

theorem exists_mem_dist_eq_infDist {B : Finset X} (hB : B.Nonempty) (x : X) :
    ∃ y ∈ B, dist x y = Metric.infDist x (B : Set X) := by
  obtain ⟨y, hyB, hymin⟩ := Finset.exists_min_image B (fun z ↦ dist x z) hB
  refine ⟨y, hyB, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hyB)⟩
  exact (Metric.le_infDist (Finset.coe_nonempty.mpr hB)).mpr fun z hz ↦ hymin z hz

end PointCloudCorrespondence
end Metric
end
