public section

open Asymptotics Filter Metric Set

open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

section TangentBridges

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

theorem innerTangentCone_preimage_continuousLinearEquiv (e : E ≃L[ℝ] F) (S : Set F) (x : E) :
    innerTangentCone (e ⁻¹' S) x = e ⁻¹' innerTangentCone S (e x) := by
  refine Subset.antisymm (fun h hh ↦ ?_) (fun h hh ↦ ?_)
  · have h1 : e h ∈ innerTangentCone ((e : E →L[ℝ] F) '' (e ⁻¹' S)) (e x) :=
      image_innerTangentCone_subset (e : E →L[ℝ] F) (e ⁻¹' S) x (mem_image_of_mem _ hh)
    exact innerTangentCone_mono (image_preimage_subset e S) (e x) h1
  · have h1 : e.symm (e h) ∈ innerTangentCone ((e.symm : F →L[ℝ] E) '' S) (e.symm (e x)) :=
      image_innerTangentCone_subset (e.symm : F →L[ℝ] E) S (e x) (mem_image_of_mem _ hh)
    have himg : (e.symm : F →L[ℝ] E) '' S = e ⁻¹' S :=
      congr_fun (Set.image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply) S
    simpa only [ContinuousLinearEquiv.symm_apply_apply, himg] using h1

end TangentBridges
end VariationalAnalysis
end
