public section

open MeasureTheory Measure Metric Set

open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace ProperCone

section StrictDualFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem strictDualCone_eq_image_openDualCone {K : ProperCone ℝ E}
    (hint : (interior (K : Set E)).Nonempty) :
    K.strictDualCone =
      (InnerProductSpace.toDual ℝ E).symm '' TauCeti.openDualCone (interior (K : Set E)) := by
  have hcl : closure (interior (K : Set E)) = (K : Set E) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hint, K.isClosed.closure_eq]
  ext b
  rw [mem_strictDualCone_iff_forall_pos]
  refine ⟨fun hb ↦ ⟨InnerProductSpace.toDual ℝ E b, fun v hv0 hv_cl ↦ ?_, by simp⟩,
    fun ⟨φ, hφ, hφb⟩ x hx hx0 ↦ ?_⟩
  · rw [hcl] at hv_cl
    change 0 < (InnerProductSpace.toDual ℝ E b) v
    rw [InnerProductSpace.toDual_apply_apply]
    exact hb v hv_cl hv0
  · subst hφb
    have hmem : x ∈ closure (interior (K : Set E)) := hcl.symm ▸ hx
    simpa [InnerProductSpace.toDual_symm_apply] using hφ hx0 hmem

end StrictDualFiniteDim
end ProperCone
end
