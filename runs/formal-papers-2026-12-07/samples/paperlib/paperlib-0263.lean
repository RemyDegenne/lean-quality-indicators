public section

open Filter Function Metric Module Set Topology

open scoped InnerProductSpace NNReal

namespace MeasureTheory

section GrassmannianNets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem notMem_openCone_of_notMem_openCone {z y : E} {V W : Submodule ℝ E} {a t s : ℝ}
    (hVW : ‖V.starProjection - W.starProjection‖ ≤ a) (ha : a + Real.sin t ≤ Real.sin s)
    (hy : y ∉ openCone z W s) : y ∉ openCone z V t :=
  fun hyV ↦ hy (openCone_subset_openCone_of_norm_sub_le z hVW (by linarith) hyV)

end GrassmannianNets
end MeasureTheory
end
