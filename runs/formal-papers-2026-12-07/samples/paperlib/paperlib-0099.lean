public section

noncomputable section

open Bornology Filter Function Metric Set Topology

open scoped Pointwise InnerProductSpace

namespace TauCeti

section SmoothGaugeTheory

section HilbertSmoothGauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem isSupportingNormal_iff_eq_gradient {A : Set E}
    (hconv : Convex ℝ A) (h0 : (0 : E) ∈ interior A) (hdiff : HasDifferentiableBoundary A)
    {x z : E} (hx : x ∈ frontier A) :
    IsSupportingNormal A x z ↔ z = gradient (gauge A) x := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_frontier h0 hx
  have hd : DifferentiableAt ℝ (gauge A) x := differentiableAt_gauge_of_ne_zero hdiff hx0
  have hgc : ConvexOn ℝ Set.univ (gauge A) := convexOn_gauge_of_zero_mem_interior hconv h0
  rw [IsSupportingNormal, and_iff_right hx, mem_subdifferential_innerₗ_coe_iff_eq_gradient hgc hd]

end HilbertSmoothGauge
end SmoothGaugeTheory
end TauCeti
end
end
