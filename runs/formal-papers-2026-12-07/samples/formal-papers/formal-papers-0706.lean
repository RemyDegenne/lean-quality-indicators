public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace

open scoped BigOperators Topology

open MeasureTheory Set Filter Topology

section SpaceTimeSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsSpaceTimeSmooth.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {F G : PeriodicPDE.Torus3 → ℝ → A} (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    IsSpaceTimeSmooth (fun x t ↦ F x t * G x t) := ContDiffOn.mul hF hG

end SpaceTimeSmooth
end Papers.arxiv_1511_03448
end
end
