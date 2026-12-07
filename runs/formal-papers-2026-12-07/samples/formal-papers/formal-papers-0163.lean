public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
  TauCeti TauCeti.Probability

open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2609_02614

section CoarseProjectionAndSubspace

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

variable {M : ℕ} (W : Fin M → Set α) (hWm : ∀ a, MeasurableSet (W a))

theorem coarseCondExp_idem (hdisj : Pairwise (Function.onFun Disjoint W))
    (hpos : ∀ a, 0 < μ.real (W a)) :
    (coarseCondExp μ W hWm).comp (coarseCondExp μ W hWm) = coarseCondExp μ W hWm := by
  rw [coarseCondExp_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (coarseProj μ W hWm) (coarseLift μ W hWm),
    coarseProj_comp_coarseLift μ W hWm hdisj hpos, ContinuousLinearMap.id_comp]

end CoarseProjectionAndSubspace
end Papers.arxiv_2609_02614
end
end
