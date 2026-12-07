public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set

open scoped ComplexOrder FourierTransform InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

section GeneralHybridConstruction

section Counterexample

theorem integral_counterexampleG2_Ioi_eq_one :
    ∫ u in Ioi (4 : ℝ), counterexampleG2 u = 1 := by
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hasDerivAt_neg_exp_sub4 u)
    integrableOn_counterexampleG2_Ioi tendsto_neg_exp_sub4_atTop

end Counterexample
end GeneralHybridConstruction
end Papers.arxiv_2301_05602
end
end
