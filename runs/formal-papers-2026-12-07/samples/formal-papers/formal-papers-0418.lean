@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal Topology

namespace Papers.arxiv_2406_16373

section ChoquetExpectation

theorem isDistortedIntegrable_def {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (P : Measure Ω)
    (X : Ω → ℝ) :
    IsDistortedIntegrable f P X ↔
      IntegrableOn (fun x : ℝ ↦ 1 - f (P.real {ω | X ω ≤ x})) (Set.Ioi 0) ∧
        IntegrableOn (fun x : ℝ ↦ f (P.real {ω | X ω ≤ x})) (Set.Iic 0) :=
  Iff.rfl

end ChoquetExpectation
end Papers.arxiv_2406_16373
end
