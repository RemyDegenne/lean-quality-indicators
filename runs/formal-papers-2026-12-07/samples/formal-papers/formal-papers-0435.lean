@[expose] public section

open Filter Finset MeasureTheory Set Topology

open scoped ENNReal NNReal

open Dynamics

namespace Papers.arxiv_2610_19990

section ExtremalAccumulation

section GeneralEquilibriumFamily

variable {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] {T : ι → ι → Prop}

theorem antitone_pressure_sub_mul_ergodicMaxAverage {f : OneSidedMarkovSpace T → ℝ}
    (hf : Continuous f) {m_eq : ℝ → ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hm_eq : ∀ t : ℝ, IsEquilibriumMeasure T (t • f) (m_eq t))
    (hvar : ∀ t : ℝ, ∀ m ∈ invariantProbMeasures (oneSidedMarkovShift T),
      measureFreeEnergy (oneSidedMarkovShift T) (t • f) (m : Measure _) ≤
        sftTopologicalPressure T (t • f)) :
    Antitone (fun t : ℝ ↦ sftTopologicalPressure T (t • f) - t * ergodicMaxAverage T f) := by
  intro t₁ t₂ ht
  have heq2 := (hm_eq t₂).2
  have hinv2 := (hm_eq t₂).1
  have hle1 := hvar t₁ (m_eq t₂) hinv2
  rw [measureFreeEnergy_smul_eq] at heq2 hle1
  have hbeta := integral_le_ergodicMaxAverage hf hinv2
  nlinarith

end GeneralEquilibriumFamily
end ExtremalAccumulation
end Papers.arxiv_2610_19990
end
