public section

namespace Papers.arxiv_2301_08137

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix

open TauCeti TauCeti.Probability

open scoped ENNReal NNReal

section Reachability

variable {S : Type*} [MeasurableSpace S]

theorem reachProb_def (κ : Kernel S S) [IsMarkovKernel κ] (T : Set S) (s : S) :
    reachProb κ T s = (κ.entranceProb T s).toReal := by rfl

end Reachability
end Papers.arxiv_2301_08137
end
