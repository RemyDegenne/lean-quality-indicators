@[expose] public section

namespace Papers.arxiv_2102_13403

open _root_.NeuralNetwork _root_.ProbabilityTheory

namespace MultiFidelityBenchmarks

open Filter Topology

open scoped Topology

section R2Score

theorem r2Score_eq_one_sub_mse_div_var {ι X : Type*} [Fintype ι] (xTest : ι → X)
    (yHF fReg : X → ℝ) :
    r2Score xTest yHF fReg =
      1 - (∑ i : ι, (yHF (xTest i) - fReg (xTest i)) ^ 2) /
        (∑ i : ι, (yHF (xTest i) - Statistics.sampleMean (yHF ∘ xTest)) ^ 2) := by
  rw [r2Score_def, Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_symm,
    Statistics.residualSumSquares_def, Statistics.totalSumSquares_def]
  rfl

end R2Score
end MultiFidelityBenchmarks
end Papers.arxiv_2102_13403
end
