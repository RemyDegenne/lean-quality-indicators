public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability

open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics

section SparseSpheres

theorem mem_kBoundedSparseUnitSphere_iff {d k : ℕ} {c : ℝ} {v : Fin d → ℝ} :
    v ∈ kBoundedSparseUnitSphere d k c ↔
      (∑ i, v i ^ 2 = 1) ∧ l0Norm v = k ∧ ∀ i, |v i| ≤ c * (Real.sqrt (k : ℝ))⁻¹ := by
  simp [kBoundedSparseUnitSphere, kSparseUnitSphere, and_assoc]

end SparseSpheres
end PaperLib.Statistics
end
end
