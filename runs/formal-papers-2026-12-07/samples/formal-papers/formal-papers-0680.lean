public noncomputable section

namespace Papers.arxiv_2012_14101

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex

open scoped Real ENNReal ComplexConjugate Papers.arxiv_2012_14101

private local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

theorem isPartialPTSymmetric_def (ψ : MultiBargmannFockSpace 1 2) :
    IsPartialPTSymmetric ψ ↔ ∀ j : Fin 2, partialPTConjugation 2 j ψ = ψ := by
  rfl

end Papers.arxiv_2012_14101
end
