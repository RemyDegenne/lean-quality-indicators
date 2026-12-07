public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex UnitAddTorus

open scoped Real InnerProductSpace ComplexConjugate Topology ENNReal ContDiff

theorem freqCVec_def {d : ℕ} (n : Fin d → ℤ) :
    freqCVec n = WithLp.toLp 2 fun i ↦ (n i : ℂ) := by rfl

end Papers.arxiv_2610_23591
end
