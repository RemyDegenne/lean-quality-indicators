noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap

open scoped LineDeriv SchwartzMap

public section

theorem evalGrad_gradOmega7 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradOmega7 φ) z = l2Inner3 φ (omega7Field z) := by
  simp [evalGrad_def, gradOmega7_def, l2InnerFieldConfig3_def, l2InnerSym3_hessField3]

end
end Papers.arxiv_2302_07997
end
