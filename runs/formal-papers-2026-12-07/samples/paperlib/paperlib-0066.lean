public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability

open scoped NNReal ENNReal Topology InnerProductSpace

namespace PaperLib.ProbabilityTheory

local notation "γ^[" ι "]" => (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0))

section HilbertMalliavinMatrix

theorem posDef_hilbertMalliavinMatrix_iff_linearIndependent {Ω H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite κ] (D : (Ω → ℝ) → Ω → H) (F : Ω → κ → ℝ) (ω : Ω) :
    (hilbertMalliavinMatrix D F ω).PosDef ↔
      LinearIndependent ℝ (fun j : κ ↦ D (fun ω' ↦ F ω' j) ω) := by
  cases nonempty_fintype κ
  rw [show hilbertMalliavinMatrix D F ω =
      Matrix.gram ℝ (fun j : κ ↦ D (fun ω' ↦ F ω' j) ω) by
    ext j k; simp [hilbertMalliavinMatrix_apply, Matrix.gram_apply],
    Matrix.posDef_gram_iff_linearIndependent]

end HilbertMalliavinMatrix
end PaperLib.ProbabilityTheory
end
end
