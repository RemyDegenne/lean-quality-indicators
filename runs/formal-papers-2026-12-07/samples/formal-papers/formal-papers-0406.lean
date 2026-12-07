@[expose] public section

namespace Papers.arxiv_2508_14436

open ContinuousLinearMap Dynamics MeasureTheory Set

open scoped ENNReal NNReal

local instance instMeasurableSpaceEuclideanTwoLp : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel (EuclideanSpace ℝ (Fin 2))

local instance instBorelSpaceEuclideanTwoLp : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

section ScalingNorms

lemma sgLpContractionSum_def (p : SGProbVec) (q : ℝ≥0∞) {N : ℕ}
    (α : (Fin N → Fin 3) → (sierpinskiGasket → ℝ)) :
    sgLpContractionSum p q α = ∑ w : Fin N → Fin 3,
      sgWordWeight p w * (eLpNorm (α w) ⊤ (sgSelfSimilarMeasure p)).toReal ^ q.toReal :=
  rfl

end ScalingNorms
end Papers.arxiv_2508_14436
end
