@[expose] public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set TopologicalSpace

open scoped ENNReal NNReal EuclideanGeometry InnerProductSpace Papers.arxiv_2512_05539

section ArcIntegrandAndBoundaryJump

lemma planeToComplexL2_arcPoint (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    EuclideanGeometry.planeToComplexL2 (arcPoint x r t) =
      circleMap (EuclideanGeometry.planeToComplexL2 x) r t := by
  rw [arcPoint_def, map_add, map_smul, EuclideanGeometry.planeToComplexL2_unitDir]
  simp [circleMap, Complex.real_smul]

end ArcIntegrandAndBoundaryJump
end Papers.arxiv_2512_05539
end
