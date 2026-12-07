public section

noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix

open scoped ENNReal NNReal InnerProductSpace Pointwise

section EuclidLattices

variable {d : ℕ}

theorem volume_halfOpenFundamentalDomain (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    volume (halfOpenFundamentalDomain A) = ENNReal.ofReal |A.1.det| := by
  have hstd : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} =
      ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
    ext x; simp [ZSpan.mem_fundamentalDomain]
  rw [halfOpenFundamentalDomain_def, hstd]
  change volume (euclidGeneralLinearEquiv A ''
    ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = _
  rw [Measure.addHaar_image_continuousLinearEquiv, det_euclidGeneralLinearEquiv,
    OrthonormalBasis.volume_fundamentalDomain, mul_one]

end EuclidLattices
end Papers.arxiv_2207_05628
end
end
