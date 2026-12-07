public section

open InformationTheory MeasureTheory ProbabilityTheory Matrix Real TauCeti.Probability

open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17762

section GaussianJoint

variable {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]

theorem renyiInfo_gaussian_eq_renyiDiv (q : ℝ≥0∞) (μ : EuclideanSpace ℝ (ιX ⊕ ιY))
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    renyiInfo q (jointGaussianMeasure μ S) =
      renyiDiv q (multivariateGaussian μ S)
        (multivariateGaussian μ (indepBlockCov S.toBlocks₁₁ S.toBlocks₂₂)) := by
  rw [renyiInfo_def, jointGaussianMeasure_fst_prod_snd_eq μ hS, jointGaussianMeasure_def,
    jointGaussianMeasure_def]
  exact renyiDiv_map_measurableEquiv q EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv

end GaussianJoint
end Papers.arxiv_2303_17762
end
