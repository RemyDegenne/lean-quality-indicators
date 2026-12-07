public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory

open scoped BigOperators MatrixOrder

section SkewPermCov

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ae_isSkewPermInvariant_multivariateGaussian {P : Matrix ι ι ℝ}
    (hP : P.IsPermutationMatrix) (hEven : Even (permOrder P))
    {w₀ : EuclideanSpace ℝ ι} (hw₀ : IsSkewPermInvariant P w₀.ofLp) :
    ∀ᵐ w ∂multivariateGaussian w₀ (skewPermCovMatrix P), IsSkewPermInvariant P w.ofLp := by
  simp_rw [← mem_ker_neg_one_sub_iff]
  exact (ae_and_support_multivariateGaussian_of_subspace
    (posSemidef_skewPermCovMatrix hP hEven)
    ((range_skewPermCovMatrix_eq_skewPermInvariant hP hEven).trans
      (Set.ext (mem_ker_neg_one_sub_iff P)).symm)).1 w₀ ((mem_ker_neg_one_sub_iff P _).mpr hw₀)

end SkewPermCov
end Papers.arxiv_2406_17597
end
