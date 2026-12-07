public section

namespace Papers.arxiv_2206_07202

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology

open scoped ENNReal NNReal

section SingleLevelMixtureAndUnbiasedness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section MixtureAPI

variable (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hb : Measurable b)

theorem isMarkovKernel_uldCoupledKernel (κ σ : ℝ) (σSeq : ℕ → ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (l : ℕ) : IsMarkovKernel (uldCoupledKernel b hb κ σ σSeq α l) := by
  refine ⟨fun p ↦ ⟨?_⟩⟩
  rw [uldCoupledKernel_apply, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ofReal_add_ofReal_one_sub hα0 hα1]

end MixtureAPI
end SingleLevelMixtureAndUnbiasedness
end Papers.arxiv_2206_07202
end
