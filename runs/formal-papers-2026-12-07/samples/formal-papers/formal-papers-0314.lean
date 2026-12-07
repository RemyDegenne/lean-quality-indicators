public section

noncomputable section

open Complex Filter Finset Metric Real Set Topology

open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2608_26041

theorem multivariateHankelOp_matrix_entry {d : ℕ} (ρ : Fin d → ℝ) (hρ : ρ ∈ normSimplex d)
    (α β : Fin d → ℕ) :
    multivariateHankelOp ρ hρ (lp.single 2 β (1 : ℂ)) α = multivariateHankelEntry ρ α β := by
  rw [multivariateHankelOp_apply, tsum_eq_single β fun γ hγ ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hγ, mul_zero]]
  rw [lp.single_apply, Pi.single_eq_same, mul_one]

end Papers.arxiv_2608_26041
end
end
