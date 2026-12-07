@[expose] public section

open Matrix Set

open scoped Topology InnerProductSpace NNReal ContDiff

namespace Papers.arxiv_2409_09087

export GeneratorParams (tau2_eq_neg_tau1 rho2_eq_neg_rho1 tau1_nonpos tau2_nonneg qBar_le_rho1
  rho1_pos rho2_neg tau1_mul_pPlus_add_rho1 tau1_mul_pBar_add_rho1 tau2_mul_pPlus_add_rho2
  tau2_mul_pBar_add_rho2)

theorem isValid_generatorParamsOfTheta {θ : EuclideanSpace ℝ (Fin 7)} (hθ : InTrainingSupport θ) :
    (generatorParamsOfTheta θ).IsValid := by
  rcases hθ with ⟨-, -, -, -, -, -, h3_pos, h3_lt, -, -, h5_pos, h5_le, h6_nn, h6_le⟩
  exact ⟨h3_pos, h3_lt, h5_pos, h5_le, h6_nn, h6_le⟩

end Papers.arxiv_2409_09087
end
