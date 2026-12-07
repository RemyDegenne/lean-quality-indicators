public section

noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann

open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2606_01358

local notation "μB" => brillouinMeasure

local instance instFactTwoPiPosHydro : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section LinearResponseAndGreenKubo

theorem inner_even_sinToIcoTwoPiL2_eq_zero {u : Lp ℝ 2 brillouinMeasure}
    {H : AddCircle (2 * Real.pi) → ℝ} (heven : ∀ᵐ ξ ∂brillouinMeasure, H (-ξ) = H ξ)
    (hu : (u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure] H) :
    ⟪u, sinToIcoTwoPiL2⟫_ℝ = 0 :=
  l2_inner_eq_zero_of_ae_odd hu sinToIcoTwoPiL2_coeFn
    (heven.mono fun ξ hξ ↦ by rw [hξ, sin_toIcoTwoPi_neg, mul_neg])

end LinearResponseAndGreenKubo
end Papers.arxiv_2606_01358
end
end
