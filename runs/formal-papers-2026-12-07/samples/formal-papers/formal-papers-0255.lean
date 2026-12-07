public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology UnitAddTorus

open TauCeti.UnitAddTorus (integral_mFourier mFourierCoeff_eq_integral_volume)

open scoped ComplexConjugate ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2202_09628

section SobolevH1

theorem norm_mFourier_le_one (k : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) : ‖mFourier k z‖ ≤ 1 :=
  ((mFourier k).norm_coe_le_norm z).trans_eq (mFourier_norm (n := k))

end SobolevH1
end Papers.arxiv_2202_09628
end
end
