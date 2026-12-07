public section

namespace Papers.arxiv_2211_14113

open Complex Filter Real

open scoped Real Topology

lemma coulombNormConst_def (ℓ : ℕ) (γ : ℝ) :
    coulombNormConst ℓ γ =
      (2 * (ℓ : ℂ) + 1) * (2 * Complex.I) ^ ℓ *
        (Complex.Gamma ((ℓ : ℂ) + 1 + Complex.I * (γ : ℂ)) /
          Complex.Gamma (2 * (ℓ : ℂ) + 2)) *
        Complex.exp (-(π * (γ : ℂ) / 2)) := by rfl

end Papers.arxiv_2211_14113
end
