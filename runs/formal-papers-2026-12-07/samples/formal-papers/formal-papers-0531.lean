public section

open Filter MeasureTheory Set

open scoped Matrix Topology

namespace Papers.arxiv_2012_14081

open Real MeasureTheory ProbabilityTheory InformationTheory

theorem prod_gammaPDFReal_eq_mul_gammaEntropyLikelihood {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {w : ℝ} (hw : 0 < w) (h : ℝ) :
    (∏ i, gammaPDFReal w (InformationTheory.gammaRateOfEntropy w h) (x i)) =
      (∏ i, (x i)⁻¹) * gammaEntropyLikelihood x w h := by
  have hδ : 0 < InformationTheory.gammaRateOfEntropy w h :=
    InformationTheory.gammaRateOfEntropy_pos w h
  have hG : Real.Gamma w ≠ 0 := (Real.Gamma_pos_of_pos hw).ne'
  have hterm : ∀ i : Fin n, gammaPDFReal w (InformationTheory.gammaRateOfEntropy w h) (x i) =
      (InformationTheory.gammaRateOfEntropy w h ^ w / Real.Gamma w) * ((x i)⁻¹ * x i ^ w) *
        Real.exp (-(InformationTheory.gammaRateOfEntropy w h * x i)) := fun i ↦ by
    have hxi : x i ^ (w - 1) = (x i)⁻¹ * x i ^ w := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hx i), show -1 + w = w - 1 by ring]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hx i).le, hxi]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hsum : (∑ i : Fin n, -(InformationTheory.gammaRateOfEntropy w h * x i)) =
      -InformationTheory.gammaRateOfEntropy w h * ∑ i, x i := by
    simp_rw [← neg_mul]; rw [← Finset.mul_sum]
  rw [div_pow, hsum, gammaEntropyLikelihood_def, mul_comm (n : ℝ) w, Real.rpow_mul hδ.le,
    Real.rpow_natCast]
  field_simp [hG]

end Papers.arxiv_2012_14081
end
