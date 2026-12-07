public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set Topology

open scoped ENNReal NNReal

namespace Papers.arxiv_2302_00452

theorem discreteFDiv_alphaDiv_half_eq_four_mul_hellinger {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ ω, 0 < p ω) :
    discreteFDiv (alphaDivGen (1 / 2)) q p =
      (4 : EReal) * discreteFDiv hellingerHalfGen q p := by
  have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hamari := discreteFDiv_alphaDiv_amari_eq hp hq hp_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [h12] at hamari
  rw [hamari, discreteFDiv_of_pos hellingerHalfGen q hp_pos]
  have hterm (ω : Ω) : (p ω : EReal) * hellingerHalfGen (q ω / p ω) =
      ((p ω * ((Real.sqrt (q ω / p ω) - 1) ^ 2 / 2) : ℝ) : EReal) := by
    have hdiv_nn : ¬ q ω / p ω < 0 := not_lt.mpr (div_nonneg (hq.nonneg ω) (hp_pos ω).le)
    simp [hellingerHalfGen_apply, hdiv_nn, ← EReal.coe_mul]
  simp_rw [hterm]
  rw [coe_finset_sum_ereal, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul,
    EReal.coe_eq_coe_iff]
  have hsum_h : (∑ ω : Ω, p ω * ((Real.sqrt (q ω / p ω) - 1) ^ 2 / 2)) =
      (1 / 2) * (∑ ω : Ω, q ω + ∑ ω : Ω, p ω -
        2 * ∑ ω : Ω, (q ω / p ω) ^ (1 / 2 : ℝ) * p ω) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hp_ne := (hp_pos ω).ne'
    have hdiv_nn : 0 ≤ q ω / p ω := div_nonneg (hq.nonneg ω) (hp_pos ω).le
    rw [← Real.sqrt_eq_rpow]
    have hsq := Real.sq_sqrt hdiv_nn
    have hmul : Real.sqrt (q ω / p ω) ^ 2 * p ω = q ω := by
      rw [hsq, div_mul_cancel₀ _ hp_ne]
    nlinarith
  rw [hsum_h, hq.sum_eq_one, hp.sum_eq_one]
  ring

end Papers.arxiv_2302_00452
end
