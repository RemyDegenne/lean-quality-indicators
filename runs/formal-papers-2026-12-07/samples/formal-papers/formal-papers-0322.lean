public section

noncomputable section

namespace Papers.arxiv_2410_03745

open Polynomial MvPolynomial Set TauCeti

open scoped Polynomial.Bivariate LaurentSeries

section CurveSlopesAndRoots

variable {K : Type*} [Field K]

theorem realAddVal_aeval_laurentX {p : K[X]} (hp : p ≠ 0) :
    LaurentSeries.realAddVal K (Polynomial.aeval (laurentX K) p) =
      ((-(p.natDegree : ℤ) : ℝ) : WithTop ℝ) := by
  rw [← puiseuxRealAddVal_levelEmbedding_one, levelEmbedding_one_aeval]
  have h := puiseuxHighestExp_aeval_puiseuxX (K := K) hp
  have hne := puiseuxHighestExp_eq_bot_iff.not.mp (h ▸ WithBot.coe_ne_bot)
  rw [puiseuxHighestExp_of_ne_zero hne, WithBot.coe_eq_coe] at h
  rw [← WithTop.coe_untop₀_of_ne_top (mt puiseuxRealAddVal_eq_top_iff.mp hne), WithTop.coe_eq_coe]
  have hneg := neg_untop₀_puiseuxRealAddVal hne; rw [h] at hneg; push_cast at hneg ⊢; linarith

end CurveSlopesAndRoots
end Papers.arxiv_2410_03745
end
end
