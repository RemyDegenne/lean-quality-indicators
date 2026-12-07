public section

namespace Papers.arxiv_2011_14140

open MeasureTheory Polynomial

open scoped ENNReal

section ErratumTwo

theorem integral_psiPoly_zero_two_chebyshevPerturbedContMeasure_two :
    ∫ x, (psiPoly 2 0).eval x * (psiPoly 2 2).eval x
      ∂chebyshevPerturbedContMeasure 2 = -4 / 9 := by
  have h := integral_psiPoly_mul_chebyshevPerturbedContMeasure (a := 2) (by norm_num) 0 2
  have ha2 : (2 : ℝ) < 2 ^ 2 := by norm_num
  have h02 : (0 : ℕ) ≠ 2 := by decide
  simp only [ha2, h02, ↓reduceIte, psiPoly_zero_eq, eval_one, one_mul,
    chebyshevPerturbedAtomMass_def] at h
  rw [psiPoly_eval_chebyshevPerturbedAtom (a := 2) (by norm_num) (n := 2) (by omega),
    psiPoly_eval_neg_chebyshevPerturbedAtom (a := 2) (by norm_num) (n := 2) (by omega),
    show (Real.sqrt ((2 : ℝ) ^ 2 - 1))⁻¹ ^ 2 = 1 / 3 by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num] at h
  simp only [psiPoly_zero_eq, eval_one, one_mul]; linarith

end ErratumTwo
end Papers.arxiv_2011_14140
end
