public section

open scoped Finset

namespace Papers.arxiv_2408_14557

open SimpleGraph

section ConcreteEvaluations

theorem thm8_eval_cube_params :
    (mooreBound 3 (2 * 2) : ℤ) +
      max (apkpExcessTerm 3 2 3 ((2 * 3) / 3))
        (apkpExcessTerm 3 2 3 ((2 * 3 + 3 - 1) / 3)) = 7 ∧
    (8 : ℕ∞) ≤ vgrMinOrder 3 4 3 := by
  have heval : (mooreBound 3 (2 * 2) : ℤ) +
      max (apkpExcessTerm 3 2 3 ((2 * 3) / 3))
        (apkpExcessTerm 3 2 3 ((2 * 3 + 3 - 1) / 3)) = 7 := by
    rw [show 2 * 2 = 4 from rfl, mooreBound_three_four]
    simp only [show (2 * 3) / 3 = 2 from rfl, max_self, apkpExcessTerm_def, apkpDenom_def,
      apkpInnerBound_def]
    norm_num
  refine ⟨heval, ?_⟩
  have h7 : (7 : ℕ∞) ≤ vgrMinOrder 3 4 3 := by
    have h8 := thm8_even_vgrMinOrder (k := 3) (h := 2) (lam := 3)
    rw [heval] at h8; exact h8
  exact vgrMinOrder_succ_of_not_dvd_or_odd h7 (by decide)

end ConcreteEvaluations
end Papers.arxiv_2408_14557
end
