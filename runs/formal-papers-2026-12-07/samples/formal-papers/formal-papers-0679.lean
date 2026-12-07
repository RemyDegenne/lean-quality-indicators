public section

namespace Papers.arxiv_2608_28332

open Filter IntermediateField IsDedekindDomain NumberField Polynomial Topology ValuativeRel

theorem isBounded_neg_div_log_abs_indepCountTorus_sub_pow_nonExceptional {d : ℕ} (hd : 1 ≤ d)
    (halg : IsAlgebraic ℚ (hardCoreConst d)) :
    Bornology.IsBounded ((fun n : ℕ ↦
      -(1 / ((n : ℝ) ^ d)) *
        Real.log |(indepCountTorus d n : ℝ) - hardCoreConst d ^ (n ^ d)|) ''
      {n : ℕ | 1 ≤ n ∧ n ∉ exceptionalSet d}) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨max (Real.log 2)
    (((minpoly ℚ (hardCoreConst d)).natDegree : ℝ) *
      (2 * Real.log 2 + absLogHeight₁ (hardCoreConst d))), ?_⟩
  rintro _ ⟨n, ⟨hn, _⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact abs_neg_div_log_abs_indepCountTorus_sub_pow_le hd halg hn

end Papers.arxiv_2608_28332
end
