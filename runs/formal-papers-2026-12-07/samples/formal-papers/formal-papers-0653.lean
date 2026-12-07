open Finset

namespace Papers.arxiv_2608_23275

public section

section MainTheorem

theorem isBigO_maxTwoWeaklyCompatibleCard :
    (fun n : ℕ ↦ (maxTwoWeaklyCompatibleCard n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := maxTwoWeaklyCompatibleCard_le_const_mul_rpow_five_halves
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hC n hn

end MainTheorem
end
end Papers.arxiv_2608_23275
