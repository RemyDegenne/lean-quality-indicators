public section

noncomputable section

open MeasureTheory Filter Topology Set

open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2307_03023

section CostDefinitions

theorem weightedBarycenterCost_eq_pairwise {m d : ℕ} {lam : Fin m → ℝ}
    (hlam : ∑ i : Fin m, lam i = 1) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    weightedBarycenterCost lam x =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, lam i * lam j * ‖x i - x j‖ ^ 2 := by
  rw [weightedBarycenterCost_eq_sub_norm_sq hlam x]
  set b : EuclideanSpace ℝ (Fin d) := ∑ j : Fin m, lam j • x j
  have hexp : ∀ i j : Fin m,
      lam i * lam j * ‖x i - x j‖ ^ 2 =
        lam i * ‖x i‖ ^ 2 * lam j - 2 * inner ℝ (lam i • x i) (lam j • x j) +
          lam i * (lam j * ‖x j‖ ^ 2) := by
    intro i j
    simp only [norm_sub_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hlam, mul_one, one_mul]
  have hinner :
      (∑ i : Fin m, ∑ j : Fin m, inner ℝ (lam i • x i) (lam j • x j)) = ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hinner]
  ring

end CostDefinitions
end Papers.arxiv_2307_03023
end
end
