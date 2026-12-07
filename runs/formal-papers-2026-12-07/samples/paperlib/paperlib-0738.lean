@[expose] public section

open Set

open scoped ENNReal InnerProductSpace NNReal

namespace Metric

section SinglePointBush

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pairwiseDisjoint_diff_closedBall_of_lt_dirSine {I : Finset ι} {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 < ρ) {v p : ι → E} (hv : ∀ i ∈ I, ‖v i‖ = 1)
    {S : ι → Set E} (hS_tube : ∀ i ∈ I, S i ⊆ closedTube δ (p i) (v i)) {x : E}
    (hsep : ∀ i ∈ tubeBush I S x, ∀ j ∈ tubeBush I S x, i ≠ j →
      4 * δ / ρ < dirSine (v i) (v j)) :
    (tubeBush I S x).PairwiseDisjoint fun i ↦ S i \ Metric.closedBall x ρ := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun y hyi hyj ↦ ?_
  have hdist : ρ < dist y x := not_le.mp (hyi.2 ∘ Metric.mem_closedBall.mpr)
  have hmul := dirSine_mul_dist_le_four_mul (hv i hi.1) (hv j hj.1) hδ
    (hS_tube i hi.1 hi.2) (hS_tube i hi.1 hyi.1)
    (hS_tube j hj.1 hj.2) (hS_tube j hj.1 hyj.1)
  have hle : dirSine (v i) (v j) * ρ ≤ 4 * δ :=
    (mul_le_mul_of_nonneg_left (dist_comm y x ▸ hdist.le) (dirSine_nonneg (v i) (v j))).trans hmul
  exact ((div_lt_iff₀ hρ).mp (hsep i hi j hj hij)).not_ge hle

end SinglePointBush
end Metric
end
