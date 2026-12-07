public section

noncomputable section

open Filter Finset

open scoped Topology

namespace Papers.arxiv_2312_00904

open DiscreteKyleGame

section SinglePeriodHelpers

lemma singlePeriod_rationalPrice_sub_mul {G : DiscreteKyleGame}
    (hsp : IsSinglePeriodKyleGame G) {ξ : BehaviourStrategySpace G} {S : PricingSpace G}
    (hrat : G.IsRationalPricing ξ S) {y : ℝ} (hy : y ∈ G.EY)
    (hpos : 0 < singlePeriodMarginalProb G ξ y) (c : ℝ) :
    (singlePeriodPrice G S y - c) * singlePeriodMarginalProb G ξ y =
      ∑ i : Fin G.N, G.nu i * ∑ x : ↥G.EX, ∑ z : ↥G.EZ with x.1 + z.1 = y,
        ξ (nodeOfState G i) x * G.zeta z * (G.v i - c) := by
  have hm_pos : 0 < G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) := by
    rwa [singlePeriodMarginalProb_apply ξ hy] at hpos
  have hS := hrat.2 ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) hm_pos
  have hM := singlePeriod_marginalProb_eq hsp ξ hy
  rw [singlePeriodMarginalProb_apply ξ hy] at hM
  have hcond : (∑ i : Fin G.N, G.condBeliefProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) * G.v i) *
      G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) =
      ∑ i : Fin G.N, G.orderFlowJointProb ξ ⟨0, G.T_pos⟩ i (fun _ ↦ ⟨y, hy⟩) * G.v i := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condBeliefProb_def, mul_assoc, mul_comm (G.v i), ← mul_assoc,
      div_mul_cancel₀ _ (ne_of_gt hm_pos)]
  rw [singlePeriodPrice_apply S hy, singlePeriodMarginalProb_apply ξ hy, hS, sub_mul, hcond, hM,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singlePeriod_jointProb_eq hsp ξ i hy, mul_assoc, mul_left_comm c (G.nu i), ← mul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (G.nu i * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

end SinglePeriodHelpers
end Papers.arxiv_2312_00904
end
end
