public section

namespace Papers.arxiv_2601_18671

open scoped Matrix

theorem isAdaptiveTrajectoryOn_strategyInversion_neg {R S T P : ℝ} (hEq : R + P = S + T)
    {N : ℕ} (hN : 0 < N) {s : Set ℝ} (hs : IsOpen s) {γ : ℝ → Fin (2 ^ (2 * N)) → ℝ}
    (hstoch : ∀ t ∈ s, IsStrictlyStochastic N (γ t))
    (htraj : IsAdaptiveTrajectoryOn N (stagePayoffVector R S T P N) s γ) :
    (∀ t ∈ Neg.neg ⁻¹' s, IsStrictlyStochastic N (strategyInversion N (γ (-t)))) ∧
      IsAdaptiveTrajectoryOn N (stagePayoffVector R S T P N) (Neg.neg ⁻¹' s)
        (fun t ↦ strategyInversion N (γ (-t))) := by
  let f := stagePayoffVector R S T P N
  have hs_neg : IsOpen (Neg.neg ⁻¹' s) := hs.preimage continuous_neg
  refine ⟨fun t ht ↦ (hstoch (-t) ht).strategyInversion, ?_⟩
  rw [IsOpen.isAdaptiveTrajectoryOn_iff hs_neg]
  intro t ht i
  have hbase : HasDerivAt (fun u ↦ γ u i.rev) (adaptiveDynamicsField N f (γ (-t)) i.rev) (-t) :=
    ((IsOpen.isAdaptiveTrajectoryOn_iff hs).mp htraj) (-t) ht i.rev
  have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := by
    have h := ((hasDerivAt_const t (0 : ℝ)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun τ : ℝ ↦ (zero_sub τ).symm))
    rwa [zero_sub] at h
  have hcomp := hbase.comp t hneg
  have h1sub : HasDerivAt (fun τ ↦ 1 - γ (-τ) i.rev)
      (adaptiveDynamicsField N f (γ (-t)) i.rev) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub hcomp
    rwa [show (0 : ℝ) - adaptiveDynamicsField N f (γ (-t)) i.rev * (-1) =
      adaptiveDynamicsField N f (γ (-t)) i.rev by ring] at h
  have hfield := congr_fun (adaptiveDynamicsField_strategyInversion hEq hN (hstoch (-t) ht)) i
  rw [reversalMatrix_mulVec] at hfield; rwa [← hfield] at h1sub

end Papers.arxiv_2601_18671
end
