public section

namespace Papers.arxiv_2405_08599

open Filter Set SimpleGraph Topology

section GlobalExpISS

variable {V : Type*}

theorem hasDerivWithinAt_errorVec_of_absDbmc [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (wPert : ℝ → V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {x : ℝ → V → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ errorVec G w S (x s))
      (absErrorVecField G w S η (errorVec G w S (x t)) (edgeWeightDeviation G w (wPert t)))
      (Set.Ici 0) t := by
  have heq : (fun s ↦ errorVec G w S (x s)) = fun s ↦ x s - sourceDist G w S := by
    ext s i; simp [errorVec_apply]
  rw [heq, absErrorVecField_eq_absDbmcVecField]
  exact hx.sub_const (sourceDist G w S)

end GlobalExpISS
end Papers.arxiv_2405_08599
end
