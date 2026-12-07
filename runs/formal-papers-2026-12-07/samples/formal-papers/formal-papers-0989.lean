public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real Set

open scoped BigOperators Hypergraph Topology

theorem layerAvgTrueProb_def {N : ℕ} {X : Type*} (x : Fin N → X) (q : LooLearner N X Bool)
    (i : ℕ) :
    layerAvgTrueProb x q i =
      (∑ p ∈ ((Finset.univ : Finset (Fin N)).powersetCard i).biUnion (fun S ↦
          (Finset.univ \ S).map ⟨fun t ↦ (S, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩),
        (q (x p.2) (leaveOneOut (pairedSeq x (fun s ↦ decide (s ∈ p.1))) p.2)).weights true) /
        (#(((Finset.univ : Finset (Fin N)).powersetCard i).biUnion (fun S ↦
          (Finset.univ \ S).map ⟨fun t ↦ (S, t), fun _ _ h ↦ (Prod.mk.inj h).2⟩)) : ℝ) := by
  rw [layerAvgTrueProb, layerOutPairs]; rfl

end Papers.arxiv_2511_12718
end
end
