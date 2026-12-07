public section

namespace Papers.arxiv_2608_30874

section SafeSetUpdateRules

variable {I : Type*} {n_p : ℕ}

theorem literalStepPairMemory_def (E : MultiAgentEnsemble I n_p)
    (memPrev : I → I → PairMemory n_p)
    (xPrev xNext : ∀ i, EuclideanSpace ℝ (Fin (E.stateDim i)))
    (neighPrev neighNext : I → Set I) (i j : I) :
    literalStepPairMemory E memPrev xPrev xNext neighPrev neighNext i j = by
      classical
      exact if j ∈ neighNext i then
        if Disjoint (generatedSafeSet E xNext i) (generatedSafeSet E xNext j) then
          .sep (newSeparator (generatedSafeSet E xNext i) (generatedSafeSet E xNext j))
        else
          match memPrev i j with
          | .none => if j ∉ neighPrev i then .boot (generatedSafeSet E xPrev i) else .none
          | .sep H => .sep H
          | .boot B => .boot B
      else .none := by rfl

end SafeSetUpdateRules
end Papers.arxiv_2608_30874
end
