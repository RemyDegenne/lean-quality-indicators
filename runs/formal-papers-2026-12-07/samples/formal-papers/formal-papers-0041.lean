@[expose] public section

namespace Papers.arxiv_2407_07314

section RateDDCDecomposition

@[grind =]
theorem rateD2_apply (net : RelayNetwork) (qE : EuclideanSpace ℝ (Fin 2)) (zE PE : ℝ) :
    rateD2 net qE zE PE = Real.logb 2
      ((1 + relayAmpSq net * gainSqRD net) * net.sigmaSq + PE * gainSqED net qE zE) := rfl

end RateDDCDecomposition
end Papers.arxiv_2407_07314
end
