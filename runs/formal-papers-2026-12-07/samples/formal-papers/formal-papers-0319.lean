public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2305_03775

section SignalAndP1

lemma txSignal_def {M M_RF K Lbar : ℕ} (P : Matrix (Fin M) (Fin M_RF) ℂ)
    (w : Fin K → Fin M_RF → ℂ) (v : Fin Lbar → Fin M_RF → ℂ)
    (sID : Fin K → ℂ) (sEH : ℂ) :
    txSignal P w v sID sEH =
      (∑ k : Fin K, sID k • (P *ᵥ w k)) + ∑ l : Fin Lbar, sEH • (P *ᵥ v l) := by rfl

end SignalAndP1
end Papers.arxiv_2305_03775
end
