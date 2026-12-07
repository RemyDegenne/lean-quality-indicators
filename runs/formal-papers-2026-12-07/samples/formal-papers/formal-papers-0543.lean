public section

namespace Papers.arxiv_2006_00469

open Matrix ProbabilityTheory InformationTheory Hypergraph

section ConfusabilityAndCorr

variable {Msg X Y : Type*}

lemma etaMin_le_etaMax [Finite X] [Fintype Y]
    (N : X → Y → ℝ) (enc : Msg → Set X) : etaMin N enc ≤ etaMax N enc := by
  by_cases hne : (msgPairEtaSet N enc).Nonempty
  · obtain ⟨r, hr⟩ := hne
    exact (csInf_le (msgPairEtaSet_finite N enc).bddBelow hr).trans
      (le_csSup (msgPairEtaSet_finite N enc).bddAbove hr)
  · rw [etaMin_def, etaMax_def, Set.not_nonempty_iff_eq_empty.mp hne,
      Real.sInf_empty, Real.sSup_empty]

end ConfusabilityAndCorr
end Papers.arxiv_2006_00469
end
