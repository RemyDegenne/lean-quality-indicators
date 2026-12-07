public section

namespace Papers.arxiv_2402_00465

open scoped Matrix

section MultiStageAndTheorem2

theorem stageZFTransmitFamily_spec {K t L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) {U : Finset (Fin K)} (hUcard : U.card = t + L)
    {Q : Finset (Fin K)} (hQ : Q ∈ U.powersetCard (t + 1)) :
    IsZFTransmitVec h U Q (stageZFTransmitFamily t hGP U Q) := by
  classical
  have hQ' := Finset.mem_powersetCard.mp hQ
  have hcond : Q ⊆ U ∧ U.card = t + L ∧ Q.card = t + 1 := ⟨hQ'.1, hUcard, hQ'.2⟩
  rw [stageZFTransmitFamily, dite_eq_left hcond]
  exact zfTransmitVec_spec hGP U Q hcond.1 hcond.2.1 hcond.2.2

end MultiStageAndTheorem2
end Papers.arxiv_2402_00465
end
