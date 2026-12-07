public noncomputable section

namespace Papers.arxiv_2202_06118

open TauCeti

theorem exists_reidemeisterEquiv_braidWord_closure {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) :
    ∃ (n : ℕ) (w : TauCeti.BraidWord n),
      TauCeti.OrientedPDCode.ReidemeisterEquiv D (braidWordClosure w) :=
  TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure D hPlan

end Papers.arxiv_2202_06118
end
