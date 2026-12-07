@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace InformationTheory

theorem isYates_cdsGammaMap {K L N : ℕ} {n : Fin K → ℕ} (F : Fin K → Matrix (Fin L) (Fin N) ℂ)
    (UT : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {Ω : ∀ k, Matrix (Fin N) (Fin (n k)) ℝ} (hΩ : ∀ k i m, 0 ≤ Ω k i m)
    {σsq : ℝ} (hσ : 0 < σsq) (Q : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    let _ : Fintype (CdsActiveCol F) := Fintype.ofFinite _
    IsYatesStandardInterference (cdsGammaMap F UT Ω σsq Q) :=
  cdsActiveCol_isYates F hΩ hσ (cdsPsiGeneral UT Ω Q) (fun hγ ↦ cdsPsiGeneral_nonneg UT hΩ Q hγ)
    (fun hγ₁ hle k m ↦ cdsPsiGeneral_antitone UT hΩ Q hγ₁ hle k m)
    (fun {_} hγ {_} hr k m ↦ cdsPsiGeneral_scalable_lower UT hΩ Q hγ hr k m)
    (fun k m ↦ cdsPsiGeneral_continuousOn UT hΩ Q k m)

end InformationTheory
end
end
