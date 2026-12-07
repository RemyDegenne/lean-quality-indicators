public section

namespace Papers.arxiv_2505_01170

open Filter Matrix PaperLib Set

open scoped ComplexOrder Matrix.Norms.Frobenius Topology

section SingleStepAO

theorem aoStepTrace_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (Pmax σSq : ℝ)
    (s : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ ×
      (∀ i : Fin L, Fin (m i) → ℂ)) :
    aoStepTrace sys W Pmax σSq s =
      let F₁' := precoderOpt sys W Pmax s.2.1 s.2.2
      let F₂' := combinerOpt sys W σSq F₁' s.2.2
      let θ' := risPhaseOpt sys W F₁' F₂' (risTraceBound sys F₁' F₂') s.2.2
      (F₁', F₂', θ') := by
  rfl

end SingleStepAO
end Papers.arxiv_2505_01170
end
