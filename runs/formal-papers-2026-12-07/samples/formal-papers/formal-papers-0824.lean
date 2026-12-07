public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability

open scoped BigOperators ENNReal ProbabilityTheory

section FiniteCausalBridges

variable {V : Type*} [Fintype V] [DecidableEq V] {𝒳 : V → Type*} [∀ v, Fintype (𝒳 v)]
  [∀ v, MeasurableSpace (𝒳 v)] [∀ v, DiscreteMeasurableSpace (𝒳 v)] {q : ℕ}

theorem asymptoticVariance_paperEIF_eq_finite {prob : (∀ v, 𝒳 v) → ℝ} (hp : IsProbDist prob)
    (trtNodes : Fin (q + 1) → V) (Z : Fin (q + 1) → Set V) (Y : (∀ v, 𝒳 v) → ℝ)
    (a : ∀ k : Fin (q + 1), 𝒳 (trtNodes k)) (chi : ℝ) :
    asymptoticVariance hp.toPMF.toMeasure (paperEIF hp.toPMF.toMeasure
        (fun j y ↦ y (trtNodes j)) Y (covarSigmaOfNodeSet (fun v x ↦ x v) trtNodes Z)
        (pastTrtOfNodeSet trtNodes Z) a chi) =
      (∑ x, prob x * (finitePaperEIF prob trtNodes Z Y a chi x) ^ 2) -
        (∑ x, prob x * finitePaperEIF prob trtNodes Z Y a chi x) ^ 2 := by
  rw [asymptoticVariance_def,
    variance_congr (paperEIF_ae_eq_finitePaperEIF hp trtNodes Z Y a chi),
    ← asymptoticVariance_def, asymptoticVariance_pi_toMeasure hp]

end FiniteCausalBridges
end Papers.arxiv_2410_01000
end
