public section

namespace Papers.arxiv_2212_09269

open MeasureTheory MvPolynomial Real Set

noncomputable section

section ThirdOrderShannon

theorem iteratedDeriv_three_shannonDiffEntropy_eq_b {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 3
        (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) t =
      (1 / 8) * ∫ x : ℝ, heatSolution g t x *
        (((1 / 2) * √(39 / 5) * (logDerivCoord (heatSolution g t) 1 x) ^ 3 -
            (17427 / 8816) * √(15 / 13) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 2 x +
            (3487 / 1102) * √(5 / 39) * logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          ((√994272857 / (8816 * √13)) * logDerivCoord (heatSolution g t) 1 x *
              logDerivCoord (heatSolution g t) 2 x -
            (201352319 / (1102 * √12925547141)) *
              logDerivCoord (heatSolution g t) 3 x) ^ 2 +
          (219395023060 / 1643533032621) *
            (logDerivCoord (heatSolution g t) 3 x) ^ 2) := by
  rw [iteratedDeriv_three_shannonDiffEntropy_eq hgc hM hg hdec ht (1283 / 1102) (-39 / 80)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [eval_thirdOrderPoly_one_radical_sos]

end ThirdOrderShannon
end
end Papers.arxiv_2212_09269
end
