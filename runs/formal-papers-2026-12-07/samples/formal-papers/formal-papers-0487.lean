public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2310_19933

theorem deriv_twField2D_space {c : ℝ} {F : ℝ → ℝ} {t x : ℝ}
    (hF : DifferentiableAt ℝ F (travellingWaveCoord c t x)) :
    deriv (twField2D c F t) x = deriv F (travellingWaveCoord c t x) := by
  have hd : HasDerivAt (twField2D c F t) (deriv F (travellingWaveCoord c t x) * 1) x :=
    hF.hasDerivAt.comp x (hasDerivAt_travellingWaveCoord_space c t x)
  rw [hd.deriv, mul_one]

end Papers.arxiv_2310_19933
end
end
