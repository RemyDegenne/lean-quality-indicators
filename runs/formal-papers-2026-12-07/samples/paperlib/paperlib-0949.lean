@[expose] public section

namespace MeasureTheory

open Complex Real

open scoped ContDiff Convolution ENNReal FourierTransform RealInnerProductSpace

section SpatialLocalization

theorem enorm_convolution_le_lconvolution_decayWeight {𝕜 E E' F : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (L : E →L[𝕜] E' →L[𝕜] F) {d M : ℕ} {δ A : ℝ} (hA : 0 ≤ A)
    {K : EuclideanSpace ℝ (Fin d) → E} {f : EuclideanSpace ℝ (Fin d) → E'}
    (hK : ∀ w, ‖K w‖ ≤ A * decayWeight δ M w) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(K ⋆[L, volume] f) x‖ₑ ≤
      ‖L‖ₑ * ENNReal.ofReal A *
        ((fun y ↦ ENNReal.ofReal (decayWeight δ M y)) ⋆ₗ[volume] (fun y ↦ ‖f y‖ₑ)) x := by
  rw [lconvolution_def, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top
    ENNReal.ofReal_ne_top)]
  refine (enorm_convolution_le_lintegral L volume x).trans (lintegral_mono fun t ↦ ?_)
  have hKt : ‖K t‖ₑ ≤ ENNReal.ofReal A * ENNReal.ofReal (decayWeight δ M t) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (hK t)
  calc ‖L‖ₑ * ‖K t‖ₑ * ‖f (x - t)‖ₑ
      ≤ ‖L‖ₑ * (ENNReal.ofReal A * ENNReal.ofReal (decayWeight δ M t)) * ‖f (x - t)‖ₑ := by gcongr
    _ = ‖L‖ₑ * ENNReal.ofReal A * (ENNReal.ofReal (decayWeight δ M t) * ‖f (-t + x)‖ₑ) := by
      rw [neg_add_eq_sub]; ring

end SpatialLocalization
end MeasureTheory
end
