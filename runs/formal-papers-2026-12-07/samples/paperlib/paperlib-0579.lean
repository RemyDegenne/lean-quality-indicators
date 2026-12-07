public section

noncomputable section

open Complex MeasureTheory Filter Topology Set TauCeti

open scoped InnerProductSpace ENNReal NNReal Pointwise FourierTransform

namespace LinearPMap

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isStarNormal_resolvent (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) {z : ℂ} (hz : z.im ≠ 0) :
    IsStarNormal (D.resolvent z) := by
  rw [← spectralPVM_resolvent hD hz]; refine ⟨?_⟩
  change star ((D.spectralPVM hD).integral (resolventSymbol z hz)) *
      (D.spectralPVM hD).integral (resolventSymbol z hz) =
    (D.spectralPVM hD).integral (resolventSymbol z hz) *
      star ((D.spectralPVM hD).integral (resolventSymbol z hz))
  rw [← map_star, ← map_mul, ← map_mul]; congr 1; ext r; exact mul_comm _ _

end HilbertSpace
end LinearPMap
end
end
