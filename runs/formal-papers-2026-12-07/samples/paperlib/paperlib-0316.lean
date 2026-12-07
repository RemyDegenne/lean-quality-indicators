@[expose] public section

open DirectSum CategoryTheory

open scoped Pointwise

namespace MvPolynomial

section StanleyDefs

variable {K σ M : Type*} [CommRing K]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M]

@[simp, grind =]
theorem stanleyDepth_shiftMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M) (d : σ →₀ ℤ) :
    stanleyDepth (shiftMultigradedPiece ℳ d) = stanleyDepth ℳ := by
  have hgen : ∀ (m : M) (Z : Finset σ),
      IsStanleyGenerator (shiftMultigradedPiece ℳ d) m Z ↔ IsStanleyGenerator ℳ m Z := by
    intro m Z
    refine and_congr_left' ⟨fun ⟨a, ha⟩ ↦ ⟨a - d, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a + d, ?_⟩⟩
    simpa [shiftMultigradedPiece_apply] using ha
  simp only [stanleyDepth_def, IsStanleyDecomposition, hgen]

end StanleyDefs
end MvPolynomial
end
