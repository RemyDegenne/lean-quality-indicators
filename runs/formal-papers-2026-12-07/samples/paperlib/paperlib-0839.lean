@[expose] public section

noncomputable section

namespace UnitaryShimura.HenselHermitianDensity

open Matrix

theorem splitSwapInvolution_involutive (N : ℕ) :
    Function.Involutive (splitSwapInvolution N) := by
  intro p
  ext
  · rfl
  · rfl

end UnitaryShimura.HenselHermitianDensity
end
end
