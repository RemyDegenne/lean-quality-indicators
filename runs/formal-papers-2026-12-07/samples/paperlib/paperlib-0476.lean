@[expose] public section

open Matrix

open scoped Matrix BigOperators

namespace TauCeti

section MutationLinear

section MutationPrimal

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem poissonPairing_mutDualPos {B : Matrix I I ℤ} {d : I → ℤ} (hB : B.IsSkewSymmetrizer d)
    (hU : IsUnit B.det) (k : I) (m₁ m₂ : I → ℤ) :
    poissonPairing (squareMatrixMutation B k) d (mutDualPos B k m₁) (mutDualPos B k m₂) =
      poissonPairing B d m₁ m₂ := by
  have hU' := isUnit_det_squareMatrixMutation hB hU k
  have h := poissonPairing_mutDualNeg (hB.squareMatrixMutation k) hU' k
    (mutDualPos B k m₁) (mutDualPos B k m₂)
  simpa using h.symm

end MutationPrimal
end MutationLinear
end TauCeti
end
