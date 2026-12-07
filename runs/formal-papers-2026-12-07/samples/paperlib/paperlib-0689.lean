public section

namespace TauCeti.PopovProof

universe u

open TauCeti TauCeti.DynkinType

open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

open scoped TensorProduct _root_.Matrix

section TypeDCarrier

variable (K : Type u) [Field K]

@[simp]
theorem mkTypeDMatrix_inr_inl {l : ℕ} (A B C : Matrix (Fin l) (Fin l) K) (a b : Fin l) :
    mkTypeDMatrix K A B C (.inr a) (.inl b) = C a b := by rfl

end TypeDCarrier
end TauCeti.PopovProof
end
