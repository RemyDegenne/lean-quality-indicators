public section

namespace UnitaryHoweDuality

open WeylAlgebra

open scoped InnerProductSpace ComplexOrder Matrix

section Harmonics

theorem weilLieHomRS_single_inr_inl_eq (p q r s : ℕ) (β : Fin s) (α : Fin r) :
    weilLieHomRS p q r s (Matrix.single (.inr β) (.inl α) 1) =
      contractionLaplacianRSPos p q r s α β - quadraticInvariantRSNeg p q r s α β := by
  rw [weilLieHomRS_single_inr_inl, contractionLaplacianRSPos, quadraticInvariantRSNeg]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ D_mul_D _ _

end Harmonics
end UnitaryHoweDuality
end
