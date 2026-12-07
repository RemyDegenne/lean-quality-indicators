@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w v u v₁ u₁ v₂ u₂

namespace CategoryTheory.ObjectProperty

section NontrivialSODDefs

variable {C : Type u} [Category.{v} C]

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

theorem isNontrivialSemiorthogonalDecomposition_def (A B : ObjectProperty C) :
    A.IsNontrivialSemiorthogonalDecomposition B =
      (A.IsSemiorthogonalDecomposition B ∧ A.HasNonzeroObject ∧ B.HasNonzeroObject) := rfl

end NontrivialSODDefs
end CategoryTheory.ObjectProperty
end
