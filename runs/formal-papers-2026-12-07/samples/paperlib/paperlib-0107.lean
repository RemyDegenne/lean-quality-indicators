@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

open CategoryTheory.BraidedCategory CategoryTheory.ExactPairing

open scoped TensorProduct Matrix

namespace CategoryTheory

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

section DeligneBasic

variable (k : Type w) [CommRing k]

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

@[simp, grind =]
theorem deligneBoxMap_zero_left {X₁ X₂ : C} {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    deligneBoxMap k (0 : X₁ ⟶ X₂) g = 0 := by
  apply (deligneBoxHomLinearEquiv k X₁ X₂ Y₁ Y₂).injective
  simp

end DeligneBasic
end CategoryTheory
end
end
