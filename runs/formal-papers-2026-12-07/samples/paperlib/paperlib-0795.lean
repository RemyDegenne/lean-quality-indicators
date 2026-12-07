public section

universe u v

namespace PaperLib

scoped instance (priority := 10) instBooleanAlgebraOfRelationAlgebra
    {α : Type u} [self : RelationAlgebra α] : BooleanAlgebra α :=
  self.toBooleanAlgebra

scoped instance (priority := 10) instMonoidOfRelationAlgebra
    {α : Type u} [self : RelationAlgebra α] : Monoid α :=
  self.toMonoid

scoped instance (priority := 10) instStarOfRelationAlgebra
    {α : Type u} [self : RelationAlgebra α] : Star α :=
  self.toStar

scoped instance (priority := 10) instStarMulOfRelationAlgebra
    {α : Type u} [RelationAlgebra α] : StarMul α where
  star_involutive := RelationAlgebra.star_involutive
  star_mul := RelationAlgebra.star_mul

scoped instance instStarPUnit : Star PUnit.{u + 1} where
  star _ := PUnit.unit

scoped instance instStarBool : Star Bool where
  star := id

namespace RelationAlgebra

@[simp]
theorem discreteSetoid_rel {X : Type u} (x y : X) : (discreteSetoid X).r x y ↔ x = y :=
  Iff.rfl

end RelationAlgebra
end PaperLib
end
