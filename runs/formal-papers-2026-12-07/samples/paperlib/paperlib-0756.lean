public section

namespace PaperLib.AlgebraicGeometry.Scheme

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.Limits TopologicalSpace

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

open PaperLib.CategoryTheory

universe u

attribute [local instance] _root_.CategoryTheory.Over.cartesianMonoidalCategory
  _root_.CategoryTheory.Over.braidedCategory

open scoped PaperLib.CategoryTheory.SemigroupObj _root_.CategoryTheory.MonObj

namespace RatPoint

section BaseChangePullbackAndPairing

variable {F : Type u} [CommRing F] (K : Type u) [CommRing K] [Algebra F K]
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of F)} {f' : Y ⟶ Spec (.of F)}

@[reassoc (attr := simp), grind =] lemma pairRatPoint_hom_fst {R : Type u} [CommRing R]
    [Algebra F R] (q₁ : RatPoint f R) (q₂ : RatPoint f' R) :
    (pairRatPoint q₁ q₂).hom ≫ pullback.fst f f' = q₁.hom := pullback.lift_fst _ _ _

end BaseChangePullbackAndPairing
end RatPoint
end PaperLib.AlgebraicGeometry.Scheme
end
