@[expose] public section

namespace Papers.arxiv_2504_16643

open CategoryTheory

section Categories

universe v u₁ u₂ u₃

attribute [scoped instance] LeftMRBModCat.instAddCommGroup

attribute [scoped instance 1200] LeftMRBModCat.instModuleK

attribute [scoped instance 1100] LeftMRBModCat.instModuleR

attribute [scoped instance 1100] LeftMRBModCat.instIsScalarTower

namespace LeftMRBModCat

variable {k : Type u₁} [CommRing k] {Ω : Type u₂} {R : Type u₃} [Ring R] [Algebra k R]
  {wt : Ω → k} {P : Ω → R →ₗ[k] R}

@[simp, grind =]
lemma isoOfEquiv_inv {X Y : LeftMRBModCat.{v} k wt P} (e : LeftMRBEquiv R X.op Y.op) :
    (isoOfEquiv e).inv = e.symm.toLeftMRBHom := rfl

end LeftMRBModCat
end Categories
end Papers.arxiv_2504_16643
end
