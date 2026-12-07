public section

noncomputable section

open Coalgebra HopfAlgebra Matrix TauCeti WithConv

open scoped CStarAlgebra ComplexOrder DirectSum InnerProductSpace Matrix TensorProduct

universe u w

namespace CStarHopfAlgebra

section SchurOrthogonality

variable {A : Type u} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

theorem haarState_star_irrepMatrix_mul_of_ne {α β : Irreducible A} (h : α ≠ β)
    (i j : Fin (irrepDim α)) (r s : Fin (irrepDim β)) :
    haarState A (star (irrepMatrix α i j) * irrepMatrix β r s) = 0 :=
  (haarState_mul_comm _ _).trans (haarState_irrepMatrix_mul_star_of_ne h.symm r s i j)

end SchurOrthogonality
end CStarHopfAlgebra
end
end
