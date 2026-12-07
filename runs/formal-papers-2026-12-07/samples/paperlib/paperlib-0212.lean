public section

namespace PolarSpace

open Configuration

open scoped LinearAlgebra.Projectivization

section SymplecticPolarSpace

open Projectivization

namespace SymplecticPolarPoint

@[simp] theorem equiv_apply {F : Type*} [Field F] {n : ℕ} (p : SymplecticPolarPoint F n) :
    equiv F n p = p.val := rfl

end SymplecticPolarPoint
end SymplecticPolarSpace
end PolarSpace
end
