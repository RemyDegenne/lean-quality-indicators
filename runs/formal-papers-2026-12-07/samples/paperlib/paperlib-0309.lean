@[expose] public section

namespace LeftNovikovRing

section Operators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [LeftNovikovRing A]

theorem associator_swap_right_sub (x y z : A) :
    associator x z y - associator x y z = x * ⁅y, z⁆ := by
  have h := mul_right_comm x z y; simp only [associator_apply, Ring.lie_def, mul_sub]; grind

end Operators
end LeftNovikovRing
end
