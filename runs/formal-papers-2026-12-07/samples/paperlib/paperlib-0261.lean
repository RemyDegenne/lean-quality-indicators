public section

open scoped DirectSum Finset _root_.TensorProduct

namespace PaperLib.Algebra.KTheory.MilnorMoore

universe u v

variable (V : ℕ → Type u) [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)]

local instance instGradedMonoidGradedComponent : SetLike.GradedMonoid (GradedComponent V) where
  one_mem := one_mem_gradedComponent_zero V
  mul_mem _ _ _ _ ha hb := mul_mem_gradedComponent V ha hb

noncomputable local instance instGradedAlgebraGradedComponent : GradedAlgebra (GradedComponent V) :=
  GradedAlgebra.ofAlgHom (GradedComponent V) (liftTotalGraded V)
    (liftTotalGraded_right_inv V) (liftTotalGraded_left_inv V)

@[scoped simp] theorem totalProj_one_zero :
    totalProj V 0 (1 : WeightedExterior V) = ⟨1, one_mem_gradedComponent_zero V⟩ :=
  totalProj_coe_same V 0 ⟨1, one_mem_gradedComponent_zero V⟩

end PaperLib.Algebra.KTheory.MilnorMoore
end
