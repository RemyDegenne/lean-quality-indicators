public section

open LinearMap (BilinForm)

open LinearMap.BilinForm Module

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LinearMap.BilinForm

section SymmAndTraceless

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace TracelessSymmTwoTensor

@[simp] theorem toBilinForm_neg (A : TracelessSymmTwoTensor W) :
    (-A).toBilinForm = -A.toBilinForm := (rfl)

end TracelessSymmTwoTensor
end SymmAndTraceless
end LinearMap.BilinForm
end
end
