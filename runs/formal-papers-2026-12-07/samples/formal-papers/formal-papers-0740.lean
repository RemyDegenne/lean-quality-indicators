public section

open scoped RealInnerProductSpace

open Matrix

namespace Papers.arxiv_1905_05854

section TwoSysPlant

variable {ι_x1 ι_x2 ι_w1 ι_w2 ι_d1 ι_d2 ι_z1 ι_z2 : Type*}

@[simp] theorem twoSysPlant_D (G₁ : TwoPortLTI ι_x1 ι_w2 ι_w1 ι_d1 ι_z1)
    (G₂ : TwoPortLTI ι_x2 ι_w1 ι_w2 ι_d2 ι_z2) :
    (twoSysPlant G₁ G₂).D = Matrix.fromBlocks G₁.D 0 0 G₂.D := by rfl

end TwoSysPlant
end Papers.arxiv_1905_05854
end
