public section

noncomputable section

open Polynomial

open scoped InnerProductSpace

namespace Matrix

section RealNormalSchurBlock

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

@[simp, grind =] theorem realNormalSchurBlock_inr_inr_inl (a b : ι → ℝ) (μ : κ → ℝ) (i j : ι) :
    realNormalSchurBlock a b μ (Sum.inr (Sum.inr i)) (Sum.inl j) = diagonal b i j := by rfl

end RealNormalSchurBlock
end Matrix
end
end
