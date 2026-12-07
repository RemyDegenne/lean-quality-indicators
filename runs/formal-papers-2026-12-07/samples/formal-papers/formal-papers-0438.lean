@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology

open scoped ComplexConjugate InnerProductSpace Pointwise symmDiff

namespace Papers.arxiv_2503_22457

section BohrCompactification

variable (Γ : Type*) [AddCommGroup Γ] [TopologicalSpace Γ]

namespace DiscreteDual

variable {Γ}

@[simp] theorem ofDual_one : ofDual (1 : PontryaginDual (Multiplicative Γ)) = 1 := rfl

end DiscreteDual
end BohrCompactification
end Papers.arxiv_2503_22457
end
end
