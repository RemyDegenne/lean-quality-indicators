@[expose] public section

noncomputable section

open scoped RealInnerProductSpace NNReal Matrix

namespace Matrix

section WeightedLInf

section BasicNorm

variable {ι : Type*} [Finite ι]

@[simp]
theorem weightedLInfNorm_neg (w y : ι → ℝ) : weightedLInfNorm w (-y) = weightedLInfNorm w y := by
  apply le_antisymm <;> rw [weightedLInfNorm_le_iff]
  · refine ⟨weightedLInfNorm_nonneg w y, fun i ↦ ?_⟩
    simpa only [Pi.neg_apply, mul_neg, abs_neg] using abs_mul_le_weightedLInfNorm w y i
  · refine ⟨weightedLInfNorm_nonneg w (-y), fun i ↦ ?_⟩
    simpa only [Pi.neg_apply, mul_neg, abs_neg] using abs_mul_le_weightedLInfNorm w (-y) i

end BasicNorm
end WeightedLInf
end Matrix
end
end
