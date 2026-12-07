@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

section BlockSupport

variable {α β 𝕜 : Type*} {ι : α → Type*} {κ : β → Type*}

@[simp, grind =] theorem maxBlockColNNZ_transpose [Fintype α] [Fintype β] [Zero 𝕜]
    (A : Matrix (Σ k : α, ι k) (Σ l : β, κ l) 𝕜) : maxBlockColNNZ Aᵀ = maxBlockRowNNZ A := by
  simp [maxBlockRowNNZ_def, maxBlockColNNZ_def]

end BlockSupport
end Matrix
end
