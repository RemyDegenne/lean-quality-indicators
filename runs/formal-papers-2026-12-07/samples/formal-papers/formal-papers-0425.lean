public section

noncomputable section

open Filter Set Topology ContinuousLinearMap

open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_01202

section BlockDiagonalOperators

variable {𝕜 I : Type*} [RCLike 𝕜]
  {V : I → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
  {W : I → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace 𝕜 (W i)]

theorem isCompPreservingOp_blockDiagCLM_iff (Q : ∀ i, V i →L[𝕜] W i)
    (hQ : BddAbove (Set.range fun i ↦ ‖Q i‖)) :
    IsCompPreservingOp (blockDiagCLM Q hQ) ↔ ∀ i, Function.Surjective (Q i) := by
  rw [isCompPreservingOp_iff, and_iff_right (isBlockDiagOp_blockDiagCLM Q hQ)]
  simp

end BlockDiagonalOperators
end Papers.arxiv_2303_01202
end
end
