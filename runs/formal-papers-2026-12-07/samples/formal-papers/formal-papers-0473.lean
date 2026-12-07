@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix

open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

section BlockStructuredMappings

section MatToTensorAndLemma31

variable {p ℓ q m n : ℕ}

theorem tensorToMat_matToTensor_structWeighted {S : Fin p → Finset (Fin ℓ × Fin q)}
    (hne : ∀ k, (S k).Nonempty) (hdisj : Pairwise (Function.onFun Disjoint S))
    (A_blk : Fin p → Matrix (Fin m) (Fin n) ℝ) :
    tensorToMat (fun k ↦ normIndicator (S k))
      (matToTensor (fun k ↦ normIndicator (S k)) (structWeighted S A_blk)) =
        structWeighted S A_blk :=
  tensorToMat_matToTensor_of_eq_patternKronSum
    (isFrobOrthonormal_normIndicator hne hdisj) (structWeighted_def S A_blk)

end MatToTensorAndLemma31
end BlockStructuredMappings
end Papers.arxiv_2105_01170
end
