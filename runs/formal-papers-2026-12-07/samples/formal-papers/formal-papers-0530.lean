public section

namespace Papers.arxiv_2407_03849

open Matrix

open scoped BigOperators Kronecker Matrix

section SequentialMultilinearNystrom

variable {d : ℕ} {n r s : Fin d → ℕ}

theorem smlnCoreSketch_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnCoreSketch A Y = multilinearContract (fun k ↦ (Y k)ᵀ) A := by rfl

end SequentialMultilinearNystrom
end Papers.arxiv_2407_03849
end
