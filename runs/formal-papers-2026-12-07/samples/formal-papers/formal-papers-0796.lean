public section

namespace Papers.arxiv_2502_06377

open Matrix

section NonCoveringFailure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ibmiState_diag_of_notMem_iUnion {K : ℕ} [NeZero K] (A : Matrix ι ι ℝ)
    (blocks : Fin K → Finset ι) (S₀ : Matrix (SubOut (blocks 0)) (SubOut (blocks 0)) ℝ)
    {i₀ : ι} (hi₀ : i₀ ∉ ⋃ k : Fin K, (blocks k : Set ι)) (r : ℕ) (k : Fin K) :
    ibmiState A blocks S₀ r k i₀ i₀ =
      S₀ ⟨i₀, fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩
        ⟨i₀, fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨0, h⟩)⟩ :=
  ibmiState_apply_of_notMem_iUnion A blocks S₀ hi₀ hi₀ r k

end NonCoveringFailure
end Papers.arxiv_2502_06377
end
