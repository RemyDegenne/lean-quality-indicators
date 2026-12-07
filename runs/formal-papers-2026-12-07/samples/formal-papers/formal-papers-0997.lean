public section

namespace Papers.arxiv_2212_08630

open Matrix Module

open scoped TensorProduct

@[simp]
theorem mem_specialOrthogonalMultilinearInvariants_iff {n d : ℕ}
    {T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin d ↦ Fin n → ℝ) ℝ} :
    T ∈ specialOrthogonalMultilinearInvariants n d ↔
      ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : Fin d → Fin n → ℝ),
        T (fun i ↦ (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v i) = T v := by
  simp [specialOrthogonalMultilinearInvariants]

end Papers.arxiv_2212_08630
end
