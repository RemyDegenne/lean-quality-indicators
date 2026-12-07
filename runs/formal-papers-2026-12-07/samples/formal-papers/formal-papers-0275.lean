@[expose] public section

namespace Papers.arxiv_2609_04433

open scoped Matrix

section TikhonovDef

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem tikhonovMatrix_posDef (A : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (tikhonovMatrix A lam).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨tikhonovMatrix_isSymm A lam, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [tikhonovMatrix_def, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ dotProduct (A *ᵥ x) (A *ᵥ x) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 < dotProduct x x := by
    rw [dotProduct]
    refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
    have hex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  nlinarith

end TikhonovDef
end Papers.arxiv_2609_04433
end
