public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

theorem consensusProjMatrix_mul_of_mem_equalRowSumSubalgebra {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M ∈ equalRowSumSubalgebra ι) :
    consensusProjMatrix ι * M * consensusProjMatrix ι = consensusProjMatrix ι * M := by
  cases isEmpty_or_nonempty ι with
  | inl _ => ext i; exact isEmptyElim i
  | inr _ =>
    obtain ⟨r, hr⟩ := mem_equalRowSumSubalgebra_iff_exists_rowSum.mp hM
    have hMPi : M * consensusProjMatrix ι =
        M - constColMatrix (fun _ ↦ (Fintype.card ι : ℝ)⁻¹ * r) := by
      ext i j
      simp only [Matrix.mul_apply, consensusProjMatrix_apply, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_mul, hr i, Matrix.sub_apply, constColMatrix_apply]
      ring
    rw [Matrix.mul_assoc, hMPi, mul_sub, consensusProjMatrix_mul_constColMatrix, sub_zero]

end Matrix
end
