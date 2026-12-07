public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_20141

theorem regCov_entry {p : ℕ} (cov : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (t : Fin p → ℝ)
    (i j : Fin p) :
    regCov cov δ t i j =
      t i * cov i j * t j +
        δ * ((if i = j then (1 : ℝ) else 0) - t i * t j * (if i = j then 1 else 0)) := by
  simp only [regCov, diagOp, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij; simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ hij]

end Papers.arxiv_2606_20141
end
