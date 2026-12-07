public section

namespace Papers.arxiv_2212_07529

open Matrix Complex

theorem antiunitaryConj_basis_change (W U A : Matrix (Fin 2) (Fin 2) ℂ) :
    W * antiunitaryConj U (star W * A * W) * star W = antiunitaryConj (W * U * Wᵀ) A := by
  have hstar : star (W * U * Wᵀ) = W.map star * star U * star W := by
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    rw [show (Wᵀ)ᴴ = W.map star from by ext i j; simp [conjTranspose_apply]]
  rw [antiunitaryConj_def, antiunitaryConj_def, map_star_mul, map_star_mul, star_map_star, hstar]
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2212_07529
end
