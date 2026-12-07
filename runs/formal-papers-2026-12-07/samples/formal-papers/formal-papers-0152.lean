public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00779

section SpectralReductionAndZFDPC

theorem zfDpc_cholesky_exists {K : ℕ} {R_h : Matrix (Fin K) (Fin K) ℂ} (hR_h : R_h.PosDef) :
    ∃! F : Matrix (Fin K) (Fin K) ℂ,
      F.IsLowerTriangular ∧ (∀ k, 0 < (F k k).re ∧ (F k k).im = 0) ∧ F * Fᴴ = R_h := by
  let R : Matrix (Fin K) (Fin K) ℂ := hR_h.choleskyUpper
  let F : Matrix (Fin K) (Fin K) ℂ := Rᴴ
  have hF_tri : F.IsLowerTriangular := fun i j hij ↦ by
    dsimp only [F, R]
    rw [Matrix.conjTranspose_apply, hR_h.isUpperTriangular_choleskyUpper (show i < j from hij),
      star_zero]
  have hF_diag : ∀ k, 0 < (F k k).re ∧ (F k k).im = 0 := fun k ↦ by
    have hk' := (RCLike.pos_iff (K := ℂ)).mp (hR_h.choleskyUpper_diag_pos k)
    have hstar : star (R k k) = R k k := RCLike.conj_eq_iff_im.mpr hk'.2
    change 0 < (star (R k k)).re ∧ (star (R k k)).im = 0
    rw [hstar]; exact hk'
  have hF_mul : F * Fᴴ = R_h := by
    change Rᴴ * Rᴴᴴ = R_h
    rw [Matrix.conjTranspose_conjTranspose]
    exact hR_h.conjTranspose_choleskyUpper_mul_self
  refine ⟨F, ⟨hF_tri, hF_diag, hF_mul⟩, ?_⟩
  rintro F' ⟨hF'_tri, hF'_diag, hF'_mul⟩
  have htri : F'ᴴ.IsUpperTriangular := fun i j hij ↦ by
    rw [Matrix.conjTranspose_apply, hF'_tri hij, star_zero]
  have hpos : ∀ k, 0 < F'ᴴ k k := fun k ↦ by
    have hk := (RCLike.pos_iff (K := ℂ)).mpr (hF'_diag k)
    have hstar : star (F' k k) = F' k k := RCLike.conj_eq_iff_im.mpr (hF'_diag k).2
    simpa only [Matrix.conjTranspose_apply, hstar] using hk
  have heq : F'ᴴ = R := hR_h.eq_choleskyUpper_of_isUpperTriangular htri hpos (by
    simpa only [Matrix.conjTranspose_conjTranspose] using hF'_mul)
  calc F' = (F'ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose F').symm
    _ = Rᴴ := by rw [heq]

end SpectralReductionAndZFDPC
end Papers.arxiv_2109_00779
end
end
