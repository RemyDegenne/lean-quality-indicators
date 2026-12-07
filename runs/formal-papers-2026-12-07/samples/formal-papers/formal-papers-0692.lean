public section

noncomputable section

open Filter MeasureTheory Metric Set

open scoped ENNReal Topology

namespace Papers.arxiv_2504_02445

@[grind =]
theorem det_glRatToReal {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    (glRatToReal M : Matrix (Fin n) (Fin n) ℝ).det =
      (((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ) := by
  rw [val_glRatToReal]
  simpa [RingHom.mapMatrix_apply] using
    (RingHom.map_det (Rat.castHom ℝ) (M : Matrix (Fin n) (Fin n) ℚ)).symm

end Papers.arxiv_2504_02445
end
end
