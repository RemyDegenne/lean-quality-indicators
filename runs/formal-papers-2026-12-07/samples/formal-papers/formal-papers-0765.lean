public section

namespace Papers.arxiv_2502_03006

open Filter Set Topology

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

theorem factoredTangentProj_def {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : factoredTangentProj U V =
      fun G ↦ basisProj U * G - basisProj U * G * basisProj V + G * basisProj V := by rfl

end Papers.arxiv_2502_03006
end
