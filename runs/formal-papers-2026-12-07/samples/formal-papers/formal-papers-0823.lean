public section

namespace Papers.arxiv_2602_20646

open MeasureTheory

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

@[simp] theorem mkJoint_snd {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : (mkJoint y w).snd = w := by rfl

end Papers.arxiv_2602_20646
end
