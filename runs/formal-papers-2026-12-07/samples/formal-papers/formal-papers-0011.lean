public section

namespace Papers.arxiv_2610_28286

open MeasureTheory

open scoped InnerProductSpace Matrix

section StaticResidualAndKaczmarz

theorem kaczmarzUpdate_def {r : ℕ} (θhat a : EuclideanSpace ℝ (Fin r)) (y : ℝ) :
    kaczmarzUpdate θhat a y = WithLp.toLp 2 (Matrix.kaczmarzStep a.ofLp y θhat.ofLp) := by
  rfl

end StaticResidualAndKaczmarz
end Papers.arxiv_2610_28286
end
