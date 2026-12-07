public section

noncomputable section

open MeasureTheory Set

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

theorem transpose_convectionMatrix (m : ℕ) :
    (convectionMatrix m)ᵀ = -convectionMatrix m := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, convectionMatrix_apply]
  by_cases h1 : j.1 + 1 = i.1
  · have h2 : i.1 + 1 ≠ j.1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 + 1 = j.1
    · simp [h1, h2]
    · simp [h1, h2]

end Papers.arxiv_2402_03314
end
end
