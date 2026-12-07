public noncomputable section

universe u

namespace Papers.arxiv_1904_02626

section PointwiseMultiplicities

variable {X : Type u} [TopologicalSpace X]

@[simp]
theorem bhDelta_of_lt_zero (f : X → ℝ) (k : Type u) [DivisionRing k] {r : ℤ} (hr : r < 0)
    (p : ℝ × ℝ) :
    bhDelta f k r p = 0 := by
  rw [bhDelta_def]
  have := subsingleton_zSingularHomology_of_lt_zero k X hr
  exact Module.finrank_zero_of_subsingleton

end PointwiseMultiplicities
end Papers.arxiv_1904_02626
end
