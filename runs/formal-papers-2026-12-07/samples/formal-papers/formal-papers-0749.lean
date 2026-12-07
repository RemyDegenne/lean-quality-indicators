public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2208_04442

section Minkowski

variable {D : ℕ}

@[simp]
theorem raiseIndex_raiseIndex (v : EuclideanSpace ℝ (Fin D)) :
    raiseIndex (raiseIndex v) = v := by
  ext μ
  simp only [raiseIndex_apply, ← mul_assoc, minkowskiSign_mul_self, one_mul]

end Minkowski
end Papers.arxiv_2208_04442
end
end
