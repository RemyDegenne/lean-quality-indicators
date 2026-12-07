public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology

open scoped InnerProductSpace ENNReal NNReal Pointwise

section HilbertSpace

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem isFrame_iff_finiteFrame [Fintype J] {x : J → H} :
    IsFrame x ↔ FiniteFrame.IsFrame ℝ x := by
  rw [isFrame_iff, FiniteFrame.isFrame_iff]
  simp_rw [FiniteFrame.hasBounds_iff_isHilbertFrame]

end HilbertSpace
end Papers.arxiv_2402_03237
end
