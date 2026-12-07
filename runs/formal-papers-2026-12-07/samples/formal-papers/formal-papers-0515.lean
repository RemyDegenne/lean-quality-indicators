@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix

open scoped Topology

@[simp, grind =] theorem linearizedMatrix_zero_one (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    linearizedMatrix L 0 1 = (L (0, 1)).1 := rfl

end Papers.arxiv_2606_23211
end
end
