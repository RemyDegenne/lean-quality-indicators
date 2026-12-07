public section

namespace Papers.arxiv_2506_03526

open scoped Matrix Matrix.Norms.Frobenius

section NormsAndAugmented

@[simp, grind =]
theorem augCurveVec_inr {m k : Type*} (q : m → ℝ) (i : k) :
    augCurveVec (k := k) q (Sum.inr i) = 0 := by rfl

end NormsAndAugmented
end Papers.arxiv_2506_03526
end
