public section

open scoped BigOperators ZMod

namespace Papers.arxiv_2608_06335

section PQRConstruction

theorem invFourierTransform_pqrVecV_eq_fourierTransform (p q r : ℕ) [NeZero (p * q * r)] :
    invFourierTransform (pqrVecV p q r) = fourierTransform (pqrVecV p q r) := by
  rw [pqrVecV_def, pqrSetC_def, invFourierTransform_setIndicator_divisorSubgroup ⟨r, rfl⟩,
    fourierTransform_setIndicator_divisorSubgroup ⟨r, rfl⟩]

end PQRConstruction
end Papers.arxiv_2608_06335
end
