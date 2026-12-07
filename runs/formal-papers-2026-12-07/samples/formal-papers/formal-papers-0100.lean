public section

namespace Papers.arxiv_2112_14391

open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace

theorem isUnitSteering_iff {n : Type*} [Fintype n] {a : n → ℂ} :
    IsUnitSteering a ↔ vecNormSq a = 1 := by rfl

end Papers.arxiv_2112_14391
end
