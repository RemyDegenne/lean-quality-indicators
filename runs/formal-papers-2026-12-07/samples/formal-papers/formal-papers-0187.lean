public section

noncomputable section

open Matrix Complex

open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2507_15534

local notation:max "Mat " n:max => Matrix (Fin n) (Fin n) ℂ

local notation "Euc4" => EuclideanSpace ℂ (Fin 4)

section PropertiesQ2

@[simp, grind =] theorem genMatQ2Fst_apply_zero_one (q : ℝ) (β : ℝ) (δ : ℂ) :
    genMatQ2Fst q β δ 0 1 = ((1 + β : ℝ) : ℂ) := by rfl

end PropertiesQ2
end Papers.arxiv_2507_15534
end
end
