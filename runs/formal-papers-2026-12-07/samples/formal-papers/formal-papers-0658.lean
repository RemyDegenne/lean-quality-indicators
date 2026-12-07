public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real

open scoped Topology BigOperators

section DiracAlgebra

@[simp] theorem diracSlash_apply (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℝ) :
    diracSlash γ v = ∑ μ : Fin 4, (v μ : ℂ) • γ μ := by rfl

end DiracAlgebra
end Papers.arxiv_2401_10981
end
