@[expose] public section

open Filter Topology

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix

namespace CStarAlgebra

section GroupSchurMultipliers

variable {Γ : Type*} [Group Γ]

@[simp, grind =] lemma cutoffKernel_of_notMem (F : Finset Γ) (k : Γ → Γ → ℂ) {x y : Γ}
    (h : x * y⁻¹ ∉ F) : cutoffKernel F k x y = 0 := by classical simp [cutoffKernel, h]

end GroupSchurMultipliers
end CStarAlgebra
end
