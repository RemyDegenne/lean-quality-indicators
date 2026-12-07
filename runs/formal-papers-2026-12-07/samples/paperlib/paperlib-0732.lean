public section

open Filter Topology

open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace PaperLib.DominatedSplitting

local notation "Vec2ℂ" => EuclideanSpace ℂ (Fin 2)

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

local notation "CP1" => ℙ ℂ (EuclideanSpace ℂ (Fin 2))

local notation "op2" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

@[simp, grind =] lemma euclidVec_zero (z₁ z₂ : ℂ) : euclidVec z₁ z₂ 0 = z₁ := by rfl

end PaperLib.DominatedSplitting
end
