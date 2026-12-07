public section

open scoped Matrix Kronecker Pointwise

namespace Papers.arxiv_2407_14992

section BurerCones

variable {m n : ℕ}

theorem homogKroneckerRLTTwo_eq_kroneckerRLTTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z = kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z) := by
  have hA : homogArrowMap c₁ r₁ Z = ballArrow (projx Z) c₁ r₁ := by
    simp [homogArrowMap, ballArrow, hZ]
  have hH : (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z) = kronBlockH c₁ r₁ c₂ (projX Z) (projx Z) := by
    ext j p q; simp [homogKronBlockMap, kronBlockH, hZ]
  rw [homogKroneckerRLTTwo, LinearMap.coe_mk, AddHom.coe_mk, kroneckerRLTTwo, hA, hH]

end BurerCones
end Papers.arxiv_2407_14992
end
