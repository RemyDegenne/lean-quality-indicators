@[expose] public section

open Matrix Set

open scoped InnerProductSpace

namespace Papers.arxiv_2502_02303

section IRNRefinement

variable {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]

theorem irnWeightedObj_min_eq_irnExactStep [DecidableEq m] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam : ℝ}
    (p tau : ℝ) (xPrev hStar : EuclideanSpace ℝ n)
    (hpd : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓
        LinearMap.ker ((irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) *
          L).toEuclideanLin) = ⊥) ∨
      (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥))
    (hmin : IsLeast
      (Set.range (irnRefinementObj A (b - A.toEuclideanLin xPrev)
        (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L xPrev lam))
      (irnRefinementObj A (b - A.toEuclideanLin xPrev)
        (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L xPrev lam hStar)) :
    xPrev + hStar = irnExactStep A b L lam p tau xPrev := by
  have hW : IsLeast (Set.range (irnWeightedObj A b
      (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam))
      (irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam
        (xPrev + hStar)) :=
    (isLeast_irnRefinementObj_iff A b _ L xPrev lam hStar).mp hmin
  rw [irnExactStep_def]
  exact (isMin_irnWeightedObj_iff A b
    (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L hpd (xPrev + hStar)).mp
    fun y ↦ hW.2 ⟨y, rfl⟩

end IRNRefinement
end Papers.arxiv_2502_02303
end
