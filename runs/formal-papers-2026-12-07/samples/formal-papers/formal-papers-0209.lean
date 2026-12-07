public section

namespace Papers.arxiv_2405_11883

open scoped BigOperators Matrix Matrix.Norms.Frobenius

theorem gbcPathWeight_nonneg {S M Tp N : ℕ} (g : CollisionGraph S M Tp N)
    (Nc L : ℕ) (p : ∀ t : Fin Tp, Fin (g.Nt t)) (ε : ℝ) :
    0 ≤ gbcPathWeight g Nc L p ε :=
  Finset.sum_nonneg fun _ _ ↦ gbcEdgeWeight_nonneg g Nc L p ε _ _

end Papers.arxiv_2405_11883
end
