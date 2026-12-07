public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph

open scoped BigOperators

theorem esMatrix_starGraph {n : ℕ} (hn : 1 ≤ n) :
    esMatrix (starGraph (⟨0, hn⟩ : Fin n)) =
      Real.sqrt ((n : ℝ) ^ 2 - (n : ℝ) + 1) • (starGraph (⟨0, hn⟩ : Fin n)).adjMatrix ℝ := by
  refine esMatrix_eq_smul_adjMatrix_of_const fun u v huv ↦ ?_
  rw [starGraph_adj] at huv
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hcenter : (starGraph (⟨0, hn⟩ : Fin n)).degree ⟨0, hn⟩ = n - 1 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  rcases huv.2 with rfl | rfl
  · rw [hcenter, degree_starGraph_of_ne_center huv.1.symm, eulerSomborWeight_def, hcast]
    congr 1; ring
  · rw [degree_starGraph_of_ne_center huv.1, hcenter, eulerSomborWeight_def, hcast]
    congr 1; ring

end Papers.arxiv_2502_08304
end
