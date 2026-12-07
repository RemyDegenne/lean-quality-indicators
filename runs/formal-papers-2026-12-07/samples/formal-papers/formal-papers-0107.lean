public section

namespace Papers.arxiv_2410_16758

open Polynomial YoungDiagram TauCeti

open scoped BigOperators Polynomial

theorem existsUnique_rasalaPoly (μ : YoungDiagram) :
    ∃! p : ℚ[X], ∃ N : ℕ, ∀ (n : ℕ) (hn : μ.card + μ.rowLen 0 ≤ n), N ≤ n →
      p.eval (n : ℚ) = (standardCount (μ.consRow (n - μ.card) (by omega)) : ℚ) :=
  ⟨rasalaPoly μ, ⟨μ.card + μ.rowLen 0, fun _ hn _ ↦ eval_natCast_rasalaPoly μ hn⟩,
    fun _ hp ↦ eq_rasalaPoly_of_exists_nat_forall_ge_eval_eq hp⟩

end Papers.arxiv_2410_16758
end
