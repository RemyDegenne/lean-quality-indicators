public section

namespace Papers.arxiv_2511_23341

open Finset Filter

lemma delta_lt_degree_of_targetBlock_lt {r n D : ℕ} {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {v : V}
    (hk : (targetBlock r n D H v).1 + 1 < numBlocks n D) :
    delta n D ((targetBlock r n D H v).1 + 1) < (H.degree v : ℝ) := by
  classical
  unfold targetBlock at hk ⊢
  dsimp only at hk ⊢
  split_ifs at hk ⊢ with hS
  · exact (mem_filter.mp (min'_mem _ hS)).2
  · dsimp only at hk; have := one_le_numBlocks n D; omega

end Papers.arxiv_2511_23341
end
