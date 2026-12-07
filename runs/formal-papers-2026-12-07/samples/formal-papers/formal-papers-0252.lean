public section

open Real Set

namespace Papers.arxiv_2309_03986

namespace QueryTree

variable {Q Q' α β : Type*}

theorem mapQuery_expectedTotalQueries (f : Q → Q') (T : QueryTree Q α) (ν : Q' → ℝ) :
    (T.mapQuery f).expectedTotalQueries ν = T.expectedTotalQueries (ν ∘ f) := by
  induction T with
  | leaf b => simp
  | node q onF onT ihF ihT =>
    simp only [mapQuery_node, expectedTotalQueries_node, ihF, ihT, Function.comp_apply]

end QueryTree
end Papers.arxiv_2309_03986
end
