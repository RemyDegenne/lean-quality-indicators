public section

namespace Papers.arxiv_2210_02888

open PaperLib Set

open scoped Graph Sym2

theorem card_phi_two_two : (Phi 2 2).card = 10 := by
  rw [card_phi_eq_bisnomial, bisnomial_four_sub (k := 2) (i := 3) (by omega) (by omega)]

end Papers.arxiv_2210_02888
end
