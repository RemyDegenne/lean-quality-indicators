public section

namespace Papers.arxiv_2507_15733

theorem eq_msoQ (q : Fin msoTPDS.numStates) : q = msoQ :=
  Fin.ext (by have := q.isLt; change q.val < 1 at this; change q.val = 0; omega)

end Papers.arxiv_2507_15733
end
