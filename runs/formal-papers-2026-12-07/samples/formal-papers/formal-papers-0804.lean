public section

namespace Papers.arxiv_1008_4254

section TanhHalf

open Real

theorem tanhHalf_lt_one : tanhHalf < 1 := by
  rw [tanhHalf_eq_tanh]
  exact tanh_lt_one (1 / 2)

end TanhHalf
end Papers.arxiv_1008_4254
end
