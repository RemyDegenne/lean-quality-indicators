public section

namespace Papers.arxiv_2005_00348

open scoped Nat

theorem iteratedTermirial_zero_eq_choose_one (n : ℕ) :
    iteratedTermirial 0 n = n.choose 1 := by
  rw [iteratedTermirial_zero, Nat.choose_one_right]

end Papers.arxiv_2005_00348
end
