public section

namespace Papers.arxiv_2411_10043

open Set

theorem cross2D_swap (a b c : ℂ) : cross2D a c b = -cross2D a b c := by
  unfold cross2D
  ring

end Papers.arxiv_2411_10043
end
