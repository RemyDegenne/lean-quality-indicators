public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

theorem fsR_succ (L t : ℕ) : fsR L (t + 1) = fsB L * fsR L t := by
  unfold fsR; ring

end Papers.arxiv_2110_13012
end
