public section

namespace Papers.arxiv_2302_05171

open Cslib

@[simp]
theorem concat3_split3Equiv {n m k : ℕ} (w : BitString (n + m + k)) :
    concat3 (split3Equiv n m k w).1 (split3Equiv n m k w).2.1 (split3Equiv n m k w).2.2 = w := by
  exact (split3Equiv n m k).symm_apply_apply w

end Papers.arxiv_2302_05171
end
