public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

namespace SparseBVTree

theorem ensureCapacityM_time_le {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : RootValid m l t) (pos : ℕ) :
    (ensureCapacityM t pos).time ≤ (m + 1) * t.height + 1 := by
  unfold ensureCapacityM
  simp only [TimeM.time_bind, TimeM.time_tick]
  by_cases hle : pos ≤ t.bitLen
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    have := addTrailingZerosM_time_le hm h (pos - t.bitLen); omega

end SparseBVTree
end Papers.arxiv_2308_11734
end
