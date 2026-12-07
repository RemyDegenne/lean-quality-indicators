public section

namespace Papers.arxiv_2407_17207

open Cslib.Algorithms.Lean.TSP

theorem brachistochroneSegment_dist {Δx s : ℝ} (hΔx : 0 ≤ Δx) (hs : Δx ≤ s) :
    Real.sqrt ((brachistochroneSegment Δx s).1 ^ 2 + (brachistochroneSegment Δx s).2 ^ 2) = s := by
  have hnonneg : 0 ≤ s ^ 2 - Δx ^ 2 := by nlinarith
  have hs0 : 0 ≤ s := le_trans hΔx hs
  rw [brachistochroneSegment_fst, brachistochroneSegment_snd, Real.sq_sqrt hnonneg,
    add_sub_cancel]
  exact Real.sqrt_sq hs0

end Papers.arxiv_2407_17207
end
