noncomputable section

open Metric

namespace TauCeti.RiemannSurface

namespace TreePt

variable {G : MetricGraph} {v₀ : G.V}

public theorem deckAct_edge_cases (g : List G.D) (hg_w : G.IsWalkFrom v₀ g)
    (hg_c : G.walkTgt v₀ g = v₀) (w : ReducedWalk G v₀) (d : G.D)
    (hsrc : G.src d = w.tgt) (hred : G.IsReduced (w.darts ++ [d]))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < G.len d) :
    (∃ (w' : ReducedWalk G v₀) (hs' : G.src d = w'.tgt) (hr' : G.IsReduced (w'.darts ++ [d])),
      (edge w d hsrc hred t ht0 ht1).deckAct g hg_w hg_c = edge w' d hs' hr' t ht0 ht1) ∨
    (∃ (w' : ReducedWalk G v₀) (hs' : G.src (G.rev d) = w'.tgt)
      (hr' : G.IsReduced (w'.darts ++ [G.rev d]))
      (h0' : 0 < G.len d - t) (h1' : G.len d - t < G.len (G.rev d)),
      (edge w d hsrc hred t ht0 ht1).deckAct g hg_w hg_c =
        edge w' (G.rev d) hs' hr' (G.len d - t) h0' h1') := by
  by_cases ha : (w.deckVtx g hg_w hg_c).darts.getLast? ≠ some (G.rev d)
  · left
    refine ⟨w.deckVtx g hg_w hg_c, by rw [ReducedWalk.tgt_deckVtx]; exact hsrc,
      (G.isReduced_append_singleton_iff (w.deckVtx g hg_w hg_c).reduced).mpr ha, ?_⟩
    simp only [deckAct, dite_eq_left ha]
  · right
    have hb_eq := deckVtx_snoc_append_rev g hg_w hg_c w d hsrc hred (not_not.mp ha)
    refine ⟨(w.snoc d hsrc hred).deckVtx g hg_w hg_c,
      by rw [G.src_rev, ReducedWalk.tgt_deckVtx, ReducedWalk.snoc_tgt],
      hb_eq.symm ▸ (w.deckVtx g hg_w hg_c).reduced,
      by linarith, by rw [G.len_rev]; linarith, ?_⟩
    simp only [deckAct, dite_eq_right ha]

end TreePt
end TauCeti.RiemannSurface
end
