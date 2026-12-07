public section

namespace Papers.arxiv_2606_09785

open Finset

section Bicliques

variable {V : Type*}

theorem IsBicliqueDecomposition.mapIso {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℬ : List (Biclique G)}
    (h : IsBicliqueDecomposition ℬ) (e : G ≃g H) :
    IsBicliqueDecomposition (ℬ.map (fun B ↦ B.mapIso e)) := by
  intro x y hxy
  rw [List.countP_map]
  have huv : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
  have hfun : (fun B : Biclique G ↦ decide ((B.mapIso e).CoversEdge x y)) =
      (fun B : Biclique G ↦ decide (B.CoversEdge (e.symm x) (e.symm y))) := by
    funext B
    have hiff : (B.mapIso e).CoversEdge x y ↔ B.CoversEdge (e.symm x) (e.symm y) := by
      simpa using B.coversEdge_mapIso_iff e (e.symm x) (e.symm y)
    exact decide_eq_decide.mpr hiff
  change ℬ.countP (fun B ↦ decide ((B.mapIso e).CoversEdge x y)) = 1
  rw [hfun]
  exact h huv

end Bicliques
end Papers.arxiv_2606_09785
end
