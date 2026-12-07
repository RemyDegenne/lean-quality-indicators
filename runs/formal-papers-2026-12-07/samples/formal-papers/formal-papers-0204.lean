public section

namespace Papers.arxiv_2103_13632

open SimpleGraph TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

theorem darts_faceWalk_thetaSurfaceEmbedding_one {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (1 : Fin 3)).darts =
      List.ofFn (fun i : Fin n₁₂ ↦
        (⟨(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ),
          thetaGraph_adj_mid i⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart)) ++
      (List.ofFn (fun i : Fin n₁₁ ↦
        (⟨(thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ, thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc),
          (thetaGraph_adj_left i).symm⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart))).reverse :=
  (SurfaceEmbedding.darts_faceWalk (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂) (1 : Fin 3)).trans
    (list_ofFn_cycleDart (dFwdM n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdL n₁₁ n₁₂ n₂₂ i).symm))

end Papers.arxiv_2103_13632
end
