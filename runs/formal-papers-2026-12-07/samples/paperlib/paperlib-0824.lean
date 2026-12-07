public section

namespace SimpleGraph

open Complex Function Set Topology

open scoped unitInterval

section PachTothProof

variable {V : Type*}

theorem sum_ncard_halfEdgeSetInFace_le_of_bounded [Finite V] {G H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {k : ℕ}
    (hk : k ≤ 4) (hD : G.IsKPlaneDrawing ν γ k)
    (hMax : G.IsMaxPlanarDrawingSubgraph H ν γ) (hConn : H.Connected)
    (ℱ : Finset (ConnectedComponents ↥(planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h)))ᶜ))
    (hbdd : ∀ f ∈ ℱ, Bornology.IsBounded
      (faceSet (planarDrawingSet H ν (fun _ _ h ↦ γ (hMax.le h))) f)) :
    ∑ f ∈ ℱ, (halfEdgeSetInFace G H hMax.le γ f).ncard ≤
      ∑ f ∈ ℱ, (k * (faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f - 2) +
        faceBoundarySides H ν (fun _ _ h ↦ γ (hMax.le h)) f - 3) :=
  Finset.sum_le_sum fun f hf ↦ pach_toth_face_halfEdge_le hk hD hMax hConn f (hbdd f hf)

end PachTothProof
end SimpleGraph
end
