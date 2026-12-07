namespace Papers.arxiv_2311_09801

public section

open SimpleGraph Cardinal

universe u

theorem strongEmb_mk_connectedComponent_eq {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : StrongEmb allGraphsCompPreserving G H) :
    #G.ConnectedComponent = #H.ConnectedComponent :=
  Cardinal.mk_congr (strongEmb_connectedComponentEquiv e)

end
end Papers.arxiv_2311_09801
