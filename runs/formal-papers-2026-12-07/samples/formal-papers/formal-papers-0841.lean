public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

namespace Hypergraph

open _root_.Hypergraph

section HyperstarDefs

variable {V W : Type*}

theorem Iso.isHyperstar {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsHyperstar G) : IsHyperstar H := by
  rcases hG with ⟨n, hn, k, hk, ⟨ψ⟩⟩
  exact ⟨n, hn, k, hk, ⟨φ.symm.trans ψ⟩⟩

end HyperstarDefs
end Hypergraph
end Papers.arxiv_2106_07042
end
