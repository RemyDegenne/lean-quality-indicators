public section

namespace Papers.arxiv_2412_01022

theorem isWeaklyMConvexClosed_one_imp_semiconvex {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexClosed 1 E) : IsWeaklyMSemiconvexClosed 1 E := by
  rcases hE with ⟨hclosed, G, happrox, hG⟩
  exact ⟨hclosed, G, happrox, fun k ↦ isWeaklyMConvexOpen_one_imp_semiconvex (hG k)⟩

end Papers.arxiv_2412_01022
end
