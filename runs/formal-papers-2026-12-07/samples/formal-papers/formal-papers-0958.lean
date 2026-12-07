public section

namespace Papers.arxiv_2210_07754

open Finset Function Set TauCeti

section ListRecovery

theorem listRecBallReal_eq_listRecBall_natFloor {n q ℓ : ℕ}
    (Y : Fin n → {S : Finset (Fin q) // S.card = ℓ}) {r : ℝ} (hr : 0 ≤ r) :
    listRecBallReal Y r = listRecBall Y ⌊r⌋₊ := by
  ext x; rw [mem_listRecBallReal, mem_listRecBall, Nat.le_floor_iff hr]

end ListRecovery
end Papers.arxiv_2210_07754
end
