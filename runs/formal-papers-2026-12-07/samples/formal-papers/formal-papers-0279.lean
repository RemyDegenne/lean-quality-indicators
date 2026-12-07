@[expose] public section

namespace Papers.arxiv_2308_02684

theorem intro_hummers_principle (n : ℕ) {g : SignedPerm (2 * n)} (hg : g ∈ catoSubgroup n) :
    (Finset.univ.filter (fun i : Fin (2 * n) ↦
        Even (i.val + 1) ∧ (shuffleDeck (initDeck (2 * n)) g i).2 = true)).card =
      (Finset.univ.filter (fun i : Fin (2 * n) ↦
        Odd (i.val + 1) ∧ (shuffleDeck (initDeck (2 * n)) g i).2 = true)).card := by
  simpa [shuffleDeck_initDeck] using hummer_principle n hg

end Papers.arxiv_2308_02684
end
