@[expose] public section

noncomputable section

namespace PaperLib.NumberTheory.Cyclotomic.Catalan.StickelbergerAnnihilation

open scoped BigOperators

lemma galPow_one (p : ℕ) [NeZero p] {K : Type*} [Field K] [Algebra ℚ K]
    (σ : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) (x : K) :
    galPow p σ x 1 = x := by
  simpa [sigma_one] using galPow_single p σ x 1

end PaperLib.NumberTheory.Cyclotomic.Catalan.StickelbergerAnnihilation
end
end
