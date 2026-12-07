public section

noncomputable section

open Finset Function SimpleGraph

namespace FlagAlgebra

section Densities

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

lemma subflagDensity_of_card_eq {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) (hcard : Fintype.card U = Fintype.card V) :
    subflagDensity F G = by classical exact if F.IsIso G then 1 else 0 := by
  classical
  unfold subflagDensity subflagCount
  rw [hcard, Nat.choose_self, Nat.cast_one, div_one,
    show G.unlabeled.powersetCard (Fintype.card V - k) = {G.unlabeled} by
      rw [← G.card_unlabeled, Finset.powersetCard_self], Finset.filter_singleton]
  have hiff : F.Matches G G.unlabeled ↔ F.IsIso G := by
    rw [F.matches_iff_of_subset (Finset.Subset.refl _)]
    exact ⟨fun h ↦ h.trans ⟨G.induceUnlabeledIso⟩, fun h ↦ h.trans ⟨G.induceUnlabeledIso.symm⟩⟩
  by_cases h : F.IsIso G <;> simp [h, hiff]

end Densities
end FlagAlgebra
end
end
