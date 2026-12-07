@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset Function Relation

theorem configElem_surjective {n : ℕ} {I : Interaction (Fin n)} (hI : I.IsExchangeable)
    {X : Type*} [Fintype X] [Nonempty X] (a : interactionSemigroup I)
    (ha : Multiplicative.toAdd (interactionLen I a) = Fintype.card X) :
    ∃ η : X → Fin n, configElem I η = a := by
  induction a using PresentedSemigroup.inductionOn with | h w =>
  rw [toAdd_interactionLen_mk, ← FreeSemigroup.length_toList] at ha
  let e : X ≃ Fin w.toList.length := (Fintype.equivFin X).trans (finCongr ha.symm)
  refine ⟨fun x ↦ w.toList.get (e x), mk_eq_of_count_eq hI fun c ↦ ?_⟩
  rw [toList_configWord, count_configList, card_filter_comp_equiv e w.toList.get c]
  conv_rhs => rw [← List.ofFn_get w.toList]
  rw [List.count_eq_countP, List.countP_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ (beq_iff_eq ..).symm)

end Papers.arxiv_2410_11292
end
