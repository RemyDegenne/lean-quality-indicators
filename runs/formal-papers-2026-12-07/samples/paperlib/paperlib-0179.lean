public section

namespace PaperLib

open _root_.Order (maximalElements mem_maximalElements_iff)

open PaperLib.Order

namespace Order

namespace InfBooleanPoset

open scoped PaperLib.Order.InfBooleanPoset

theorem lowerBounds_witnessX_witnessY_compl :
    lowerBounds ({witnessX, witnessYᶜ} : Set InfBooleanPoset) = {⊥} := by
  ext t
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, le_iff, witnessX_val, witnessY_compl_val]
  rw [Subtype.ext_iff, bot_val]
  refine ⟨fun ⟨ht1, ht2⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_,
    fun h ↦ by rw [h]; exact ⟨Set.empty_subset _, Set.empty_subset _⟩⟩
  have h1 := Set.mem_singleton_iff.mp (ht1 hz)
  have h2 := Set.mem_singleton_iff.mp (ht2 hz)
  exact Bool.false_ne_true (Sum.inr.inj (h2.symm.trans h1))

end InfBooleanPoset
end Order
end PaperLib
end
