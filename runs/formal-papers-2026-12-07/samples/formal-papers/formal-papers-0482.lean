@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section SoundnessExtraRules

namespace CompatibleRoughContext

variable {ObjLbl FeatLbl : Type u} {A X : Type v} {PropVar : Type w}

theorem validOn_swSdfi (G : CompatibleRoughContext A X)
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} {b a : ObjLbl} {x : FeatLbl}
    {φ : Formula PropVar} (hFresh : Sequent.ObjFresh b Γ Δ) (hba : b ≠ a)
    (hPrem : Sequent.ValidOn G.toEnrichedContext
      (SeqItem.eAtom b a ::ₘ Γ) (.objForm b φ ::ₘ Δ)) :
    Sequent.ValidOn G.toEnrichedContext
      (.featForm x φ ::ₘ Γ) (SeqItem.sBlackDiaAtom x a ::ₘ Δ) := by
  classical
  refine Sequent.validOn_cons_right_of_imp fun V α χ hΓ hΔ ↦ ?_
  rw [Multiset.forall_mem_cons] at hΓ
  rw [SeqItem.sat_sBlackDiaAtom_iff, G.strictBlackDia_iff, G.strictBox_iff]
  intro b₀ hb₀
  have hE : (SeqItem.eAtom b a).Sat G.toEnrichedContext V (Function.update α b b₀) χ := by
    rw [SeqItem.sat_eAtom_iff, Function.update_self, Function.update_of_ne hba.symm]
    exact G.equivE.symm hb₀
  have hObj := hPrem.forall_obj_imp hFresh hΓ.2 hΔ b₀ hE
  rw [SeqItem.sat_objForm_iff, Function.update_self] at hObj
  exact (G.toEnrichedContext.eval V φ).rel_extent_intent hObj (SeqItem.sat_featForm_iff.mp hΓ.1)

end CompatibleRoughContext
end SoundnessExtraRules
end Papers.arxiv_2401_10143
end
