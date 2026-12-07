@[expose] public section

namespace Papers.arxiv_2211_09465

namespace AffinePlaneCurve

section RichCurvePointsAPI

variable {F : Type*} [Field F] [Fintype F]

theorem richCurvePoints_mono_left {L₁ L₂ : Finset (AffinePlaneCurve F)} {t : ℕ} (hL : L₁ ⊆ L₂) :
    richCurvePoints L₁ t ⊆ richCurvePoints L₂ t := by
  classical
  intro _ hq
  exact mem_richCurvePoints_iff.mpr
    ((mem_richCurvePoints_iff.mp hq).trans (Finset.card_le_card (Finset.filter_subset_filter _ hL)))

end RichCurvePointsAPI
end AffinePlaneCurve
end Papers.arxiv_2211_09465
end
