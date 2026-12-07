public section

namespace Papers.arxiv_2509_15963

section AlgebraicClosures

theorem integrable_scaleShiftProfile_iff {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (c : ℝ)
    (f : ℝ → ℝ) :
    MeasureTheory.Integrable (scaleShiftProfile A B c f) ↔ MeasureTheory.Integrable f := by
  have hmul : MeasureTheory.Integrable (scaleShiftProfile A B c f) ↔
      MeasureTheory.Integrable (fun x ↦ f ((x - c) / A)) :=
    ⟨fun h ↦ (h.const_mul B⁻¹).congr (Filter.Eventually.of_forall fun x ↦ by
      simp [scaleShiftProfile, inv_mul_cancel_left₀ hB]), fun h ↦ h.const_mul B⟩
  have hshift : MeasureTheory.Integrable (fun x ↦ f ((x - c) / A)) ↔
      MeasureTheory.Integrable (fun z ↦ f (z / A)) :=
    ⟨fun h ↦ by simpa [add_sub_cancel_right] using h.comp_add_right c,
      fun h ↦ h.comp_sub_right c⟩
  exact hmul.trans (hshift.trans (MeasureTheory.integrable_comp_div_iff f hA))

end AlgebraicClosures
end Papers.arxiv_2509_15963
end
