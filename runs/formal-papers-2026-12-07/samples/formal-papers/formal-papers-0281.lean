@[expose] public noncomputable section

open Filter Set Topology

open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2405_20360

open MeasureTheory

section NonRepresentability

theorem not_isRepresentable_crossSectionGerm : ¬ crossSectionGerm.IsRepresentable := by
  rw [MeasureGerm.isRepresentable_def]
  rintro ⟨g, hg⟩
  have hgR_m : Measurable fun p : I × I ↦ (g p).toReal :=
    (MeasureGerm.isRepresentedBy_def.mp hg).1.ereal_toReal
  let μProd : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hm₁ : MeasurableSet {p : I × I | (g p).toReal = (p.2 : ℝ)} :=
    measurableSet_eq_fun hgR_m (measurable_subtype_coe.comp measurable_snd)
  have hm₂ : MeasurableSet {p : I × I | (g p).toReal = (p.1 : ℝ)} :=
    measurableSet_eq_fun hgR_m (measurable_subtype_coe.comp measurable_fst)
  have hm_ne : MeasurableSet {p : I × I | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hae₁ : ∀ᵐ p : I × I ∂μProd, (g p).toReal = (p.2 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae hm₁).mpr <| ae_of_all _ fun x ↦
      (ae_vertical_of_isRepresentedBy_crossSectionGerm hg x).mono fun y hy ↦ by simp [hy]
  have hae₂ : ∀ᵐ p : I × I ∂μProd, (g p).toReal = (p.1 : ℝ) :=
    (Measure.ae_prod_iff_ae_ae hm₂).mpr <| (Measure.ae_ae_comm hm₂).mpr <| ae_of_all _ fun y ↦
      (ae_horizontal_of_isRepresentedBy_crossSectionGerm hg y).mono fun x hx ↦ by simp [hx]
  have hae_ne : ∀ᵐ p : I × I ∂μProd, p.1 ≠ p.2 :=
    (Measure.ae_prod_iff_ae_ae hm_ne).mpr <| ae_of_all _ fun x ↦
      (Measure.ae_ne volume x).mono fun y hy ↦ hy.symm
  have hae_false : ∀ᵐ _ : I × I ∂μProd, False := by
    filter_upwards [hae₁, hae₂, hae_ne] with p hp₁ hp₂ hp_ne
    exact hp_ne (Subtype.ext (hp₂.symm.trans hp₁))
  have hzero : μProd Set.univ = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, compl_empty] using hae_false
  have hone : μProd Set.univ = 1 := measure_univ
  exact one_ne_zero (hone.symm.trans hzero)

end NonRepresentability
end Papers.arxiv_2405_20360
end
