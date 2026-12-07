public section

noncomputable section

namespace Papers.arxiv_2606_14019

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

theorem integrableOn_Ioo_rpow_neg_sub_one_mul_cdf_iff_lt (μ : Measure ℝ) {q c α : ℝ}
    (hq : 0 < q) (hc : 0 < c)
    (htend : Tendsto (fun t : ℝ ↦ cdf μ t / (c * t ^ α)) (𝓝[>] 0) (𝓝 1)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioo 0 1) ↔ q < α := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), cdf μ t / (c * t ^ α) ∈ Ioo (1 / 2 : ℝ) 2 :=
    htend (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  rw [← integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo μ zero_lt_one hq,
    integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo μ hr hq]
  have hLower : ∀ t ∈ Ioo (0 : ℝ) r,
      (c / 2) * t ^ (α - q - 1) ≤ t ^ (-q - 1) * cdf μ t := by
    intro t ht
    have hmem : cdf μ t / (c * t ^ α) ∈ Ioo (1 / 2 : ℝ) 2 := hsub ht
    have hct : 0 < c * t ^ α := mul_pos hc (Real.rpow_pos_of_pos ht.1 α)
    have hcdf_ge : (c / 2) * t ^ α ≤ cdf μ t := by
      have h1 := (lt_div_iff₀ hct).mp hmem.1
      linarith
    calc
      (c / 2) * t ^ (α - q - 1)
        = t ^ (-q - 1) * ((c / 2) * t ^ α) := by
          rw [show α - q - 1 = -q - 1 + α by ring, Real.rpow_add ht.1]
          ring
      _ ≤ t ^ (-q - 1) * cdf μ t :=
          mul_le_mul_of_nonneg_left hcdf_ge (Real.rpow_nonneg ht.1.le _)
  have hUpper : ∀ t ∈ Ioo (0 : ℝ) r,
      t ^ (-q - 1) * cdf μ t ≤ (2 * c) * t ^ (α - q - 1) := by
    intro t ht
    have hmem : cdf μ t / (c * t ^ α) ∈ Ioo (1 / 2 : ℝ) 2 := hsub ht
    have hct : 0 < c * t ^ α := mul_pos hc (Real.rpow_pos_of_pos ht.1 α)
    have hcdf_le : cdf μ t ≤ (2 * c) * t ^ α := by
      have h2 := (div_lt_iff₀ hct).mp hmem.2
      linarith
    calc
      t ^ (-q - 1) * cdf μ t
        ≤ t ^ (-q - 1) * ((2 * c) * t ^ α) :=
          mul_le_mul_of_nonneg_left hcdf_le (Real.rpow_nonneg ht.1.le _)
      _ = (2 * c) * t ^ (α - q - 1) := by
          rw [show α - q - 1 = -q - 1 + α by ring, Real.rpow_add ht.1]
          ring
  have hiff : IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioo 0 r) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (α - q - 1)) (Ioo 0 r) := by
    constructor
    · intro hint
      have hmono : IntegrableOn (fun t : ℝ ↦ (c / 2) * t ^ (α - q - 1)) (Ioo 0 r) := by
        refine hint.mono'
          ((measurable_id.pow_const (α - q - 1)).const_mul (c / 2)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hnn : 0 ≤ (c / 2) * t ^ (α - q - 1) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
        rw [Real.norm_of_nonneg hnn]
        exact hLower t ht
      have hc2 : IsUnit (c / 2) := isUnit_iff_ne_zero.mpr (by positivity)
      exact (integrable_const_mul_iff hc2 _).mp hmono
    · intro hint
      refine (hint.const_mul (2 * c)).mono'
        (((measurable_id.pow_const (-q - 1)).mul (monotone_cdf μ).measurable).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnn : 0 ≤ t ^ (-q - 1) * cdf μ t :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (cdf_nonneg μ t)
      rw [Real.norm_of_nonneg hnn]
      exact hUpper t ht
  rw [hiff, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2606_14019
end
end
