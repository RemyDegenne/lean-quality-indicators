public section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace InformationTheory

theorem diffEntropy_le_conv_right {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) :
    diffEntropy ν ≤ diffEntropy (μ ∗ ν) := by
  rcases eq_or_ne (diffEntropy ν) ⊥ with hbot | hν_bot
  · rw [hbot]; exact bot_le
  have hν_top : diffEntropy ν ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hν2
  have hμν2 : MemLp id 2 (μ ∗ ν) := memLp_id_two_conv hμ2 hν2
  have hμν_top : diffEntropy (μ ∗ ν) ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμν2
  let κ : Kernel ℝ ℝ := (Kernel.id ×ₖ Kernel.const ℝ ν).map fun p : ℝ × ℝ ↦ p.1 + p.2
  have hκ_mk : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_add
  have hκ_apply (x : ℝ) : κ x = ν.map (fun y ↦ y + x) := by
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
      Kernel.const_apply, Measure.dirac_prod,
      Measure.map_map measurable_add measurable_prodMk_left]
    congr 1; ext y; exact add_comm x y
  have hκ_comp : κ ∘ₘ μ = μ ∗ ν := by
    dsimp only [κ]
    rw [← Measure.map_comp μ _ measurable_add, ← Measure.compProd_eq_comp_prod,
      Measure.compProd_const]
    rfl
  set γ := gaussianReal 0 1
  let g : ℝ → ℝ := fun x ↦ -(diffEntropy ν).toReal +
    2⁻¹ * (∫ y, (x + y) ^ 2 ∂ν) + 2⁻¹ * Real.log (2 * Real.pi)
  have hkl_x (x : ℝ) : klDiv (κ x) γ = ENNReal.ofReal (g x) ∧ 0 ≤ g x := by
    have hkx2 : MemLp id 2 (κ x) := by
      rw [hκ_apply x,
        memLp_map_measure_iff aestronglyMeasurable_id (measurable_add_const x).aemeasurable]
      exact hν2.add (memLp_const x)
    have hbr := klDiv_gaussianReal_eq_neg_diffEntropy_add hkx2 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    simp only [sub_zero, NNReal.coe_one, mul_one] at hbr
    have hent_x : diffEntropy (κ x) = ((diffEntropy ν).toReal : EReal) := by
      rw [hκ_apply x, diffEntropy_map_add_const, EReal.coe_toReal hν_top hν_bot]
    have hsq_x : ∫ z, z ^ 2 ∂(κ x) = ∫ y, (x + y) ^ 2 ∂ν := by
      rw [hκ_apply x, integral_map (measurable_add_const x).aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [add_comm])
    rw [hent_x, hsq_x, ← EReal.coe_neg, ← EReal.coe_add] at hbr
    have hfin : klDiv (κ x) γ ≠ ∞ := fun ht ↦ by
      rw [ht, EReal.coe_ennreal_top] at hbr; exact EReal.top_ne_coe _ hbr
    rw [← EReal.coe_ennreal_toReal hfin, EReal.coe_eq_coe_iff] at hbr
    have hbr' : (klDiv (κ x) γ).toReal = g x := by dsimp only [g]; linarith
    exact ⟨by rw [← ENNReal.ofReal_toReal hfin, hbr'], hbr' ▸ ENNReal.toReal_nonneg⟩
  have hsum_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) (μ.prod ν) := by
    have hsq_conv : Integrable (fun z : ℝ ↦ z ^ 2) (μ ∗ ν) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hμν2
    rwa [Measure.conv, integrable_map_measure
      (continuous_pow 2).aestronglyMeasurable measurable_add.aemeasurable] at hsq_conv
  have hmid : Integrable (fun x ↦ ∫ y, (x + y) ^ 2 ∂ν) μ := hsum_sq.integral_prod_left
  have hg_int : Integrable g μ :=
    ((integrable_const _).add (hmid.const_mul 2⁻¹)).add (integrable_const _)
  have hg_integral : ∫ x, g x ∂μ = -(diffEntropy ν).toReal +
      2⁻¹ * (∫ z, z ^ 2 ∂(μ ∗ ν)) + 2⁻¹ * Real.log (2 * Real.pi) := by
    have hi12 := integral_add (f := fun _ : ℝ ↦ -(diffEntropy ν).toReal)
      (g := fun x : ℝ ↦ 2⁻¹ * ∫ y, (x + y) ^ 2 ∂ν) (integrable_const _) (hmid.const_mul 2⁻¹)
    have hi123 := integral_add
      (f := fun x : ℝ ↦ -(diffEntropy ν).toReal + 2⁻¹ * ∫ y, (x + y) ^ 2 ∂ν)
      (g := fun _ : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi))
      ((integrable_const _).add (hmid.const_mul 2⁻¹)) (integrable_const _)
    dsimp only [g] at hi12 hi123 ⊢
    rw [hi123, hi12, integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul, ← integral_prod _ hsum_sq, Measure.conv,
      integral_map measurable_add.aemeasurable (continuous_pow 2).aestronglyMeasurable]
  have hchain := channelMutualInfo_add_klDiv_comp μ κ γ
  have hkl_le : klDiv (μ ∗ ν) γ ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    have hle1 : klDiv (μ ∗ ν) γ ≤ ∫⁻ x, klDiv (κ x) γ ∂μ := by
      rw [← hκ_comp]; exact le_add_self.trans_eq hchain
    refine hle1.trans_eq ?_
    rw [lintegral_congr fun x ↦ (hkl_x x).1,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hkl_x x).2)]
  have hkl_fin : klDiv (μ ∗ ν) γ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hbr_conv := klDiv_gaussianReal_eq_neg_diffEntropy_add hμν2 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  simp only [sub_zero, NNReal.coe_one, mul_one] at hbr_conv
  have hμν_bot : diffEntropy (μ ∗ ν) ≠ ⊥ := fun hb ↦ by
    rw [hb, EReal.neg_bot, EReal.top_add_coe] at hbr_conv
    exact hkl_fin (EReal.coe_ennreal_eq_top_iff.mp hbr_conv)
  rw [← EReal.coe_toReal hμν_top hμν_bot, ← EReal.coe_neg, ← EReal.coe_add,
    ← EReal.coe_ennreal_toReal hkl_fin, EReal.coe_eq_coe_iff] at hbr_conv
  have htoReal_le : (klDiv (μ ∗ ν) γ).toReal ≤ ∫ x, g x ∂μ :=
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun x ↦ (hkl_x x).2) hkl_le
  rw [hg_integral] at htoReal_le
  rw [← EReal.coe_toReal hν_top hν_bot, ← EReal.coe_toReal hμν_top hμν_bot, EReal.coe_le_coe_iff]
  linarith

end InformationTheory
end
