public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability

open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

section GronwallStability

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
  {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}

theorem IsMultiItoProcess.indist_zero_of_coeff_sq_le
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (hX₀ : X₀ =ᵐ[P] 0)
    (hcoeff : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T,
      (∫ ω, (a s ω) ^ 2 ∂P) + ∑ j : ι, (∫ ω, (b j s ω) ^ 2 ∂P) ≤
        C * ∫ ω, (X s ω) ^ 2 ∂P) :
    X ≡ᵐ[P] 0 := by
  refine (indist_iff_forall_ae_eq (Y := 0) hX.ae_continuous_X
    (.of_forall fun _ ↦ continuous_const)).mpr fun t ↦ ?_
  obtain ⟨C, hC, hC_le⟩ := hcoeff t
  have hle := hX.integral_sq_sSup_abs_le_of_zero_ae_eq hW_cont hX₀ hC (T := t) (ε := 0)
    (fun _ _ ↦ le_rfl) (integrable_zero _ _ _)
    (fun s hs ↦ by simpa only [Pi.zero_apply, zero_add] using hC_le s hs)
  dsimp only at hle
  simp only [Pi.zero_apply, integral_zero, mul_zero] at hle
  have hXt_le : ∫ ω, (X t ω) ^ 2 ∂P ≤
      ∫ ω, (sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 t)) ^ 2 ∂P :=
    integral_mono_ae (hX.memLp_X t).integrable_sq (hX.memLp_sSup_abs_Icc hW_cont t).integrable_sq
      (hX.ae_continuous_X.mono fun ω hω ↦ by
        dsimp only; rw [← sq_abs (X t ω)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩) 2)
  have hsq0 : ∫ ω, (X t ω) ^ 2 ∂P = 0 :=
    le_antisymm (hXt_le.trans hle) (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hX.memLp_X t).integrable_sq).mp hsq0] with ω hω
  exact sq_eq_zero_iff.mp hω

end GronwallStability
end ProbabilityTheory
end
end
