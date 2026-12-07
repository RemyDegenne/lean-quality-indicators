@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset Matrix

open scoped ENNReal NNReal Topology

section OptimalSwitching

theorem switchingAsymptoticGain_erratum :
    let Q : ℝ := 2
    let c : ℝ := 1 / 2
    let c0 : ℝ := 1 / 2
    let omittedFormula : ℝ := c0 / (1 + c)
    IsLinearMeanFieldSetup (scalarLinearFeatureMeasure c0)
        (Matrix.of fun _ _ : Fin 1 ↦ c) (Matrix.of fun _ _ : Fin 1 ↦ c0) id ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
          Q * |periodicMkvSeq c c0 1 s - periodicMkvSeq c c0 1 (s - 1)|)
        atTop (𝓝 (2 / 3)) ∧
      switchingAsymptoticGain Q c c0 1 = 2 / 3 ∧
      omittedFormula = 1 / 3 ∧
      switchingAsymptoticGain Q c c0 1 ≠ omittedFormula := by
  intro Q c c0 omittedFormula
  have hlin := isLinearMeanFieldSetup_scalarLinearFeatureMeasure (c := c) (c0 := c0)
    (by norm_num) (by norm_num) (by norm_num)
  have hv1 : switchingAsymptoticGain Q c c0 1 = 2 / 3 := by
    norm_num [switchingAsymptoticGain, Q, c, c0]
  have htend := tendsto_cesaro_switching_gain Q (c := c) (c0 := c0)
    (by norm_num) (by norm_num) (by norm_num) (T := 1) le_rfl
  rw [hv1] at htend
  have homit : omittedFormula = 1 / 3 := by norm_num [omittedFormula, c, c0]
  exact ⟨hlin, htend, hv1, homit, by rw [hv1, homit]; norm_num⟩

end OptimalSwitching
end Papers.arxiv_2306_16553
end
end
