public section

noncomputable section

open MeasureTheory ProbabilityTheory Statistics PaperLib.Statistics Finset

open scoped ENNReal NNReal

namespace Papers.arxiv_2107_10766

section Erratum5

theorem erratum5_repaired_exceedance {Ω ι : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Fin n → ι → ℝ} (hU : AEMeasurable U P) (I : Finset ι) (k : ℕ)
    {α γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hαγ : α + γ < 1)
    (hkol : P.real {ω | (⨆ y : ℝ,
      |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
        (bootstrapSampleLaw (Fin n) (U ω)).real
          {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) <
      γ}ᶜ ≤ δ) :
    P.real {ω | bootstrapCriticalValue n α k (U ω) I <
      descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k} ≤ α + γ + δ := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hempty : {ω | (⨆ y : ℝ,
        |P.real {ω' | descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k < y} -
          (bootstrapSampleLaw (Fin n) (U ω)).real
            {uStar | descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k < y}|) <
        0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hbdd := bddAbove_abs_sub_prob P (bootstrapSampleLaw (Fin n) (U ω))
        (fun ω' ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω') j.1) k)
        (fun uStar ↦ descOrderStat (fun j : I ↦ bootstrapTestStat n (U ω) uStar j.1) k)
      exact (abs_nonneg _).trans (le_ciSup hbdd 0)
    rw [hempty, Set.compl_empty, probReal_univ] at hkol
    exact measureReal_le_one.trans (by linarith)
  · let S : Ω → ℝ := fun ω ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k
    let q : ℝ := (P.map S).quantile (1 - α - γ)
    have hS_aem : AEMeasurable S P :=
      ((measurable_descOrderStat_subtype I k).comp (measurable_sampleTestStat n)).comp_aemeasurable
        hU
    have hq_tail : P.real {ω | q < S ω} ≤ α + γ := by
      have hpre : {ω | q < S ω} = S ⁻¹' Set.Ioi q := rfl
      rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_aem measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf]
      have hle : 1 - α - γ ≤ cdf (P.map S) q := Measure.le_cdf_quantile (P.map S) (by linarith)
      linarith
    have hq_dev : P.real {ω | bootstrapCriticalValue n α k (U ω) I < q} ≤ δ :=
      erratum5_repaired_quantile hU I k hα hαγ hkol
    have hsub : {ω | bootstrapCriticalValue n α k (U ω) I < S ω} ⊆
        {ω | bootstrapCriticalValue n α k (U ω) I < q} ∪ {ω | q < S ω} := by
      intro ω hω
      rcases lt_or_ge (bootstrapCriticalValue n α k (U ω) I) q with hc | hc
      · exact Or.inl hc
      · exact Or.inr (hc.trans_lt hω)
    calc P.real {ω | bootstrapCriticalValue n α k (U ω) I < S ω}
        ≤ P.real ({ω | bootstrapCriticalValue n α k (U ω) I < q} ∪ {ω | q < S ω}) :=
          measureReal_mono hsub
      _ ≤ P.real {ω | bootstrapCriticalValue n α k (U ω) I < q} + P.real {ω | q < S ω} :=
          measureReal_union_le _ _
      _ ≤ δ + (α + γ) := add_le_add hq_dev hq_tail
      _ = α + γ + δ := by ring

end Erratum5
end Papers.arxiv_2107_10766
end
end
