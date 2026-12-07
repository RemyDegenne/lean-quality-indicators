public section

noncomputable section

open MeasureTheory Filter

open scoped SchwartzMap FourierTransform

namespace PaperLib.HarmonicAnalysis

theorem eLpNorm_heatWalkAvgStepErr_le {d : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d × Fin d)))
    {p : ENNReal} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {N k : ℕ}, 0 < T → 1 ≤ N → k < N →
      ∀ ω : RademacherSpace N d,
        eLpNorm (fun x ↦ heatWalkAvgStepErr F T N k x ω) p
            (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (C * (T / N) ^ 2) := by
  obtain ⟨C, hC_nn, hC⟩ := heatExt_expected_step_error F hp
  refine ⟨C, hC_nn, ?_⟩
  intro T N k hT hN hk ω
  set h : ℝ := T / N
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos hT hN0
  have ht : h ≤ T - (k : ℝ) * h := by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hkh : ((k + 1 : ℕ) : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right hk1 hh.le).trans_eq (by dsimp [h]; field_simp [hN0.ne'])
    push_cast at hkh; linarith
  have heq : (fun x ↦ heatWalkAvgStepErr F T N k x ω) =
      (fun y ↦ ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
          heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
        heatExt F (T - (k : ℝ) * h) y) ∘
      (fun x ↦ x + rademacherWalk N d (Real.sqrt (2 * h)) k ω) := by
    funext x; rw [Function.comp_apply, heatWalkAvgStepErr_apply]
    dsimp only [h]
    have ht' : T - ((k + 1 : ℕ) : ℝ) * (T / N) = T - (k : ℝ) * (T / N) - (T / N) := by
      push_cast; ring
    rw [ht']
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((2 : ℝ) ^ d)⁻¹ • ∑ s : Fin d → Bool,
            heatExt F (T - (k : ℝ) * h - h) (y + Real.sqrt (2 * h) • signVec s) -
          heatExt F (T - (k : ℝ) * h) y)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine AEStronglyMeasurable.sub ?_ ?_
    · refine (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d → Bool))
        (f := fun s y ↦ heatExt F (T - (k : ℝ) * (T / N) - (T / N))
          (y + Real.sqrt (2 * h) • signVec s))
        fun s _ ↦ ?_).const_smul ((2 : ℝ) ^ d)⁻¹
      exact ((continuousOn_heatExt F).comp_continuous
        (Continuous.prodMk (continuous_const (y := T - (k : ℝ) * (T / N) - (T / N)))
          (continuous_id.add continuous_const))
        (fun y ↦ ⟨Set.mem_Ici.mpr (by dsimp [h] at hh ht ⊢; linarith),
          Set.mem_univ _⟩)).aestronglyMeasurable
    · exact ((continuousOn_heatExt F).comp_continuous
        (Continuous.prodMk (continuous_const (y := T - (k : ℝ) * (T / N))) continuous_id)
        (fun y ↦ ⟨Set.mem_Ici.mpr (by dsimp [h] at hh ht ⊢; linarith),
          Set.mem_univ _⟩)).aestronglyMeasurable
  rw [heq, eLpNorm_comp_measurePreserving hmeas (measurePreserving_add_right volume _)]
  exact hC hh ht

end PaperLib.HarmonicAnalysis
end
end
