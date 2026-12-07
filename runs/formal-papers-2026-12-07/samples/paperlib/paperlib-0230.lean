@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Witnesses

theorem postUpperLowerHitTime_tent_witness :
    postUpperLowerHitTime (fun (t : ℝ≥0) (b : Bool) ↦ if b then 1 - |(t : ℝ) - 1| else 0)
        0 1 0 true = ((2 : ℝ≥0) : WithTop ℝ≥0) ∧
      postUpperLowerHitTime (fun (t : ℝ≥0) (b : Bool) ↦ if b then 1 - |(t : ℝ) - 1| else 0)
        0 1 0 false = ⊤ := by
  let W : ℝ≥0 → Bool → ℝ := fun t b ↦ if b then 1 - |(t : ℝ) - 1| else 0
  have hup_t : upperHitTime W 0 1 true = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [upperHitTime_def]
    refine le_antisymm (hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ 1) (by simp [W])) ?_
    rw [hittingAfter_eq_iInf]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have h1 : 1 ≤ 1 - |(t : ℝ) - 1| := by simpa [W] using ht.2
    have h2 : |(t : ℝ) - 1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    have h3 : (t : ℝ) = 1 := sub_eq_zero.mp (abs_eq_zero.mp h2)
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast h3.ge)
  have hup_f : upperHitTime W 0 1 false = ⊤ := by
    rw [upperHitTime_def, hittingAfter_eq_top_iff]
    intro t _ ht; simp [W] at ht; linarith
  constructor
  · change postUpperLowerHitTime W 0 1 0 true = ((2 : ℝ≥0) : WithTop ℝ≥0)
    rw [postUpperLowerHitTime_def, hup_t]
    dsimp only
    refine le_antisymm (hittingAfter_le_of_mem (by norm_num : (1 : ℝ≥0) ≤ 2) (by
      simp [W]; norm_num)) ?_
    rw [hittingAfter_eq_iInf]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have h1 : (0 : ℝ) ≤ -(1 - |(t : ℝ) - 1|) := by simpa [W] using ht.2
    have hge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
    rw [abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - 1)] at h1
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (t : ℝ)))
  · change postUpperLowerHitTime W 0 1 0 false = ⊤
    rw [postUpperLowerHitTime_def, hup_f]

end Witnesses
end ProbabilityTheory
end
end
