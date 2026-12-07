public section

open Set

namespace Papers.arxiv_2012_06797

section CompanionSystem

section CompanionOp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem continuousOn_companionOp {A B : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (companionOp A B) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ₁, hδ₁, hA'⟩ := Metric.continuousOn_iff.mp hA t ht (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hB'⟩ := Metric.continuousOn_iff.mp hB t ht (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst ↦ ?_⟩
  have hAs : ‖A s - A t‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hA' s hs (hst.trans_le (min_le_left _ _))
  have hBs : ‖B s - B t‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hB' s hs (hst.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  have hop : ‖companionOp A B s - companionOp A B t‖ ≤ ‖A s - A t‖ + ‖B s - B t‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      fun z ↦ ?_
    rw [sub_apply, WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd,
      companionOp_fst, companionOp_fst, companionOp_snd, companionOp_snd, sub_self, norm_zero,
      add_zero]
    have hdiff : A s z.fst + B s z.snd - (A t z.fst + B t z.snd) =
        (A s - A t) z.fst + (B s - B t) z.snd := by
      simp only [sub_apply]; abel
    rw [hdiff]
    calc ‖(A s - A t) z.fst + (B s - B t) z.snd‖
        ≤ ‖(A s - A t) z.fst‖ + ‖(B s - B t) z.snd‖ := norm_add_le _ _
      _ ≤ ‖A s - A t‖ * ‖z.fst‖ + ‖B s - B t‖ * ‖z.snd‖ :=
          add_le_add ((A s - A t).le_opNorm _) ((B s - B t).le_opNorm _)
      _ ≤ (‖A s - A t‖ + ‖B s - B t‖) * ‖z.fst‖ +
            (‖A s - A t‖ + ‖B s - B t‖) * ‖z.snd‖ := by
          gcongr
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact le_add_of_nonneg_left (norm_nonneg _)
      _ = (‖A s - A t‖ + ‖B s - B t‖) * ‖z‖ := by
          rw [WithLp.prod_norm_eq_of_L1]; ring
  exact hop.trans_lt (by linarith)

end CompanionOp
end CompanionSystem
end Papers.arxiv_2012_06797
end
