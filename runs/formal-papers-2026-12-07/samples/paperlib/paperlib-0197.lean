public section

open Filter Function InnerProductSpace Matrix MeasureTheory Measure Metric Module Set TauCeti
  Topology

open scoped ContDiff ENNReal Gradient Matrix NNReal Pointwise RealInnerProductSpace

namespace TranslatingSoliton

section HalfSpaceAndBoundedNonexistence

theorem not_isGraphicalTranslatorOn_of_isBounded_of_isNonVerticalDirection {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω)
    {V : EuclideanSpace ℝ (Fin (n + 1))} (hV : IsNonVerticalDirection V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsGraphicalTranslatorOn Ω V u)
    (hS_closed : IsClosed (graphImmersion u '' Ω)) :
    False := by
  let V' := horizontalProj V
  have hV'_ne : V' ≠ 0 := isNonVerticalDirection_iff_horizontalProj_ne_zero.mp hV
  have hV'_pos : 0 < ‖V'‖ := norm_pos_iff.mpr hV'_ne
  let η : EuclideanSpace ℝ (Fin (n + 1)) := ‖V'‖⁻¹ • graphSplitCLE n (V', 0)
  have hnorm_base : ‖graphSplitCLE n (V', 0)‖ = ‖V'‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
    simp
  have hη_norm : ‖η‖ = 1 := by
    dsimp [η]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV'_pos.le), hnorm_base,
      inv_mul_cancel₀ hV'_pos.ne']
  have hinner : 0 < ⟪η, V⟫_ℝ := by
    have hbase_V : ⟪graphSplitCLE n (V', 0), V⟫_ℝ = ‖V'‖ ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, EuclideanSpace.real_norm_sq_eq]
      simp only [graphSplitCLE_castSucc, graphSplitCLE_last, RCLike.inner_apply,
        conj_trivial, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [V', horizontalProj_apply_coord, sq]
    dsimp [η]
    rw [real_inner_smul_left, hbase_V]
    have : ‖V'‖⁻¹ * ‖V'‖ ^ 2 = ‖V'‖ := by field_simp [hV'_pos.ne']
    linarith
  obtain ⟨R, hR_sub⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hsub : graphImmersion u '' Ω ⊆ {p | ⟪p, η⟫_ℝ ≤ R} := by
    rintro _ ⟨x, hxΩ, rfl⟩
    have hx_le : ‖x‖ ≤ R := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hR_sub hxΩ)
    have hp_eta : ⟪graphImmersion u x, η⟫_ℝ = ‖V'‖⁻¹ * ⟪x, V'⟫_ℝ := by
      dsimp [η]
      rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
      simp only [graphSplitCLE_castSucc, graphSplitCLE_last, graphImmersion_castSucc,
        RCLike.inner_apply, conj_trivial, zero_mul, add_zero]
    simp only [Set.mem_ofPred_eq, hp_eta]
    have hcs : ⟪x, V'⟫_ℝ ≤ ‖x‖ * ‖V'‖ := real_inner_le_norm x V'
    calc ‖V'‖⁻¹ * ⟪x, V'⟫_ℝ
        ≤ ‖V'‖⁻¹ * (‖x‖ * ‖V'‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hV'_pos.le)
      _ = ‖x‖ := by field_simp [hV'_pos.ne']
      _ ≤ R := hx_le
  exact not_translator_subset_halfSpace hu hS_closed hη_norm hinner R hsub

end HalfSpaceAndBoundedNonexistence
end TranslatingSoliton
end
