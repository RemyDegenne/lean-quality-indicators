public section

namespace Papers.arxiv_1904_11370

open Filter MeasureTheory Set Topology

theorem integrableOn_Ioc_of_isPiecewiseContinuousOnIci {v : ℝ → ℝ} {s u β : ℝ}
    (hv : IsPiecewiseContinuousOnIci v) (hβ : 0 ≤ β) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) (Ioc 0 β) ∧
      AEStronglyMeasurable v (volume.restrict (Ioi (0 : ℝ))) := by
  have hae_v := aestronglyMeasurable_Ioi_of_isPiecewiseContinuousOnIci hv
  refine ⟨?_, hae_v⟩
  obtain ⟨⟨M, hM⟩, _⟩ := isPiecewiseContinuousOnIci_iff.mp hv β hβ
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-s * t / u)) := by fun_prop
  have hcomp : IsCompact (Icc (0 : ℝ) β) := isCompact_Icc
  obtain ⟨K, hK⟩ := (hcomp.image_of_continuousOn hexp_cont.continuousOn).bddAbove
  have hae_prod : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t / u) * v t)
      (volume.restrict (Ioc 0 β)) :=
    hexp_cont.aestronglyMeasurable.mul
      (hae_v.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
  refine (integrableOn_const (C := max K 0 * max M 0) (by simp)).mono' hae_prod ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_cc : t ∈ Icc (0 : ℝ) β := Ioc_subset_Icc_self ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hK ⟨t, ht_cc, rfl⟩).trans (le_max_left K 0))
    ((hM ⟨t, ht_cc, rfl⟩).trans (le_max_left M 0)) (abs_nonneg _) (le_max_right K 0)

end Papers.arxiv_1904_11370
end
