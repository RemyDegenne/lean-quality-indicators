public section

open scoped Topology

namespace PaperLib.SpinTeukolsky

theorem bijOn_kerrTortoiseCoord {M a : ℝ} (hM : 0 < M) (ha : |a| < M) :
    Set.BijOn (kerrTortoiseCoord M a) (Set.Ioi (outerHorizonRadius M a)) Set.univ := by
  refine ⟨fun _ _ ↦ trivial, (strictMonoOn_kerrTortoiseCoord hM ha).injOn, fun y _ ↦ ?_⟩
  have hne_bot := nhdsWithin_Ioi_neBot (le_rfl : outerHorizonRadius M a ≤ outerHorizonRadius M a)
  obtain ⟨r₁, hr₁_lt, hr₁_mem⟩ := (((tendsto_kerrTortoiseCoord_nhdsWithin_outerHorizonRadius hM
    ha).eventually (Filter.eventually_lt_atBot y)).and self_mem_nhdsWithin).exists
  obtain ⟨r₂, hr₂_gt, hr₂_mem⟩ := (((tendsto_kerrTortoiseCoord_atTop hM ha).eventually
    (Filter.eventually_gt_atTop y)).and (Filter.eventually_gt_atTop _)).exists
  have hr₁₂ : r₁ ≤ r₂ := le_of_not_gt fun hlt ↦
    not_lt_of_gt (hr₁_lt.trans hr₂_gt) (strictMonoOn_kerrTortoiseCoord hM ha hr₂_mem hr₁_mem hlt)
  obtain ⟨r, hr_icc, hry⟩ := intermediate_value_Icc hr₁₂
    ((contDiffOn_kerrTortoiseCoord hM ha).continuousOn.mono fun r hr ↦ lt_of_lt_of_le hr₁_mem hr.1)
    ⟨hr₁_lt.le, hr₂_gt.le⟩
  exact ⟨r, lt_of_lt_of_le hr₁_mem hr_icc.1, hry⟩

end PaperLib.SpinTeukolsky
end
