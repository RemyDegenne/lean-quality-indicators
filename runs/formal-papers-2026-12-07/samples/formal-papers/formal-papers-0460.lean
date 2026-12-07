@[expose] public section

open Filter MeasureTheory Set

open scoped Topology

namespace Papers.arxiv_2012_03114

section Instantiations

theorem toddLongstaff_exists_isOptimalConfig {c_min c_max ω : ℝ} {m : ℝ → ℝ}
    (hc_lt : c_min < c_max) (hω : 0 < ω)
    (hm_cd : ContDiffOn ℝ 1 m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hm_sc : StrictConvexOn ℝ (Set.Icc c_min c_max) (fun c ↦ m c ^ ω))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ cfg : SlugConfig c_min c_max n,
      IsOptimalConfig (genKovalFrontVel (toddLongstaffFn ω) m)
        (genKovalBackVel (toddLongstaffFn ω) m) cfg :=
  genKoval_exists_isOptimalConfig
    (toddLongstaff_isGenKovalPair hc_lt hω hm_cd hm_pos hm_anti hm_sc) hn

end Instantiations
end Papers.arxiv_2012_03114
end
