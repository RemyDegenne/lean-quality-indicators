@[expose] public section

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

section PeriodicExtension

theorem isAsymptoticallyAlmostPeriodic_of_eventually_periodic {X : Type*} [PseudoMetricSpace X]
    {u : ℝ≥0 → X} {t₀ ω : ℝ≥0} (hω : 0 < ω) (hu : Continuous u)
    (hper : ∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t) :
    IsAsymptoticallyAlmostPeriodic u := by
  refine ⟨hu, periodicExtension u t₀ ω hω,
    periodicExtension_isAlmostPeriodic hω hu (hper t₀ le_rfl), ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  rw [periodicExtension_eq_of_le hω hper ht, dist_self]

end PeriodicExtension
end
