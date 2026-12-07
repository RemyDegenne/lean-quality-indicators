@[expose] public section

open Filter Set

open scoped Pointwise Topology NNReal

namespace VariationalAnalysis

section MinimalTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem minimalTime_eq_zero_iff {F Ω : Set E} (hF : IsAdmissibleDynamics F) (hΩne : Ω.Nonempty)
    (hΩcl : IsClosed Ω) (x : E) : minimalTime F Ω x = 0 ↔ x ∈ Ω := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ minimalTime_of_mem hF hx⟩
  rw [minimalTime_eq_sInf_gauge hF hΩne] at h0
  obtain ⟨R, hR⟩ := hF.2.1.subset_closedBall (0 : E)
  have hRpos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hFR := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  have hseq : ∀ n : ℕ, ∃ ω ∈ Ω, gauge F (ω - x) < 1 / (n + 1 : ℝ) := fun n ↦ by
    obtain ⟨_, ⟨ω, hω, rfl⟩, hωlt⟩ := (csInf_lt_iff (bddBelow_image_gauge F Ω x) (hΩne.image _)).1
      (by rw [h0]; positivity : sInf ((fun ω ↦ gauge F (ω - x)) '' Ω) < 1 / (n + 1 : ℝ))
    exact ⟨ω, hω, hωlt⟩
  choose ω hωmem hωlt using hseq
  refine hΩcl.mem_of_tendsto (Metric.tendsto_atTop.2 fun ε hε ↦ ?_) (Eventually.of_forall hωmem)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hRpos); refine ⟨N, fun n hn ↦ ?_⟩
  have hnorm := (div_le_iff₀' hRpos).1
    (le_gauge_of_subset_closedBall hF.absorbent hRpos.le hFR (x := ω n - x))
  have hdiv : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
  rw [dist_eq_norm]
  calc ‖ω n - x‖ ≤ max R 1 * (1 / (n + 1 : ℝ)) :=
        (hnorm.trans_lt (mul_lt_mul_of_pos_left (hωlt n) hRpos)).le
    _ < max R 1 * (ε / max R 1) :=
        (mul_le_mul_of_nonneg_left hdiv hRpos.le).trans_lt (mul_lt_mul_of_pos_left hN hRpos)
    _ = ε := mul_div_cancel₀ ε hRpos.ne'

end MinimalTime
end VariationalAnalysis
end
