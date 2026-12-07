public section

noncomputable section

namespace Papers.arxiv_2408_00285

open Bundle ContMDiffSection Filter Flow Function MeasureTheory Metric Set Topology
  TopologicalSpace

open scoped ContDiff Manifold

section AttractingCenter

variable {M : Type*} [PseudoMetricSpace M]

theorem isAttractingCenter_iff_forall_pos_tendsto {ϕ : Flow ℝ M} {C : Set M} :
    IsAttractingCenter ϕ C ↔
      ∀ (x : M) {δ : ℝ}, 0 < δ → Tendsto (empiricalThickeningAvg ϕ C δ x) atTop (𝓝 1) := by
  refine ⟨fun h x δ hδ ↦ ?_, fun h x ↦ ?_⟩
  · have hsup : limsup (empiricalThickeningAvg ϕ C δ x) atTop ≤ 1 :=
      limsup_le_of_le (isCoboundedUnder_le_empiricalThickeningAvg ϕ C δ x)
        (eventually_atTop.mpr ⟨0, fun _ ht ↦ empiricalThickeningAvg_le_one ϕ C δ x ht⟩)
    have hinf : 1 ≤ liminf (empiricalThickeningAvg ϕ C δ x) atTop := by
      refine le_of_tendsto (h x) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
      exact liminf_le_liminf
        (eventually_atTop.mpr ⟨0, fun t ht ↦ empiricalThickeningAvg_mono_delta ϕ C hδ'.2.le x ht⟩)
        (isBoundedUnder_ge_empiricalThickeningAvg ϕ C δ' x)
        (isCoboundedUnder_ge_empiricalThickeningAvg ϕ C δ x)
    exact tendsto_of_le_liminf_of_limsup_le hinf hsup
      (isBoundedUnder_le_empiricalThickeningAvg ϕ C δ x)
      (isBoundedUnder_ge_empiricalThickeningAvg ϕ C δ x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((h x hδ).liminf_eq).symm

end AttractingCenter
end Papers.arxiv_2408_00285
end
end
