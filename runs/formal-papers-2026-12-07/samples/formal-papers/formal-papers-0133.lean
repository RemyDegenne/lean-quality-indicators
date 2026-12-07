@[expose] public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace

open scoped ENNReal NNReal Topology

theorem planarPixelMeasure_closedBall_one (x : PlanarPixelSpace) :
    planarPixelMeasure (Metric.closedBall x 1) = 9 := by
  let e := closedBallOneEquiv x
  have _ : Fintype ↥(Metric.closedBall x 1) := Fintype.ofEquiv _ e
  have hcard : Fintype.card ↥(Metric.closedBall x 1) = 9 := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, card_pixelOffsets3]
  have hfin : (Metric.closedBall x 1).Finite := Set.toFinite _
  rw [planarPixelMeasure_def, Measure.count_apply_finite _ hfin, Set.Finite.card_toFinset, hcard]
  norm_num

end Papers.arxiv_2403_10437
end
