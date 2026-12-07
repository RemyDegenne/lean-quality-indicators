@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace Module InnerProductSpace

open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

lemma tsupport_splitBump_subset {r_mid r_out : ℝ} (hmid : 0 < r_mid) (hro : r_mid < r_out) :
    tsupport (splitBump r_mid r_out hmid hro : Vec3 → ℝ) ⊆ ball (0 : Vec3) r_out := by
  rw [(splitBump r_mid r_out hmid hro).tsupport_eq]
  intro x hx
  exact (mem_closedBall.mp hx).trans_lt (by dsimp [splitBump]; linarith)

end IncompressibleNavierStokes
end
end
