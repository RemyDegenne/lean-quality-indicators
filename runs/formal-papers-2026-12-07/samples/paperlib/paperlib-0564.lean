@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set Topology

open scoped ContDiff RealInnerProductSpace

section PlanarKernel

@[simp, grind =] theorem planarBiharmonicKernel_one : planarBiharmonicKernel 1 = 0 := by
  simp [planarBiharmonicKernel]

end PlanarKernel
end TauCeti.PDE
end
end
