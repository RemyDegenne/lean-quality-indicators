public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.PDE.SchrodingerSobolev Set
  TopologicalSpace

open scoped BesselPotentialSpace Distributions ENNReal InnerProductSpace NNReal Real
  RealInnerProductSpace LineDeriv SchwartzMap Topology

section RadialConstant

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem straussRadialConst_def :
    straussRadialConst E = √(2 / (volume : Measure E).toSphere.real Set.univ) := by
  rw [straussRadialConst]

end RadialConstant
end PaperLib.Analysis.Sobolev
end
end
