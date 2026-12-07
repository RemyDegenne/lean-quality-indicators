public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Topology

open PaperLib.PDE

theorem causalHeatKernelXT_of_pos (z : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernelXT z σ =
      (z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ :=
  ite_eq_left_iff.mpr fun h ↦ (h hσ).elim

end PaperLib.StefanProblem
end
