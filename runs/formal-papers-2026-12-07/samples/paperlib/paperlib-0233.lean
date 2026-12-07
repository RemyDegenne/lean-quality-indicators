open MeasureTheory Filter Topology Real Complex

open scoped ENNReal FourierTransform Convolution

namespace PaperLib.FourierKernels

public section

theorem euclidHeatKernel_eq_tauCeti_heatKernel (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidHeatKernel d t x = TauCeti.heatKernel t x := by
  rw [euclidHeatKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

end
end PaperLib.FourierKernels
