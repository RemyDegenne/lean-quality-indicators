public section

open Filter MeasureTheory Set Topology

open scoped Convolution FourierTransform Interval

namespace PaperLib.Real

open _root_.Complex

open PaperLib.Complex

section PropertiesAndLaplace

theorem polyaLaguerreKernel_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 < a j)
    (hsum : Summable (fun j ↦ (a j)⁻¹)) (t : ℝ) :
    0 ≤ polyaLaguerreKernel a t :=
  ge_of_tendsto (tendsto_polyaLaguerrePartialKernel ha hsum t)
    (Eventually.of_forall fun n ↦ (polyaLaguerrePartialKernel_props ha n).2.2.1 t)

end PropertiesAndLaplace
end PaperLib.Real
end
