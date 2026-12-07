public section

open MeasureTheory Filter Finset

open scoped ENNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section PartialFractions

theorem ScalarAbsFourier.hasSum {f : ℝ → ℂ} {c : ℤ → ℂ} (h : ScalarAbsFourier f c) (t : ℝ) :
    HasSum (fun k : ℤ ↦ c k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) (f t) := h.2 t

end PartialFractions
end PaperLib.ProbabilityTheory
end
