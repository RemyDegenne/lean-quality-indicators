public section

open Filter Metric Set Topology

open scoped OnePoint

namespace LinearPMap

section UnboundedSpectra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem essentialSpectrum_subset_spectrum (A : X →ₗ.[ℂ] X) :
    A.essentialSpectrum ⊆ A.spectrum := fun z hz ↦ (mem_spectrum_iff A z).mpr fun hres ↦ hz <| by
  have hbij : Function.Bijective (A.shiftLinearMap z) := smul_sub_bijective hres
  rw [isFredholmShift_iff, LinearMap.ker_eq_bot.mpr hbij.1, LinearMap.range_eq_top.mpr hbij.2]
  exact ⟨isClosed_univ, inferInstance, inferInstance⟩

end UnboundedSpectra
end LinearPMap
end
