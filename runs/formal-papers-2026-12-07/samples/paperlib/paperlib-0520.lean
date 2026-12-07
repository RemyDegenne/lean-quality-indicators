@[expose] public section

open scoped Pointwise Polynomial

namespace LatticePolytope

section AffineDim

theorem affineDim_image_affineMap_add_finrank_ker {ι κ : Type*} [Fintype ι]
    (f : (ι → ℝ) →ᵃ[ℝ] (κ → ℝ)) {P : Set (ι → ℝ)} (hP : vectorSpan ℝ P = ⊤) :
    affineDim (f '' P) + Module.finrank ℝ (LinearMap.ker f.linear) = Fintype.card ι := by
  rw [affineDim_image_affineMap, hP, Submodule.map_top, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

end AffineDim
end LatticePolytope
end
