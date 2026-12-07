public section

open scoped TensorProduct

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section OrthochronousCone

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem smul_mem_posConeAt {B : BilinForm ℝ V} {h v : V} {c : ℝ}
    (hc : 0 < c) (hv : v ∈ B.posConeAt h) : c • v ∈ B.posConeAt h := by
  rw [posConeAt_eq_posCone] at hv ⊢; exact B.smul_mem_posCone hc hv

end OrthochronousCone
end LinearMap.BilinForm
end
