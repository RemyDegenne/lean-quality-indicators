@[expose] public section

namespace LefschetzHeckeCutout

open Module

universe u v w z

attribute [instance] GradedHeckeCohomology.addCommGroup
  GradedHeckeCohomology.module GradedHeckeCohomology.finiteDimensional

section ProjectorCutout

variable {K : Type u} [Field K] {n : ℕ}

theorem frob_mem_range {C : GradedHeckeCohomology.{u, v} K n}
    (e : HeckeCorrespondence C) (i : Fin (n + 1)) :
    ∀ x ∈ LinearMap.range (e.op i), C.frob i x ∈ LinearMap.range (e.op i) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨C.frob i y, by rw [← mul_apply_eq_comp, (e.comm i).eq, mul_apply_eq_comp]⟩

end ProjectorCutout
end LefschetzHeckeCutout
end
