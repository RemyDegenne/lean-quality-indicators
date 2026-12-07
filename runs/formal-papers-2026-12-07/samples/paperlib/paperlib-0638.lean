public section

namespace UnitaryPELShimura

open TauCeti.Hodge Complex IsBaseChange PaperLib.SeveralComplexVariables

open scoped Matrix TensorProduct

universe u v w

section LatticeMap

variable (V : Type w) [AddCommGroup V] [Module ℚ V]

@[simp, grind =] theorem pelLatticeComplexMap_apply (hfin : Module.Finite ℚ V)
    (c : Fin (Module.finrank ℚ V) → ℤ) : pelLatticeComplexMap V hfin c =
      (1 : ℂ) ⊗ₜ[ℝ] ((1 : ℝ) ⊗ₜ[ℚ] pelLatticeRatMap V hfin c) := by
  rw [pelLatticeComplexMap]; rfl

end LatticeMap
end UnitaryPELShimura
end
