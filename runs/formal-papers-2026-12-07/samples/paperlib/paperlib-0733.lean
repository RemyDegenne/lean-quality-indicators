public section

universe u v w

namespace RestrictedLieAlgebra.CharTwoCohomology

open TauCeti.LieModule.Cohomology hiding d d_d d_comp_d cochainComplex cohomology

section Complex

variable (R : Type u) (L : Type v) (M : Type w)
  [CommRing R] [CharP R 2] [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

variable [IsRestrictedLieModule R 2 L M]

@[simp] theorem cochainComplex_X (n : ℕ) :
    (cochainComplex R L M).X n = ModuleCat.of R (Cochain R L M n) := by rfl

end Complex
end RestrictedLieAlgebra.CharTwoCohomology
end
