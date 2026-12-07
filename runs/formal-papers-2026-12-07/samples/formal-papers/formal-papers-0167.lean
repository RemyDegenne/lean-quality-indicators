public section

namespace Papers.arxiv_2103_09767

namespace CliffordAlgebra

open _root_.LinearMap (BilinForm)

open _root_.CliffordAlgebra

open Papers.arxiv_2103_09767.LinearMap.BilinForm

section NilpotenceAndExponential

section RatAlgebra

scoped instance instModuleRatOfAlgebra {R M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) :
    Module ℚ (CliffordAlgebra Q) :=
  Module.compHom (CliffordAlgebra Q) (algebraMap ℚ R)

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

section FiniteFreeRat

variable [Module.Free R M] [Module.Finite R M]

theorem exp_exteriorTwoContract_altDualTwoForm (Q : QuadraticForm R M)
    {A : BilinForm R M} (hA : A.IsAlt) :
    IsNilpotent.exp (exteriorTwoContract Q (altDualTwoForm hA)) = bourbakiAltMap Q hA := by
  ext u; rw [exp_exteriorTwoContract_eq_bourbakiAltMap]; simp [bourbakiAltMap_def]

end FiniteFreeRat
end RatAlgebra
end NilpotenceAndExponential
end CliffordAlgebra
end Papers.arxiv_2103_09767
end
