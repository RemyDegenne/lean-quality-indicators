@[expose] public section

open CategoryTheory

namespace GaloisCohomology

section PadicLocalFieldTrivialFp

theorem expectedContLocalH1Dim_trivialFp_localField (p : ℕ) [Fact p.Prime] (F : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TauCeti.FinitePadicExtension F p] :
    expectedContLocalH1Dim (TauCeti.trivialFp p (Field.absoluteGaloisGroup F))
        (Module.finrank ℚ_[p] F) =
      1 + (Module.finrank (ZMod p) (TauCeti.cohomFp p (Field.absoluteGaloisGroup F) 2) : ℤ) +
        Module.finrank ℚ_[p] F := by
  rw [expectedContLocalH1Dim_apply, TauCeti.finrank_cohomFp_zero,
    (TauCeti.trivialFpEquiv p (Field.absoluteGaloisGroup F)).finrank_eq,
    CommSemiring.finrank_self]
  push_cast
  ring

end PadicLocalFieldTrivialFp
end GaloisCohomology
end
