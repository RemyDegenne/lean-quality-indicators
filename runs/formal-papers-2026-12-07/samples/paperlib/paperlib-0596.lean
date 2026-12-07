public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex AlgebraicTopology
  Set Topology Topology.RelCWComplex unitInterval

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz

section EdgePersistenceAndEigenvalues

variable {E B : TopCat.{u}} {p : E ⟶ B}

theorem weightDifferentialFactor_smul_serreD_eq_zero (hp : TauCeti.TopCat.serreFibrations p)
    (R : Type u) [Ring R]
    (ψ : arbitraryBaseHomologicalSerreSS p R ⟶ arbitraryBaseHomologicalSerreSS p R)
    (n : ℕ) (k : ℤ)
    (h0 : ((ψ.hom 2 le_rfl).f (0, (n : ℤ))) = k • 𝟙 _)
    (hoff : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → (a + b = n ∨ a + b = (n : ℤ) + 1) →
      (a, b) ≠ (0, (n : ℤ)) →
      evalIntPoly (weightAnnihilatorPoly n k) ((ψ.hom 2 le_rfl).f (a, b)) = 0)
    (r : ℤ) (hr : 2 ≤ r) :
    weightDifferentialFactor n k •
      ((arbitraryBaseHomologicalSerreSS p R).page r hr).d (r, (n : ℤ) - r + 1) (0, (n : ℤ)) = 0 :=
  weightDifferentialFactor_smul_d_eq_zero (isFirstQuadrant_arbitraryBaseHomologicalSerreSS hp R)
    ψ n k h0 hoff r hr

end EdgePersistenceAndEigenvalues
end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
end
end
