public section

noncomputable section

open NumberField TauCeti TauCeti.ContCohomology

open PaperLib.NumberTheory.Automorphic.SymplecticGsp4

open scoped BigOperators IsMulCommutative NumberField TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle

section DivisibleTateTwistSection

@[simp]
theorem mem_plusSelmerSubmodule_iff.{u} (ℓ : ℕ) [Fact ℓ.Prime] (E : Type u) [Field E]
    [NumberField E] [IsCMField E] (m : ℕ)
    {ι : Type*} {Hloc : ι → Type*} [∀ s, Monoid (Hloc s)] [∀ s, TopologicalSpace (Hloc s)]
    {Nloc : ι → Type*} [∀ s, AddCommGroup (Nloc s)] [∀ s, TopologicalSpace (Nloc s)]
    [∀ s, IsTopologicalAddGroup (Nloc s)] [∀ s, DistribMulAction (Hloc s) (Nloc s)]
    [∀ s, ContinuousSMul (Hloc s) (Nloc s)]
    (𝓕_E : SelmerStructure (Field.absoluteGaloisGroup E)
      (DivisibleTateTwist ℓ (continuousLocalCyclotomicCharacter ℓ E) (-((2 * m + 1 : ℕ) : ℤ)))
      Hloc Nloc)
    (hsmul : ∀ (z : ℤ_[ℓ]) (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))),
      x ∈ 𝓕_E.selmerGroup → z • x ∈ 𝓕_E.selmerGroup)
    (x : galDivisibleTateH1 ℓ E (-((2 * m + 1 : ℕ) : ℤ))) :
    x ∈ plusSelmerSubmodule ℓ E m 𝓕_E hsmul ↔
      x ∈ 𝓕_E.selmerGroup ∧
      galConjActionH1 ℓ E (2 * m + 1) ((IsCMField.complexConj E).restrictScalars ℚ) x = -x :=
  Iff.rfl

end DivisibleTateTwistSection
end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenShapiroCocycle
end
end
