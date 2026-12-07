public section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

open Matrix Matrix.SpecialLinearGroup MonoidAlgebra MulOpposite MvPolynomial

open OnePoint hiding map_smul

open PaperLib.GaloisRepresentation.ModularNewform

open Representation TauCeti TauCeti.ModularSymbols TensorProduct

open scoped MatrixGroups MonoidAlgebra NumberField ParabolicWeightCore

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

section DualTensorEquivalence

theorem homZModTensorEquivHom_baseChange_dual (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] [Module.Free ℤ M] (n : ℕ) (A : Type*) [CommRing A]
    [Algebra (ZMod n) A] (T : Module.End ℤ M) (z : A ⊗[ZMod n] (M →+ ZMod n)) :
    homZModTensorEquivHom M n A (LinearMap.baseChange A (dualAddHomZMod n T) z) =
      (homZModTensorEquivHom M n A z) ∘ₗ T := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ => ext x; simp [LinearMap.baseChange_tmul]
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, LinearMap.add_comp]

end DualTensorEquivalence
end PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
end
