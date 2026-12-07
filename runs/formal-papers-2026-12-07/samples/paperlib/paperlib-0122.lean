public section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

open Matrix Matrix.SpecialLinearGroup MonoidAlgebra MulOpposite MvPolynomial

open OnePoint hiding map_smul

open PaperLib.GaloisRepresentation.ModularNewform

open Representation TauCeti TauCeti.ModularSymbols TensorProduct

open scoped MatrixGroups MonoidAlgebra NumberField ParabolicWeightCore

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness

section CuspidalIdentification

@[simp]
theorem kerDiamond_comp_cuspidalModularSymbolsEquivKer (L : ℕ) [NeZero L] (u : (ZMod L)ˣ) :
    kerDiamond L u ∘ₗ (cuspidalModularSymbolsEquivKer L).toLinearMap =
      (cuspidalModularSymbolsEquivKer L).toLinearMap ∘ₗ
        ParabolicWeightCore.cuspidalDiamond ℤ L u := by
  refine LinearMap.ext fun x ↦ ?_
  change cuspidalModularSymbolsEquivKer L
    (ParabolicWeightCore.cuspidalDiamond ℤ L u
      ((cuspidalModularSymbolsEquivKer L).symm (cuspidalModularSymbolsEquivKer L x))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

end CuspidalIdentification
end PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness
end
