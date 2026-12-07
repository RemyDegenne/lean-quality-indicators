public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieModule

section InfiniteDimSolvableIdeal

section AlgClosedCharZero

variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
  [LieModule.IsIrreducible K L V]

theorem lie_eq_zero_of_mem_le_derivedSeries_of_isSolvable_map_toEnd {I : LieIdeal K L}
    (hId : I ≤ LieAlgebra.derivedSeries K L 1)
    (hI : LieAlgebra.IsSolvable (I.map (LieModule.toEnd K L V).rangeRestrict))
    {x : L} (hx : x ∈ I) (v : V) :
    ⁅x, v⁆ = 0 := by
  let imL := (LieModule.toEnd K L V).range
  have : LieModule.IsIrreducible K imL V := isIrreducible_range_toEnd K L V
  have : LieAlgebra.HasCentralRadical K imL := imL.hasCentralRadical_of_isIrreducible
  have hrad : I.map (LieModule.toEnd K L V).rangeRestrict ≤ LieAlgebra.center K imL := by
    rw [← LieAlgebra.radical_eq_center]
    exact le_sSup hI
  have hcenter : (LieModule.toEnd K L V).rangeRestrict x ∈ LieAlgebra.center K imL :=
    hrad (LieIdeal.mem_map hx)
  have hderiv : (LieModule.toEnd K L V).rangeRestrict x ∈ LieAlgebra.derivedSeries K imL 1 :=
    LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map (hId hx))
  have hbot : (LieModule.toEnd K L V).rangeRestrict x ∈ (⊥ : LieIdeal K imL) := by
    rw [← TauCeti.center_inf_derivedSeries_eq_bot K imL]
    exact ⟨hcenter, hderiv⟩
  rw [LieSubmodule.mem_bot] at hbot
  change ((LieModule.toEnd K L V).rangeRestrict x : Module.End K V) v = 0
  rw [hbot]
  rfl

end AlgClosedCharZero
end InfiniteDimSolvableIdeal
end LieModule
end
