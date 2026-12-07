public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order Topology TopologicalSpace

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

section Definitions

variable (κ : Type u) [Field κ] {X : Scheme.{u}} [IsNoetherian X]
  [X.Over (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]

theorem intersectIntegralSubscheme_eq_of_toLineBundleClass_eq {V : Scheme.{u}} [IsIntegral V]
    (i : V ⟶ X) [IsClosedImmersion i] (a : LineBundleClass X) {k : ℤ}
    (hV : genericPoint V ∈ pointsOfDimension V k) (DV : Scheme.CartierDivisor V)
    (hDV : DV.toLineBundleClass = pullback i a) :
    have : IsNoetherian V := isNoetherian_of_closedImmersion i
    intersectIntegralSubscheme κ i a k =
      ChowGroup.pushforward i (cycleClass ⟨SchemeWeilDivisor.toAlgebraicCycle
        (Scheme.CartierDivisor.toWeilDivisor DV),
        toAlgebraicCycle_mem_cyclesOfDimension κ i hV _⟩) := by
  intro _
  unfold intersectIntegralSubscheme; rw [dite_eq_left hV]; dsimp only
  set EV := (Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)).choose
  have hEV := (Scheme.CartierDivisor.toLineBundleClass_surjective (pullback i a)).choose_spec
  obtain ⟨r, hr⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_iff.mp (hEV.trans hDV.symm)
  congr 1; rw [cycleClass_eq_cycleClass_iff]
  refine mem_ratEquiv_of_coe_eq_map_div (𝟙 V) (by simpa using hV) r ?_
  change SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor EV) -
      SchemeWeilDivisor.toAlgebraicCycle (Scheme.CartierDivisor.toWeilDivisor DV) =
    AlgebraicCycle.map (𝟙 V) height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r)
  rw [AlgebraicCycle.map_id, ← map_sub, ← Scheme.CartierDivisor.toWeilDivisorHom_apply,
    ← Scheme.CartierDivisor.toWeilDivisorHom_apply, ← map_sub, ← hr,
    Scheme.CartierDivisor.toWeilDivisorHom_apply, show r = (Additive.ofMul r).toMul from rfl,
    Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.toAlgebraicCycle_principalDivisor]
  rfl

end Definitions
end TauCeti.AlgebraicGeometry.LineBundleClass
end
