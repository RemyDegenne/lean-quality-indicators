public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

section Differential

variable {A B C : AbelianVariety K}

@[simp]
theorem Hom.toSchemeHom_zeroPoint (f : A ⟶ B) :
    Hom.toSchemeHom f A.zeroPoint = B.zeroPoint := by
  rw [zeroPoint_def, zeroPoint_def]
  exact congrArg (fun s : Spec (.of K) ⟶ B.toScheme ↦ s (IsLocalRing.closedPoint K))
    (Hom.zeroSection_comp_toSchemeHom f)

end Differential
end
end TauCeti.AlgebraicGeometry.AbelianVariety
end
