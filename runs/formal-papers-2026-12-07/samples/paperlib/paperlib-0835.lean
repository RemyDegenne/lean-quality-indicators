public section

open CategoryTheory HomologicalComplex

open scoped DirectSum BigOperators

universe v u

namespace TauCeti

noncomputable section

section CohomologyCategory

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

@[simp, grind =] theorem dgCohomologyClass_eq_iff {n : ℤ} {X Y : C} {f g : DGHom R n X Y}
    (hf : f ∈ dgCyclesDeg R n X Y) (hg : g ∈ dgCyclesDeg R n X Y) :
    dgCohomologyClass R n f hf = dgCohomologyClass R n g hg ↔ f - g ∈ dgBoundariesDeg R n X Y := by
  rw [← sub_eq_zero, ← dgCohomologyClass_sub, dgCohomologyClass_eq_zero_iff]

end CohomologyCategory
end
end TauCeti
end
