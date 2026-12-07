public noncomputable section

open Complex IsDedekindDomain _root_.NumberField Polynomial Set ValuativeRel

open scoped ComplexConjugate NumberField

namespace NumberTheory.WeilGroup

open TauCeti TauCeti.ClassFieldTheory

section LocalWeilGroup

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

@[simp, grind =]
theorem unramifiedWeilChar_inertiaToWeil (s : ℂ) (u : inertiaSubgroup F) :
    unramifiedWeilChar F s (inertiaToWeil F u) = 1 := by ext; simp

end LocalWeilGroup
end NumberTheory.WeilGroup
end
