public section

open scoped PaperLib.Semigroup

universe u

namespace PaperLib

namespace Semigroup

section RestrictedSubmonoid

theorem finite_polycyclicGeneratingSet_polycyclicSubmonoid {S : Type u} [InverseMonoidWithZero S]
    {F : Set S} (hFfin : F.Finite) : {x : polycyclicSubmonoid F | (x : S) ∈ F}.Finite :=
  hFfin.preimage Subtype.coe_injective.injOn

end RestrictedSubmonoid
end Semigroup
end PaperLib
end
