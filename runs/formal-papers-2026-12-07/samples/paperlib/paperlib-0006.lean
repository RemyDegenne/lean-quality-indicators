public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped BigOperators

namespace PaperLib

namespace RepresentationRing

open TauCeti

section HonestRep

variable {k G : Type*} [Field k] [Group G]

@[simp] theorem isHonestRep_one : IsHonestRep (1 : repRing k G) := ⟨𝟙_ _, SplitK0.one_def.symm⟩

end HonestRep
end RepresentationRing
end PaperLib
end
