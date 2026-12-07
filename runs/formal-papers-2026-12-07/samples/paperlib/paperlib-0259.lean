@[expose] public section

open Matrix

open scoped Pointwise

namespace TauCeti.TitsSystem

section CoreDefinitions

variable {G : Type*} [Group G] (T : TitsSystem G)

theorem parabolicSimplexSetoid_rel_iff {p q : Set T.simple × G} :
    T.parabolicSimplexSetoid p q ↔ p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ T.standardParabolic p.1 := Iff.rfl

end CoreDefinitions
end TauCeti.TitsSystem
end
