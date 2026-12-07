@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)

open PaperLib (IsDistribLattice)

namespace FirstOrder.Language

section BooleanAndCompactFactor

@[grind =] theorem hasBooleanFactorCongruences_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : HasBooleanFactorCongruences L M ↔
      (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
        (a ⊓ b).IsFactorCongruence) ∧
      (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
        (a ⊔ b).IsFactorCongruence) ∧
      ∀ ⦃a b c : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
        c.IsFactorCongruence → a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := Iff.rfl

end BooleanAndCompactFactor
end FirstOrder.Language
end
