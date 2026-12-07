public section

namespace PaperLib

universe u v w u' v' w' u'' v'' w''

namespace MooreAutomaton

section Basic

variable {X : Type u} {U : Type v} {Y : Type w}

theorem le_iff {T' T : MooreAutomaton X U Y} :
    T' ≤ T ↔ T'.init ⊆ T.init ∧ (∀ x u, T'.trans x u ⊆ T.trans x u) ∧
      T'.marked ⊆ T.marked ∧ T'.output = T.output :=
  Iff.rfl

end Basic
end MooreAutomaton
end PaperLib
end
