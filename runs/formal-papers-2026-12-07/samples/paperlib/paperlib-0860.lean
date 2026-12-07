public section

universe u v w v' w'

namespace Language

namespace PushdownAutomaton

variable {α : Type u} {Q : Type v} {Γ : Type w} {Q' : Type v'} {Γ' : Type w'}

lemma Step.head {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Step c₁ c₂) (h₂ : P.Steps c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

end PushdownAutomaton
end Language
end
