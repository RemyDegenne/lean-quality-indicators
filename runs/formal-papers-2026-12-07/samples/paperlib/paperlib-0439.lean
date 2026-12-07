public section

open TimedAutomata

namespace TimedSession

universe u v w z

variable {Clock : Type u} {Label : Type v} {Var : Type w} {BaseType : Type z}

@[simp]
lemma SessionType.isContractive_end [DecidableEq Var] :
    (SessionType.end : SessionType Clock Label Var BaseType).IsContractive ↔ True := Iff.rfl

end TimedSession
end
