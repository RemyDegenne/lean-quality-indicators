public section

namespace InternalPi

universe u v

section SemanticNonInteraction

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

@[simp] theorem canReachIn_iff (env : ConstEnv Name Const) (P : Proc Name Const) (x : Name) :
    CanReachIn env P x ↔
      ∃ (tr : List (Action Name)) (P' : Proc Name Const) (bs : List Name) (P'' : Proc Name Const),
        (∀ μ ∈ tr, x ∉ μ.bn) ∧ StepPath env tr P P' ∧ Step env (.inp x bs) P' P'' :=
  Iff.rfl

end SemanticNonInteraction
end InternalPi
end
