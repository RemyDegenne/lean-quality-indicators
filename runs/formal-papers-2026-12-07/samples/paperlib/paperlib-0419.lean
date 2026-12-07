public section

namespace PaperLib.PFunctor

open _root_.PFunctor

universe uA uB uC uD uE uF v w

section FreeExecution

variable {P : _root_.PFunctor.{uA, uB}}

@[simp, grind =] theorem Free.runMealy_liftSumInl {Q : _root_.PFunctor.{uC, uB}} {C : Type v}
    (x : Free P C) (m₁ : Mealy P) (m₂ : Mealy Q) :
    Free.runMealy (Free.liftSumInl (Q := Q) x) (m₁.sum m₂) =
      ((Free.runMealy x m₁).1, (Free.runMealy x m₁).2.sum m₂) := by
  induction x generalizing m₁ with
  | pure _ => rfl
  | callBind a cont ih =>
    rw [Free.liftSumInl_callBind, Free.runMealy_callBind, Mealy.sum_step_inl,
      Free.runMealy_callBind]
    exact ih (m₁.step a).1 (m₁.step a).2

end FreeExecution
end PaperLib.PFunctor
end
