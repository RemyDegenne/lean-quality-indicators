@[expose] public section

universe u v w r

namespace NFA

section InvariantViolation

variable {AP : Type w}

theorem mem_accepts_invariantViolation_iff (inv : Set AP → Prop)
    (w : List (Set AP)) : w ∈ (invariantViolation inv).accepts ↔ ∃ a ∈ w, ¬ inv a := by
  rw [NFA.mem_accepts, invariantViolation_start, invariantViolation_accept]
  simpa using mem_evalFrom_invariantViolation_iff inv false w

end InvariantViolation
end NFA
end
