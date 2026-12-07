public section

namespace Papers.arxiv_2110_08537

universe u

section Accessors

variable {R : Type u} [Semiring R] {L M n : ℕ}

@[simp] theorem nWorkersVar_updateVal_self (s : MMState R L M n) (v : ULift.{u} ℕ) :
    nWorkersVar (s.updateVal .varn v) = v.down := by simp [nWorkersVar, Valuation.update_self]

end Accessors
end Papers.arxiv_2110_08537
end
