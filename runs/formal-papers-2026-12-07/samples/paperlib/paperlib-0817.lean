@[expose] public section

open scoped Matrix

namespace Matrix

section CReversible

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

@[simp, grind =]
theorem isProdConinvolutory_iff {k : ℕ} {A : Matrix n n ℂ} :
    A.IsProdConinvolutory k ↔
      ∃ l : List (Matrix n n ℂ), l.length = k ∧ (∀ T ∈ l, T.IsConinvolutory) ∧ l.prod = A :=
  Iff.rfl

end CReversible
end Matrix
end
