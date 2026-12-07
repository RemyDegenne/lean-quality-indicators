@[expose] public section

section ParityFunctions

open Finset

namespace SchurSuperalgebra

variable {α : Type*} {r : ℕ}

@[simp]
lemma elemParity_false {isOdd : α → Bool} {a : α} (h : isOdd a = false) :
    elemParity isOdd a = 0 := by simp [elemParity, h]

end SchurSuperalgebra
end ParityFunctions
end
