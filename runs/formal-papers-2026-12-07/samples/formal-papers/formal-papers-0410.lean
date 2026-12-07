public section

namespace Papers.arxiv_2206_15451

open SuperPlactic TauCeti List

section SuperKnuthRelations

variable {α : Type*} [LinearOrder α]

@[simp] theorem wordParityVal_mul (ε : α → ZMod 2) (x y : SuperPlacticMonoid ε) :
    wordParityVal ε (x * y) = wordParityVal ε x + wordParityVal ε y := by
  induction x using SuperPlacticMonoid.ind with | h u =>
  induction y using SuperPlacticMonoid.ind with | h v =>
  rw [SuperPlacticMonoid.mul_def, wordParityVal_mk, wordParityVal_mk, wordParityVal_mk,
    wordParity_append]

end SuperKnuthRelations
end Papers.arxiv_2206_15451
end
