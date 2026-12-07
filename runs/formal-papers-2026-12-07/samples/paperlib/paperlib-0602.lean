public section

open scoped BigOperators DirectSum

universe uR uι uκ uM uN

namespace MultilinearMap

section KoszulSignCalculus

variable {R : Type uR} [Ring R]

theorem koszulSign_neg_left {α : Type*} [Fintype α] (q : ℤ) (d : α → ℤ) :
    koszulSign (R := R) (-q) d = koszulSign (R := R) q d := by
  simp only [koszulSign_eq_negOnePowCast, neg_mul, TauCeti.negOnePowCast_neg]

end KoszulSignCalculus
end MultilinearMap
end
