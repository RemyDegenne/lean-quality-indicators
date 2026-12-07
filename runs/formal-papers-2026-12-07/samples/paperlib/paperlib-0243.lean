public section

namespace PaperLib.Hyperring

open scoped Pointwise

section CHyperideals

variable {R : Type*} [HyperMul R]

lemma hmulList₁_eq_hopList (e r : R) (l : List R) :
    hmulList₁ r l = Hyperop.hopList HyperMul.hmul e (r :: l) := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [hmulList₁_cons, ih x]
    rfl

end CHyperideals
end PaperLib.Hyperring
end
