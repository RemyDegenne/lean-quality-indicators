public section

open Function Relation

namespace Digraph.Structural

section StrongCondensation

variable {V : Type*}

@[simp, grind =] theorem condensationVertEquivSCC_symm_toSCC (D : Digraph V) (v : V) :
    (condensationVertEquivSCC D).symm (D.toSCC v) = condensationMk D v :=
  (condensationVertEquivSCC D).injective (by simp)

end StrongCondensation
end Digraph.Structural
end
