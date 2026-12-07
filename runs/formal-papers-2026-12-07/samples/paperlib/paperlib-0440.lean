@[expose] public section

open Set Function Set.Notation

namespace Matroid

section Uniform

variable {α : Type*} {E X C B I : Set α} {k n : ℕ}

@[simp] lemma unifOn_ground (E : Set α) (k : ℕ) : (unifOn E k).E = E := rfl

end Uniform
end Matroid
end
