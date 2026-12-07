public section

namespace PaperLib.AbstractNumeration

open TauCeti (DFAO)

section MorphismIterates

variable {α : Type*}

theorem expand_iterate_append (σ : WordMorphism α) (k : ℕ) (u v : List α) :
    σ.expand^[k] (u ++ v) = σ.expand^[k] u ++ σ.expand^[k] v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', WordMorphism.expand_append, ih]

end MorphismIterates
end PaperLib.AbstractNumeration
end
