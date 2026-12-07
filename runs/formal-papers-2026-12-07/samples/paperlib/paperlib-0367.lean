@[expose] public section

namespace Matrix

open scoped Matrix InnerProductSpace

section LanczosDefs

variable {I : Type*}

variable [Fintype I]

variable [DecidableEq I]

@[simp, grind =] theorem lanczosTridiag_apply_subdiag (A : Matrix I I ℝ) (b : EuclideanSpace ℝ I)
    (k : ℕ) {i j : Fin k} (hij : (i : ℕ) = (j : ℕ) + 1) :
    lanczosTridiag A b k i j = lanczosBeta A b ((j : ℕ) + 1) := by
  simp [lanczosTridiag, hij]

end LanczosDefs
end Matrix
end
