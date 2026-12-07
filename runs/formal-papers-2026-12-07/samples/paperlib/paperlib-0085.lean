@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section CauchonDefs

variable {m n : ℕ} {R : Type*} [Field R]

theorem cauchonStep_of_row_eq_zero {i : Fin m} (hi : i.1 = 0) (j : Fin n)
    (A : Matrix (Fin m) (Fin n) R) : cauchonStep i j A = A := by
  ext k l; simp [show ¬ k < i from fun h ↦ by change k.1 < i.1 at h; omega]

end CauchonDefs
end Matrix
end
