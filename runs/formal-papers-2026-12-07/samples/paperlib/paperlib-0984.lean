@[expose] public section

namespace Matrix

open scoped Kronecker

section BlockKhatriRao

variable {ι m n R S : Type*} {p q : ι → Type*}

theorem blockKhatriRao_add_left [Distrib R] (A₁ A₂ : (r : ι) → Matrix m (p r) R)
    (B : (r : ι) → Matrix n (q r) R) :
    blockKhatriRao (A₁ + A₂) B = blockKhatriRao A₁ B + blockKhatriRao A₂ B := by
  ext ij rab; simp [add_mul]

end BlockKhatriRao
end Matrix
end
