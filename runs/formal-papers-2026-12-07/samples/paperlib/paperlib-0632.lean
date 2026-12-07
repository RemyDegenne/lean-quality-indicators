@[expose] public section

open scoped RealInnerProductSpace

namespace HilbertBasis

section Witnesses

@[simp]
theorem stdL2Basis_repr_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    stdL2Basis.repr f n = f n :=
  rfl

end Witnesses
end HilbertBasis
end
