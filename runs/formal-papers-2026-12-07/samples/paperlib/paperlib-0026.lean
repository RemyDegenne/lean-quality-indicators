public section

namespace PaperLib.MonoidAlgebra

open _root_.MonoidAlgebra

section PointSupportSemiring

variable {R σ : Type*} [Fintype σ] [DecidableEq σ] [Semiring R]

@[simp] theorem permPointSupport_one :
    permPointSupport (1 : MonoidAlgebra R (Equiv.Perm σ)) = ∅ := by
  ext x
  simp only [mem_permPointSupport_iff, one_def, coeff_single, Finsupp.mem_support_iff,
    Finsupp.single_apply, ne_eq, Finset.notMem_empty, iff_false, not_exists, not_and,
    Classical.not_not]
  intro π hπ
  split_ifs at hπ with h
  · subst h; rfl
  · exact absurd rfl hπ

end PointSupportSemiring
end PaperLib.MonoidAlgebra
end
