@[expose] public section

open Set

open scoped RealInnerProductSpace

namespace Papers.arxiv_2107_09631

open Matrix

section DualEquivLemmas

variable {n : ℕ} {XHat : Matrix (Fin n) (Fin n) ℝ}

@[simp, grind =] theorem dualEquiv_iff_primalFromDual_eq {y y' : DualSpace n} :
    dualEquiv XHat y y' ↔ primalFromDual XHat y = primalFromDual XHat y' := by
  rw [dualEquiv_def, ← toVec_injective.eq_iff, toVec_primalFromDual, toVec_primalFromDual]

end DualEquivLemmas
end Papers.arxiv_2107_09631
end
