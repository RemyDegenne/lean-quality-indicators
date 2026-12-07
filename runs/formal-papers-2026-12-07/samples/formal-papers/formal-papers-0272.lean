@[expose] public section

open Matrix Set

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2403_03331

open Optimization

section NonnegProx

variable {d : Type*} [Fintype d] [DecidableEq d]

@[simp, grind =] lemma isNonnegProxRelaxed_iff {z v : d → ℝ} {M : Matrix (d ⊕ d) (d ⊕ d) ℝ} :
    IsNonnegProxRelaxed z v M ↔ (∀ i, 0 ≤ z i) ∧ (∀ i, v i ≤ z i) ∧
      (nonnegComplTraceMat d * M).trace = 0 ∧
      (Matrix.rankOneLift M (Sum.elim z v)).PosSemidef := Iff.rfl

end NonnegProx
end Papers.arxiv_2403_03331
end
