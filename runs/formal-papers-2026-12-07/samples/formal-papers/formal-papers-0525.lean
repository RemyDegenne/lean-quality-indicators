@[expose] public section

open Filter Set Matrix

open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

namespace CCOP

section MStationarity

variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

theorem isMStationaryAt_def (C : CCOP n P Q) (x : EuclideanSpace ℝ (Fin n))
    (m : CCOPMultipliers n P Q) : C.IsMStationaryAt x m =
      (C.IsFeasible x ∧ (∀ q, C.g q x ≠ 0 → m.mu q = 0) ∧ (∀ i, x i ≠ 0 → m.gamma i = 0) ∧
        ∇ C.f x = (∑ p : P, m.lam p • ∇ (C.h p) x) +
          (∑ q ∈ C.activeIneq x, m.mu q • ∇ (C.g q) x) +
          (∑ i ∈ vanishingSet x, m.gamma i • eVec i) ∧
        (∀ q, C.g q x = 0 → 0 ≤ m.mu q)) := rfl

end MStationarity
end CCOP
end Papers.arxiv_2212_13422
end
