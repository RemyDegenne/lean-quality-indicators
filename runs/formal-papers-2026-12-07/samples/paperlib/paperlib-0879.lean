public section

noncomputable section

open Module Topology MeasureTheory

open scoped InnerProductSpace ENNReal Matrix ProbabilityTheory

namespace EuclideanSpace

open scoped MeasureTheory

namespace Grassmannian

section Basic

variable {n q : ℕ}

theorem le_dim (L : Grassmannian n q) : q ≤ n := by
  have h := Submodule.finrank_le L.toSubmodule; rwa [L.finrank_eq, finrank_euclideanSpace_fin] at h

end Basic
end Grassmannian
end EuclideanSpace
end
end
