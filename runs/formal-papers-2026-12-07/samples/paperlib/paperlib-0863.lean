public section

noncomputable section

open Module Topology MeasureTheory

open scoped InnerProductSpace ENNReal Matrix ProbabilityTheory

namespace EuclideanSpace

open scoped MeasureTheory

namespace Grassmannian

section Topology

variable (n q : ℕ)

@[simp, grind =] theorem toSubmodule_equivProjectionGrassmannian_symm_apply
    (P : MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) q) :
    ((equivProjectionGrassmannian n q).symm P).toSubmodule = LinearMap.range P.1.toLinearMap := rfl

end Topology
end Grassmannian
end EuclideanSpace
end
end
