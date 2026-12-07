@[expose] public section

namespace GameTheory

section ReplicatorDynamics

variable {ι : Type*} [Fintype ι]

theorem replicatorVecField_def (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    replicatorVecField P x = fun i ↦ x i * (P.mulVec x i - dotProduct x (P.mulVec x)) := rfl

end ReplicatorDynamics
end GameTheory
end
