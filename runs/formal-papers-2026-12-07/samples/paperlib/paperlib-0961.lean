public section

noncomputable section

open ContinuousLinearMap (adjoint)

open Filter MeasureTheory Set TauCeti.Semigroups

open scoped InnerProductSpace NNReal Topology

namespace ImpulsiveEvolution

namespace ImpulseMesh

variable {b : ℝ} (mesh : ImpulseMesh b)

theorem t_succ_last :
    mesh.t (⟨mesh.p, Nat.lt_succ_self _⟩ : Fin (mesh.p + 1)).succ = b :=
  mesh.t_last

end ImpulseMesh
end ImpulsiveEvolution
end
end
