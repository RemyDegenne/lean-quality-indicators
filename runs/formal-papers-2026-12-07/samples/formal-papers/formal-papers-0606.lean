@[expose] public section

open Bornology Filter Function Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02063

section MultivaluedDynamics

variable {X : Type*} [PseudoMetricSpace X]

lemma isMultivaluedFixedPoint_def (T : X → Metric.ClosedBoundeds X) (x : X) :
    IsMultivaluedFixedPoint T x = (x ∈ T x) :=
  rfl

end MultivaluedDynamics
end Papers.arxiv_2505_02063
end
