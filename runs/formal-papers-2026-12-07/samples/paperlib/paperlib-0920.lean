@[expose] public section

open Filter MeasureTheory Metric Set

open scoped NNReal Pointwise Topology

namespace Dynamics

open PaperLib.Dynamics

namespace HybridInclusion

section Caratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma IsCaratheodorySolution.mem_flowSet {H : HybridInclusion E} {E_dom : Set (ℝ × ℕ)}
    {φ : ℝ × ℕ → E} (h : H.IsCaratheodorySolution E_dom φ) {j : ℕ} {t : ℝ}
    (ht : t ∈ interior (hybridTimeSlice E_dom j)) : φ (t, j) ∈ H.flowSet :=
  (h.2.1 j (nontrivial_of_mem_interior ht)).2.1 t ht

end Caratheodory
end HybridInclusion
end Dynamics
end
