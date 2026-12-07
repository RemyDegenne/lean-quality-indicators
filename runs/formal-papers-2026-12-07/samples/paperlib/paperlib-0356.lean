public section

open Filter Set Topology

section PowerHullBasic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

theorem pow_mem_closedConvexHullPowers [Monoid E] (t : E) {n : ℕ} (hn : 1 ≤ n) :
    t ^ n ∈ closedConvexHullPowers t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact pow_succ_mem_closedConvexHullPowers t k

end PowerHullBasic
end
