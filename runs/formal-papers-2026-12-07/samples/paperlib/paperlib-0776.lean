@[expose] public section

open Filter Set TopologicalSpace Topology

open scoped ENNReal

namespace SimpleGraph

section FinePathFiniteness

variable {V : Type*} {K : SimpleGraph V}

theorem isPath_append_of_disjoint_tail {a u b : V} {p₁ : K.Walk a u} {p₂ : K.Walk u b}
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ w ∈ p₂.support.tail, w ∉ p₁.support) : (p₁.append p₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx₁ y hy₂ heq ↦ ?_⟩
  subst heq; exact hdisj x hy₂ hx₁

end FinePathFiniteness
end SimpleGraph
end
