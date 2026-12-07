public section

namespace SimpleGraph

section WalkHomotopy

variable {V : Type*} {G : SimpleGraph V}

namespace Walk

variable {C C' : ∀ {v : V}, G.Walk v v → Prop}

theorem length_mod_two_eq_of_relHomotopic_false {u v : V} {w₁ w₂ : G.Walk u v}
    (h : w₁.RelHomotopic (fun _ ↦ False) w₂) : w₁.length % 2 = w₂.length % 2 := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p _ q => simp only [Walk.length_append, Walk.length_cons]; omega
  | cell _ hc _ => exact hc.elim

end Walk
end WalkHomotopy
end SimpleGraph
end
