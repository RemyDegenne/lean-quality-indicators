public section

namespace SimpleGraph

section CliqueBlowUp

variable {V V₁ V₂ : Type*} (G : SimpleGraph V) (F : V → Type*)

theorem cliqueBlowUp_reachable_iff [∀ v, Nonempty (F v)] (x y : Σ v : V, F v) :
    (G.cliqueBlowUp F).Reachable x y ↔ G.Reachable x.1 y.1 := by
  constructor
  · intro hreach
    rw [reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact .rfl
    | @tail b c _ hadj ih =>
      rcases (cliqueBlowUp_adj G F b c).mp hadj with ⟨_, hEq | hG⟩
      · exact hEq ▸ ih
      · exact ih.trans hG.reachable
  · intro hreach
    rcases x with ⟨u, a⟩
    rcases y with ⟨w, c⟩
    exact cliqueBlowUp_reachable_of_fst_reachable G F a hreach c

end CliqueBlowUp
end SimpleGraph
end
