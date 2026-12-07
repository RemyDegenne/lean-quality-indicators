@[expose] public section

section SequentialConvergence

open Filter Set

open scoped Topology

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma isSubsequentiallyConvergent_def (T : X → Y) : IsSubsequentiallyConvergent T ↔
    ∀ y : ℕ → X, (∃ z : Y, Tendsto (fun n ↦ T (y n)) atTop (𝓝 z)) →
      ∃ (w : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 w) := Iff.rfl

end Definitions
end SequentialConvergence
end
