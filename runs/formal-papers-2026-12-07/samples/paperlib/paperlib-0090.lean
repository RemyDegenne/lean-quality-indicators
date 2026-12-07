public section

open Filter MeasureTheory Set

open scoped ENNReal NNReal Topology

namespace ChanceConstrained

section CascadeDefs

variable {X Ξ : Type*} [Nonempty X]

section ExplicitParams

variable (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)

theorem cascadeSupportFrom_def {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (t : ℕ) :
    cascadeSupportFrom Xset J g D I t =
      supportConstraintsOn Xset J g D (cascadeKeptFrom Xset J g D I t) := by rfl

end ExplicitParams
end CascadeDefs
end ChanceConstrained
end
