@[expose] public section

namespace AlgebraicGeometry.Arakelov.BurgosGreen.LogLogGrowth

open Filter Set

open scoped Topology

@[scoped simp]
public theorem mem_logSubalgebra_iff {d r : ℕ} {ρ : ℝ} (hρ₁ : ρ ≤ llThreshold)
    {f : (Fin d → ℂ) → ℂ} :
    f ∈ logSubalgebra d r hρ₁ ↔ ∃ M : ℕ, HasLogGrowth d r ρ M f := Iff.rfl

end AlgebraicGeometry.Arakelov.BurgosGreen.LogLogGrowth
end
