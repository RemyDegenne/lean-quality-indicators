@[expose] public section

namespace MeasureTheory

open Set Filter intervalIntegral

open scoped Matrix Matrix.Norms.L2Operator Topology

section PotentialConstructors

@[simp, grind =] theorem pureHiggsPotential_apply {E : Type*} {n : ℕ}
    (A₀ : E → Matrix (Fin n) (Fin n) ℝ) (p : E × E) : pureHiggsPotential A₀ p = A₀ p.1 := rfl

end PotentialConstructors
end MeasureTheory
end
