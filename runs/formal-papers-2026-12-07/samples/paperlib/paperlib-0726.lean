@[expose] public section

noncomputable section

namespace PDE.ShallowWater

open Matrix

section Hyperbolicity

section

variable (g h : ℝ) (V : Fin 2 → ℝ)

theorem consToPrimJacobian_def :
    consToPrimJacobian V = Matrix.of ![![1, 0], ![-V 1 / V 0, 1 / V 0]] := rfl

end
end Hyperbolicity
end PDE.ShallowWater
end
end
