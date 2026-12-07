public section

open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix Pointwise

namespace PaperLib.ComplexHyperbolic

section IsometricAndSpinalSpheres

@[simp, grind =] theorem mem_openCyganBall_iff {c h : Heisenberg} {r : ℝ} :
    h ∈ openCyganBall c r ↔ cyganDist c h < r := Iff.rfl

end IsometricAndSpinalSpheres
end PaperLib.ComplexHyperbolic
end
