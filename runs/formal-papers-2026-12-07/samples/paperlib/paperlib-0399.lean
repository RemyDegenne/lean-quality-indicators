public section

noncomputable section

open _root_.Matrix

open scoped Matrix

namespace PaperLib.Matrix

section ReducedIdentities

theorem sub_mul_add_mul_add_eq_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    ((A - B) * (A + B)) * (X + Y) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) := by
  calc ((A - B) * (A + B)) * (X + Y)
      = (A - B) * ((A + B) * (X + Y)) := Matrix.mul_assoc (A - B) (A + B) (X + Y)
    _ = (A - B) * ((X - Y) * Matrix.diagonal ω) := by
          rw [add_mul_add_eq_sub_mul_diagonal hEig]
    _ = ((A - B) * (X - Y)) * Matrix.diagonal ω :=
          (Matrix.mul_assoc (A - B) (X - Y) (Matrix.diagonal ω)).symm
    _ = ((X + Y) * Matrix.diagonal ω) * Matrix.diagonal ω := by
          rw [sub_mul_sub_eq_add_mul_diagonal hEig]
    _ = (X + Y) * (Matrix.diagonal ω * Matrix.diagonal ω) :=
          Matrix.mul_assoc (X + Y) (Matrix.diagonal ω) (Matrix.diagonal ω)
    _ = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) := by
          rw [diagonal_mul_diagonal_sq]

end ReducedIdentities
end PaperLib.Matrix
end
end
