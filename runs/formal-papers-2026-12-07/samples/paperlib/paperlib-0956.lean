@[expose] public section

namespace AlgebraicGeometry.TiltStability

section DiscriminantAndSlope

@[simp, grind =] lemma bogomolovDisc_tiltShift (b : ℝ) (v : Fin 4 → ℝ) :
    bogomolovDisc (tiltShift b v) = bogomolovDisc v := by
  simp only [bogomolovDisc_def, tiltShift_apply_zero, tiltShift_apply_one, tiltShift_apply_two]
  ring

end DiscriminantAndSlope
end AlgebraicGeometry.TiltStability
end
