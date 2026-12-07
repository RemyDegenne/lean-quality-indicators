@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped BigOperators ENNReal Matrix NNReal Topology

section FactorialHankel

namespace MeasureTheory

theorem posDef_hankelMatrix_factorial (N : ℕ) :
    (hankelMatrix (fun ℓ ↦ (ℓ.factorial : ℝ)) N).PosDef := by
  rw [(isHermitian_hankelMatrix _ N).posDef_iff_leadingPrincipalMinor_pos]
  intro p hp
  rw [Matrix.leadingPrincipalMinor_def, leadingPrincipalSubmatrix_hankelMatrix _ hp,
    det_hankelMatrix_factorial p]
  exact Finset.prod_pos fun m _ ↦ sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m.1))

end MeasureTheory
end FactorialHankel
end
