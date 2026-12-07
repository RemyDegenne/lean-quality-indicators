@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology

section FluxJacobianAndCompatibility

theorem fderiv_physEntropyFlux_eq_fderiv_consFlux {d : ℕ} (k : Fin d) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v : Fin (d + 1) → ℝ) :
    fderiv ℝ (physEntropyFlux k) w v =
      fderiv ℝ (physEntropy (d := d)) w (fderiv ℝ (consFlux k) w v) := by
  have h1 : fderiv ℝ (physEntropyFlux k) w v =
      ∑ j : Fin (d + 1), fderiv ℝ (physEntropyFlux k) w (Pi.single j 1) * v j := by
    have hv : v = ∑ j : Fin (d + 1), v j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [h1, fderiv_physEntropy hw, fderiv_consFlux_eq k hw v, Matrix.dotProduct_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [physEntropyVars_vecMul_consFluxJacMatrix k hw j]

end FluxJacobianAndCompatibility
end Papers.arxiv_2508_21427
end
