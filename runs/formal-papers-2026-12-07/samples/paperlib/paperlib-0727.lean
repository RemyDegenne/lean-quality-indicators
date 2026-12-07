public section

namespace NormedSpace

section ConcreteWitnesses

theorem exists_extremePoints_closedBall_witness_fin2_complex :
    ∃ u v : Fin 2 → ℂ,
      u ∈ (Metric.closedBall (0 : Fin 2 → ℂ) 1).extremePoints ℝ ∧
      v ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 ∧
      v ∉ (Metric.closedBall (0 : Fin 2 → ℂ) 1).extremePoints ℝ ∧
      ¬ IsPolyhedral (Fin 2 → ℂ) := by
  let u : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]
  let v : Fin 2 → ℂ := ![(1 : ℂ), 0]
  refine ⟨u, v, mem_extremePoints_closedBall_pi_iff.mpr fun i ↦ by fin_cases i <;> simp [u], ?_,
    fun hv ↦ by simpa [v] using mem_extremePoints_closedBall_pi_iff.mp hv 1,
    not_isPolyhedral_pi_complex⟩
  rw [mem_sphere_zero_iff_norm]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    fin_cases i <;> simp [v]) (by simpa [v] using norm_le_pi_norm v 0)

end ConcreteWitnesses
end NormedSpace
end
