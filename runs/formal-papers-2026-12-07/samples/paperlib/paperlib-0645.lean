public section

open Filter Function MeasureTheory Measure Set

open scoped ENNReal Topology

namespace DiophantineApproximation

section TargetAndApproximableSets

theorem inhomLinearFormSet_eq_preimage_torusBall (n m : ℕ) (y : Fin m → ℝ) (q : Fin n → ℤ)
    (δ : ℝ) : inhomLinearFormSet n m y q δ = unitCube (Fin n × Fin m) ∩
      (fun x : Fin n × Fin m → ℝ ↦ toUnitAddTorus (Fin m) (realLinearForm q x)) ⁻¹'
        Set.univ.pi (fun j : Fin m ↦ Metric.ball (y j : UnitAddCircle) δ) := by
  ext x; simp only [mem_inhomLinearFormSet, mem_inter_iff, mem_preimage, mem_univ_pi,
    Metric.mem_ball, toUnitAddTorus_apply, dist_unitAddCircle_lt_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨p, hp⟩ j ↦ ⟨p j, hp j⟩, Classical.skolem.mp⟩

end TargetAndApproximableSets
end DiophantineApproximation
end
